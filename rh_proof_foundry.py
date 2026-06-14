#!/usr/bin/env python3
"""
rh_proof_foundry.py

Single-file frontend/backend research harness for Riemann-Hypothesis-oriented
neuro-symbolic proof search.

What this file DOES:
  - Runs a small browser UI and JSON backend using only the Python standard library.
  - Generates exact finite spectral candidates as a control/search substrate.
  - Uses Z3, if installed, as a finite SMT gate for exact algebraic obligations.
  - Saves candidates, logs, manifests, finite certificates, and attempted proof files.
  - Runs a strict formal-certificate gate if Lean/Lake is installed and a trusted
    RH formal specification is available in the Lean project.

What this file DOES NOT honestly claim:
  - It does not prove RH from floating point loss, finite matrices, or finite zero checks.
  - It does not define a complete trusted formalization of the Riemann Hypothesis.
  - It does not make a Clay Millennium Prize claimable by itself.

The only internal status that counts as a proof gate is:
  FORMAL_CERTIFICATE_ACCEPTED_BY_CONFIGURED_THEOREM_PROVER

Even that status means only: the configured local formal prover accepted the file
against the trusted RH spec you supplied. Official/community verification remains external.

Run:
  python rh_proof_foundry.py --host 127.0.0.1 --port 8765

Optional dependencies:
  pip install z3-solver
  # Install Lean 4 / Lake separately for formal certificate checking.

Environment variables:
  RH_FOUNDARY_LEAN_CMD   e.g. "lake env lean" or "/path/to/lean"
  RH_FOUNDRY_RUN_DIR     output directory, default ./rh_foundry_runs
"""

from __future__ import annotations

import argparse
import datetime as _dt
import hashlib
import html
import json
import math
import os
import random
import re
import shutil
import subprocess
import sys
import threading
import time
import traceback
from dataclasses import asdict, dataclass, field
from fractions import Fraction
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple
from urllib.parse import parse_qs, urlparse

try:
    import z3  # type: ignore
except Exception:  # pragma: no cover - optional dependency
    z3 = None

APP_NAME = "RH Proof Foundry"
APP_VERSION = "0.2.0"

# First non-trivial zeta zero ordinates, decimal approximations used only for finite controls.
# They are converted to exact rationals for all finite symbolic checks.
KNOWN_ZERO_ORDINATES = [
    "14.134725141734693790457251983562470270784257115699",
    "21.022039638771554992628479593896902777334340524903",
    "25.010857580145688763213790992562821818659549672558",
    "30.424876125859513210311897530584091320181560023715",
    "32.935061587739189690662368964074903488812715603517",
    "37.586178158825671257217763480705332821405597350830",
    "40.918719012147495187398126914633254395726165962777",
    "43.327073280914999519496122165406805782645668371837",
    "48.005150881167159727942472749427516041686844001144",
    "49.773832477672302181916784678563724057723178299677",
    "52.970321477714460644147296608880990063825017888821",
    "56.446247697063394804367759476706118629022318157552",
    "59.347044002602353079653648674992219031098772806467",
    "60.831778524609809844259901824524003802910090451219",
    "65.112544048081606660875054253183705029348149295166",
    "67.079810529494173714478828896522216770107144951746",
    "69.546401711173979252926857526554738443012474209602",
    "72.067157674481907582522107969826168390480906621457",
    "75.704690699083933168326916762030345922811903530697",
    "77.144840068874805372682664856304637015796032449235",
]

FORBIDDEN_LEAN_PATTERNS = [
    r"\bsorry\b",
    r"\badmit\b",
    r"\baxiom\b",
    r"\bconstant\b",
    r"\bunsafe\b",
    r"\bset_option\b",
    r"\bdef\s+RiemannHypothesis\b",
    r"\babbrev\s+RiemannHypothesis\b",
    r"\bnamespace\s+RHCanonical\b",
]

REQUIRED_LEAN_PATTERNS = [
    r"import\s+RHCanonical\.Spec",
    r"theorem\s+rh_certificate\s*:\s*RHCanonical\.RiemannHypothesis",
]

APPROVED_AXIOM_NAMES = {
    # This list is intentionally conservative. Adjust only after a proof-engineering audit.
    "Classical.choice",
    "propext",
    "Quot.sound",
}


# -----------------------------
# Basic helpers
# -----------------------------


def utc_now() -> str:
    return _dt.datetime.now(_dt.timezone.utc).isoformat(timespec="seconds")


def sha256_text(text: str) -> str:
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            h.update(chunk)
    return h.hexdigest()


def safe_slug(s: str, limit: int = 80) -> str:
    s = re.sub(r"[^a-zA-Z0-9._-]+", "_", s).strip("_")
    return (s[:limit] or "artifact")


def fraction_from_decimal(text: str, max_denominator: int = 10**40) -> Fraction:
    return Fraction(text).limit_denominator(max_denominator)


def fraction_to_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


def json_response(handler: BaseHTTPRequestHandler, data: Any, status: int = 200) -> None:
    raw = json.dumps(data, indent=2, sort_keys=True).encode("utf-8")
    handler.send_response(status)
    handler.send_header("Content-Type", "application/json; charset=utf-8")
    handler.send_header("Content-Length", str(len(raw)))
    handler.send_header("Cache-Control", "no-store")
    handler.end_headers()
    handler.wfile.write(raw)


def text_response(handler: BaseHTTPRequestHandler, text: str, status: int = 200, content_type: str = "text/html") -> None:
    raw = text.encode("utf-8")
    handler.send_response(status)
    handler.send_header("Content-Type", f"{content_type}; charset=utf-8")
    handler.send_header("Content-Length", str(len(raw)))
    handler.send_header("Cache-Control", "no-store")
    handler.end_headers()
    handler.wfile.write(raw)


def read_request_body(handler: BaseHTTPRequestHandler) -> Dict[str, Any]:
    length = int(handler.headers.get("Content-Length", "0") or "0")
    if length <= 0:
        return {}
    raw = handler.rfile.read(length).decode("utf-8")
    if not raw:
        return {}
    ctype = handler.headers.get("Content-Type", "")
    if "application/json" in ctype:
        return json.loads(raw)
    return {k: v[-1] if v else "" for k, v in parse_qs(raw).items()}


# -----------------------------
# Data models
# -----------------------------


@dataclass
class CheckResult:
    name: str
    ok: bool
    status: str
    details: str = ""
    elapsed_ms: int = 0
    artifact: Optional[str] = None
    model: Optional[str] = None


@dataclass
class CandidateRecord:
    candidate_id: str
    created_at: str
    family: str
    dimension: int
    status: str
    summary: str
    artifacts: Dict[str, str] = field(default_factory=dict)
    checks: List[CheckResult] = field(default_factory=list)
    notes: List[str] = field(default_factory=list)

    def to_jsonable(self) -> Dict[str, Any]:
        d = asdict(self)
        d["checks"] = [asdict(c) for c in self.checks]
        return d


@dataclass
class RunConfig:
    max_iterations: int = 20
    max_dimension: int = 8
    z3_timeout_ms: int = 10_000
    sleep_seconds: float = 0.2
    run_label: str = "default"
    require_lean_for_verified: bool = True


class Ledger:
    def __init__(self, root: Path):
        self.root = root
        self.root.mkdir(parents=True, exist_ok=True)
        self.path = self.root / "ledger.jsonl"
        self.lock = threading.Lock()

    def append(self, event: Dict[str, Any]) -> None:
        event = dict(event)
        event.setdefault("ts", utc_now())
        with self.lock:
            with self.path.open("a", encoding="utf-8") as f:
                f.write(json.dumps(event, sort_keys=True) + "\n")

    def read_tail(self, n: int = 200) -> List[Dict[str, Any]]:
        if not self.path.exists():
            return []
        lines = self.path.read_text(encoding="utf-8").splitlines()[-n:]
        out = []
        for line in lines:
            try:
                out.append(json.loads(line))
            except Exception:
                pass
        return out


# -----------------------------
# Z3 finite algebraic gate
# -----------------------------


class FiniteSMTGate:
    """Exact finite-dimensional checks. These are useful filters, not RH proofs."""

    def __init__(self, timeout_ms: int = 10_000):
        self.timeout_ms = timeout_ms

    def z3_available(self) -> bool:
        return z3 is not None

    def _z3_q(self, q: Fraction):
        assert z3 is not None
        return z3.RealVal(fraction_to_str(q))

    def prove_diagonal_spectral_identity(self, diag: List[Fraction], target_roots: List[Fraction]) -> CheckResult:
        t0 = time.time()
        name = "finite_exact_spectral_identity"
        if len(diag) != len(target_roots):
            return CheckResult(name, False, "failed", "dimension mismatch")

        if z3 is None:
            # Exact fallback for diagonal matrices only.
            ok = sorted(diag) == sorted(target_roots)
            return CheckResult(
                name=name,
                ok=ok,
                status="proved_by_fraction_fallback" if ok else "failed",
                details=(
                    "Z3 not installed; used exact Fraction equality for diagonal control matrix. "
                    "This proves only the finite diagonal control identity."
                ),
                elapsed_ms=int((time.time() - t0) * 1000),
            )

        x = z3.Real("x")
        p_h = z3.RealVal(1)
        p_t = z3.RealVal(1)
        for a, b in zip(diag, target_roots):
            p_h *= x - self._z3_q(a)
            p_t *= x - self._z3_q(b)

        solver = z3.Solver()
        solver.set(timeout=self.timeout_ms)
        # Prove by refutation: not(forall x, p_h = p_t) is unsat.
        solver.add(z3.Not(z3.ForAll([x], z3.simplify(p_h == p_t))))
        res = solver.check()
        elapsed = int((time.time() - t0) * 1000)
        if res == z3.unsat:
            return CheckResult(name, True, "proved_by_z3", "Z3 proved exact finite polynomial identity.", elapsed)
        if res == z3.sat:
            return CheckResult(name, False, "counterexample", "Z3 found finite polynomial mismatch.", elapsed, model=str(solver.model()))
        return CheckResult(name, False, "unknown", f"Z3 returned unknown: {solver.reason_unknown()}", elapsed)

    def prove_real_symmetric_diagonal(self, diag: List[Fraction]) -> CheckResult:
        t0 = time.time()
        name = "finite_exact_self_adjointness"
        if z3 is None:
            return CheckResult(
                name=name,
                ok=True,
                status="proved_by_construction",
                details="Diagonal real Fraction matrix is exactly symmetric. Z3 not installed.",
                elapsed_ms=int((time.time() - t0) * 1000),
            )

        n = len(diag)
        H = [[z3.RealVal(0) for _ in range(n)] for _ in range(n)]
        for i, q in enumerate(diag):
            H[i][i] = self._z3_q(q)
        claim = z3.And([H[i][j] == H[j][i] for i in range(n) for j in range(n)])
        solver = z3.Solver()
        solver.set(timeout=self.timeout_ms)
        solver.add(z3.Not(claim))
        res = solver.check()
        elapsed = int((time.time() - t0) * 1000)
        if res == z3.unsat:
            return CheckResult(name, True, "proved_by_z3", "Z3 proved finite real symmetry.", elapsed)
        if res == z3.sat:
            return CheckResult(name, False, "counterexample", "Z3 found asymmetry, unexpected for diagonal matrix.", elapsed, model=str(solver.model()))
        return CheckResult(name, False, "unknown", f"Z3 returned unknown: {solver.reason_unknown()}", elapsed)


# -----------------------------
# Formal Lean certificate gate
# -----------------------------


class FormalCertificateVerifier:
    """
    Lean gate for an actual infinite theorem certificate.

    The verifier requires the proof to import a trusted external formal spec:
        import RHCanonical.Spec

    and prove exactly:
        theorem rh_certificate : RHCanonical.RiemannHypothesis := ...

    This prevents the generated file from redefining RH as True or proving a toy theorem.
    The one-file Python harness deliberately does not ship a fake RH spec.
    """

    def __init__(self, timeout_seconds: int = 60):
        self.timeout_seconds = timeout_seconds

    def lean_command(self) -> Optional[List[str]]:
        env_cmd = os.environ.get("RH_FOUNDRY_LEAN_CMD", "").strip()
        if env_cmd:
            return env_cmd.split()
        lake = shutil.which("lake")
        if lake:
            return [lake, "env", "lean"]
        lean = shutil.which("lean")
        if lean:
            return [lean]
        return None

    def static_hygiene(self, source: str) -> CheckResult:
        t0 = time.time()
        for pattern in FORBIDDEN_LEAN_PATTERNS:
            if re.search(pattern, source):
                return CheckResult(
                    name="lean_static_hygiene",
                    ok=False,
                    status="rejected",
                    details=f"Forbidden Lean pattern matched: {pattern}",
                    elapsed_ms=int((time.time() - t0) * 1000),
                )
        for pattern in REQUIRED_LEAN_PATTERNS:
            if not re.search(pattern, source):
                return CheckResult(
                    name="lean_static_hygiene",
                    ok=False,
                    status="rejected",
                    details=f"Required Lean pattern missing: {pattern}",
                    elapsed_ms=int((time.time() - t0) * 1000),
                )
        return CheckResult(
            name="lean_static_hygiene",
            ok=True,
            status="passed",
            details="No forbidden tokens found; required trusted-target theorem shape present.",
            elapsed_ms=int((time.time() - t0) * 1000),
        )

    def verify(self, source: str, proof_dir: Path) -> Tuple[bool, List[CheckResult], Dict[str, str]]:
        proof_dir.mkdir(parents=True, exist_ok=True)
        artifacts: Dict[str, str] = {}
        checks: List[CheckResult] = []

        proof_path = proof_dir / "RHCertificate.lean"
        proof_path.write_text(source, encoding="utf-8")
        artifacts["lean_source"] = str(proof_path)
        artifacts["lean_source_sha256"] = sha256_file(proof_path)

        hygiene = self.static_hygiene(source)
        checks.append(hygiene)
        if not hygiene.ok:
            return False, checks, artifacts

        cmd = self.lean_command()
        if not cmd:
            checks.append(CheckResult(
                name="lean_kernel_check",
                ok=False,
                status="not_run",
                details="Lean/Lake not found. Set RH_FOUNDRY_LEAN_CMD or install Lean 4.",
            ))
            return False, checks, artifacts

        t0 = time.time()
        try:
            proc = subprocess.run(
                cmd + [str(proof_path)],
                cwd=str(proof_dir),
                text=True,
                capture_output=True,
                timeout=self.timeout_seconds,
            )
        except subprocess.TimeoutExpired as e:
            checks.append(CheckResult(
                name="lean_kernel_check",
                ok=False,
                status="timeout",
                details=f"Lean timed out after {self.timeout_seconds}s.",
                elapsed_ms=int((time.time() - t0) * 1000),
                model=(e.stdout or "") + "\n" + (e.stderr or ""),
            ))
            return False, checks, artifacts
        except Exception as e:
            checks.append(CheckResult(
                name="lean_kernel_check",
                ok=False,
                status="error",
                details=repr(e),
                elapsed_ms=int((time.time() - t0) * 1000),
            ))
            return False, checks, artifacts

        out_path = proof_dir / "lean_stdout_stderr.txt"
        out_path.write_text(proc.stdout + "\n--- STDERR ---\n" + proc.stderr, encoding="utf-8")
        artifacts["lean_output"] = str(out_path)
        artifacts["lean_output_sha256"] = sha256_file(out_path)

        if proc.returncode != 0:
            checks.append(CheckResult(
                name="lean_kernel_check",
                ok=False,
                status="rejected",
                details=f"Lean exited with code {proc.returncode}.",
                elapsed_ms=int((time.time() - t0) * 1000),
                artifact=str(out_path),
            ))
            return False, checks, artifacts

        checks.append(CheckResult(
            name="lean_kernel_check",
            ok=True,
            status="accepted",
            details="Lean accepted the certificate file against the configured project/spec.",
            elapsed_ms=int((time.time() - t0) * 1000),
            artifact=str(out_path),
        ))

        # Axiom audit is best-effort; for a serious project run #print axioms inside the trusted project.
        combined = proc.stdout + "\n" + proc.stderr
        suspicious_axioms = []
        for line in combined.splitlines():
            m = re.search(r"axioms\s+.*?:\s*(.*)", line, re.IGNORECASE)
            if m:
                for token in re.split(r"[\s,]+", m.group(1).strip()):
                    token = token.strip()
                    if token and token not in APPROVED_AXIOM_NAMES:
                        suspicious_axioms.append(token)
        if suspicious_axioms:
            checks.append(CheckResult(
                name="lean_axiom_audit",
                ok=False,
                status="rejected",
                details="Disallowed or unaudited axioms detected: " + ", ".join(sorted(set(suspicious_axioms))),
            ))
            return False, checks, artifacts

        checks.append(CheckResult(
            name="lean_axiom_audit",
            ok=True,
            status="passed_or_no_axiom_output",
            details="No disallowed axioms were detected in available Lean output. For production, include #print axioms in the trusted project.",
        ))

        return True, checks, artifacts


# -----------------------------
# Candidate generation
# -----------------------------


class CandidateGenerator:
    """Generates finite exact candidates and proof-synthesis placeholders."""

    def __init__(self, run_dir: Path, smt_gate: FiniteSMTGate, ledger: Ledger):
        self.run_dir = run_dir
        self.smt_gate = smt_gate
        self.ledger = ledger

    def generate_finite_control_candidate(self, iteration: int, max_dimension: int) -> CandidateRecord:
        n = max(2, min(max_dimension, 2 + (iteration % max(1, max_dimension - 1))))
        roots = [fraction_from_decimal(z) for z in KNOWN_ZERO_ORDINATES[:n]]
        diag = list(roots)
        candidate_id = f"cand_{iteration:06d}_diag_N{n}_{sha256_text(str(diag))[:10]}"
        candidate_dir = self.run_dir / candidate_id
        candidate_dir.mkdir(parents=True, exist_ok=True)

        matrix_path = candidate_dir / "finite_matrix_diagonal.json"
        matrix_payload = {
            "warning": "Finite diagonal control candidate. This is NOT an RH proof.",
            "dimension": n,
            "diagonal_rationals": [fraction_to_str(q) for q in diag],
            "target_zero_rationals": [fraction_to_str(q) for q in roots],
            "interpretation": "A finite exact matrix matching finitely many rationalized zero ordinates.",
        }
        matrix_path.write_text(json.dumps(matrix_payload, indent=2), encoding="utf-8")

        finite_manifest_path = candidate_dir / "finite_manifest.json"

        record = CandidateRecord(
            candidate_id=candidate_id,
            created_at=utc_now(),
            family="finite_diagonal_control",
            dimension=n,
            status="FINITE_EVIDENCE_ONLY",
            summary=(
                "Exact finite control matrix generated. It can satisfy finite spectral checks, "
                "but it does not encode an infinite Hilbert-Pólya operator or prove RH."
            ),
            artifacts={"finite_matrix": str(matrix_path)},
            notes=[
                "Finite eigenvalue matching is intentionally quarantined from proof status.",
                "A real proof must produce an exact infinite object and a formal certificate against a trusted RH spec.",
            ],
        )

        record.checks.append(self.smt_gate.prove_real_symmetric_diagonal(diag))
        record.checks.append(self.smt_gate.prove_diagonal_spectral_identity(diag, roots))

        record.artifacts["finite_manifest"] = str(finite_manifest_path)
        finite_manifest_path.write_text(json.dumps(record.to_jsonable(), indent=2), encoding="utf-8")
        self.ledger.append({"event": "candidate_generated", "candidate": record.to_jsonable()})
        return record

    def write_lean_certificate_template(self, candidate: CandidateRecord) -> Path:
        candidate_dir = Path(candidate.artifacts["finite_manifest"]).parent
        template_path = candidate_dir / "RHCertificate.template.lean"
        template = f'''import RHCanonical.Spec

/-
Generated by {APP_NAME} {APP_VERSION} for candidate {candidate.candidate_id}.

This template intentionally contains no fake proof. To become a formal certificate,
replace the theorem body with a complete proof against the trusted imported target:
    RHCanonical.RiemannHypothesis

The verifier rejects files containing sorry/admit/axiom/constant or local redefinitions
of RiemannHypothesis.
-/

theorem rh_certificate : RHCanonical.RiemannHypothesis := by
  -- Complete formal proof goes here. The harness will reject this template as incomplete.
  -- Do not insert sorry/admit/axiom; they are forbidden by the gate.
  exact RHCanonical.proof_not_supplied
'''
        template_path.write_text(template, encoding="utf-8")
        return template_path


# -----------------------------
# Application state and worker
# -----------------------------


class AppState:
    def __init__(self, run_root: Path):
        self.run_root = run_root
        self.run_root.mkdir(parents=True, exist_ok=True)
        self.ledger = Ledger(self.run_root)
        self.lock = threading.RLock()
        self.running = False
        self.stop_event = threading.Event()
        self.worker: Optional[threading.Thread] = None
        self.config = RunConfig()
        self.logs: List[str] = []
        self.candidates: List[CandidateRecord] = []
        self.verified_certificate: Optional[Dict[str, Any]] = None
        self.last_error: Optional[str] = None
        self.iteration = 0
        self.started_at: Optional[str] = None
        self.finished_at: Optional[str] = None

    def log(self, msg: str) -> None:
        line = f"[{utc_now()}] {msg}"
        with self.lock:
            self.logs.append(line)
            self.logs = self.logs[-500:]
        self.ledger.append({"event": "log", "message": msg})

    def to_jsonable(self) -> Dict[str, Any]:
        with self.lock:
            return {
                "app": APP_NAME,
                "version": APP_VERSION,
                "running": self.running,
                "started_at": self.started_at,
                "finished_at": self.finished_at,
                "iteration": self.iteration,
                "config": asdict(self.config),
                "z3_available": z3 is not None,
                "lean_command": FormalCertificateVerifier().lean_command(),
                "last_error": self.last_error,
                "verified_certificate": self.verified_certificate,
                "candidates": [c.to_jsonable() for c in self.candidates[-50:]],
                "logs": self.logs[-200:],
                "run_root": str(self.run_root),
                "ledger_tail": self.ledger.read_tail(40),
            }

    def start(self, config: RunConfig) -> bool:
        with self.lock:
            if self.running:
                return False
            self.config = config
            self.stop_event.clear()
            self.running = True
            self.started_at = utc_now()
            self.finished_at = None
            self.last_error = None
            self.worker = threading.Thread(target=self._run_worker, name="rh-proof-foundry-worker", daemon=True)
            self.worker.start()
            self.log("Search loop started.")
            return True

    def stop(self) -> None:
        self.stop_event.set()
        self.log("Stop requested.")

    def _run_worker(self) -> None:
        try:
            smt_gate = FiniteSMTGate(timeout_ms=self.config.z3_timeout_ms)
            generator = CandidateGenerator(self.run_root, smt_gate, self.ledger)
            verifier = FormalCertificateVerifier()

            for local_i in range(self.config.max_iterations):
                if self.stop_event.is_set():
                    break
                with self.lock:
                    self.iteration += 1
                    iteration = self.iteration

                candidate = generator.generate_finite_control_candidate(iteration, self.config.max_dimension)
                template_path = generator.write_lean_certificate_template(candidate)
                candidate.artifacts["lean_template"] = str(template_path)
                with self.lock:
                    self.candidates.append(candidate)
                    self.candidates = self.candidates[-200:]

                ok_checks = sum(1 for c in candidate.checks if c.ok)
                self.log(f"Generated {candidate.candidate_id}: {ok_checks}/{len(candidate.checks)} finite checks passed; status={candidate.status}.")

                # Strictly do not promote finite candidates to proof. We only verify a user/prover-supplied Lean certificate.
                # This hook is left here so future proof synthesis can submit a source string to verifier.verify(...).
                if self.verified_certificate:
                    break

                time.sleep(max(0.0, self.config.sleep_seconds))

        except Exception:
            tb = traceback.format_exc()
            with self.lock:
                self.last_error = tb
            self.ledger.append({"event": "worker_error", "traceback": tb})
        finally:
            with self.lock:
                self.running = False
                self.finished_at = utc_now()
            self.log("Search loop finished.")

    def verify_user_lean_source(self, source: str, label: str = "manual") -> Dict[str, Any]:
        proof_id = f"proof_{safe_slug(label)}_{sha256_text(source)[:12]}"
        proof_dir = self.run_root / proof_id
        verifier = FormalCertificateVerifier()
        ok, checks, artifacts = verifier.verify(source, proof_dir)
        record = {
            "proof_id": proof_id,
            "created_at": utc_now(),
            "status": "FORMAL_CERTIFICATE_ACCEPTED_BY_CONFIGURED_THEOREM_PROVER" if ok else "FORMAL_CERTIFICATE_REJECTED_OR_NOT_RUN",
            "ok": ok,
            "checks": [asdict(c) for c in checks],
            "artifacts": artifacts,
            "official_verification": "PENDING_EXTERNAL_PUBLICATION_COMMUNITY_AND_CMI_REVIEW",
            "note": (
                "Internal acceptance means the configured theorem prover accepted the certificate against the imported trusted spec. "
                "It is not official Clay verification."
            ),
        }
        (proof_dir / "certificate_record.json").write_text(json.dumps(record, indent=2), encoding="utf-8")
        self.ledger.append({"event": "formal_certificate_checked", "record": record})
        with self.lock:
            if ok:
                self.verified_certificate = record
                self.running = False
                self.stop_event.set()
            self.logs.append(f"[{utc_now()}] Formal certificate check result: {record['status']}.")
        return record


# -----------------------------
# Web frontend
# -----------------------------


INDEX_HTML = r"""
<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>RH Proof Foundry</title>
  <style>
    :root { color-scheme: light dark; }
    body { font-family: system-ui, -apple-system, Segoe UI, Roboto, sans-serif; margin: 0; background: Canvas; color: CanvasText; }
    header { padding: 18px 22px; border-bottom: 1px solid color-mix(in srgb, CanvasText 15%, transparent); }
    main { display: grid; grid-template-columns: minmax(320px, 420px) 1fr; gap: 16px; padding: 16px; }
    section { border: 1px solid color-mix(in srgb, CanvasText 15%, transparent); border-radius: 14px; padding: 14px; background: color-mix(in srgb, Canvas 96%, CanvasText 4%); }
    h1 { margin: 0; font-size: 22px; }
    h2 { margin: 0 0 10px; font-size: 16px; }
    label { display: block; font-size: 13px; margin: 10px 0 4px; opacity: .9; }
    input, textarea, button { font: inherit; }
    input, textarea { width: 100%; box-sizing: border-box; padding: 8px; border-radius: 8px; border: 1px solid color-mix(in srgb, CanvasText 20%, transparent); background: Canvas; color: CanvasText; }
    textarea { min-height: 180px; font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; font-size: 12px; }
    button { padding: 9px 12px; margin: 8px 6px 0 0; border-radius: 999px; border: 1px solid color-mix(in srgb, CanvasText 20%, transparent); cursor: pointer; }
    pre { white-space: pre-wrap; overflow-wrap: anywhere; max-height: 360px; overflow: auto; background: color-mix(in srgb, Canvas 90%, CanvasText 10%); padding: 10px; border-radius: 10px; font-size: 12px; }
    .pill { display: inline-block; padding: 3px 8px; border-radius: 999px; border: 1px solid color-mix(in srgb, CanvasText 20%, transparent); font-size: 12px; }
    .ok { color: #0a7a22; }
    .bad { color: #b00020; }
    .grid { display: grid; grid-template-columns: repeat(2, minmax(0,1fr)); gap: 8px; }
    .candidate { margin-bottom: 10px; padding: 10px; border-radius: 10px; background: color-mix(in srgb, Canvas 92%, CanvasText 8%); }
    .small { font-size: 12px; opacity: .82; }
    @media (max-width: 860px) { main { grid-template-columns: 1fr; } }
  </style>
</head>
<body>
  <header>
    <h1>RH Proof Foundry</h1>
    <div class="small">Neuro-symbolic harness: finite candidate search → Z3 finite gate → Lean trusted-spec certificate gate → archived proof record.</div>
  </header>
  <main>
    <div>
      <section>
        <h2>Controls</h2>
        <div class="grid">
          <div><label>Max iterations</label><input id="max_iterations" type="number" value="20" min="1" max="100000" /></div>
          <div><label>Max finite dimension</label><input id="max_dimension" type="number" value="8" min="2" max="20" /></div>
          <div><label>Z3 timeout ms</label><input id="z3_timeout_ms" type="number" value="10000" min="100" /></div>
          <div><label>Sleep seconds</label><input id="sleep_seconds" type="number" value="0.2" min="0" step="0.1" /></div>
        </div>
        <label>Run label</label><input id="run_label" value="default" />
        <button onclick="startRun()">Start search</button>
        <button onclick="stopRun()">Stop</button>
        <button onclick="refresh()">Refresh</button>
      </section>
      <section style="margin-top:16px">
        <h2>Formal Lean certificate check</h2>
        <p class="small">The accepted certificate must import <code>RHCanonical.Spec</code> and prove <code>theorem rh_certificate : RHCanonical.RiemannHypothesis</code>. The gate rejects <code>sorry</code>, <code>admit</code>, local axioms/constants, and local RH redefinitions.</p>
        <label>Label</label><input id="proof_label" value="manual" />
        <label>Lean source</label><textarea id="lean_source">import RHCanonical.Spec

theorem rh_certificate : RHCanonical.RiemannHypothesis := by
  exact RHCanonical.proof_not_supplied
</textarea>
        <button onclick="verifyLean()">Verify Lean certificate</button>
        <pre id="verify_result"></pre>
      </section>
    </div>
    <div>
      <section>
        <h2>Status</h2>
        <div id="status"></div>
      </section>
      <section style="margin-top:16px">
        <h2>Recent candidates</h2>
        <div id="candidates"></div>
      </section>
      <section style="margin-top:16px">
        <h2>Logs</h2>
        <pre id="logs"></pre>
      </section>
    </div>
  </main>
<script>
async function api(path, method='GET', body=null) {
  const opts = { method, headers: {} };
  if (body !== null) { opts.headers['Content-Type'] = 'application/json'; opts.body = JSON.stringify(body); }
  const r = await fetch(path, opts);
  return await r.json();
}
async function startRun() {
  const body = {
    max_iterations: Number(document.getElementById('max_iterations').value),
    max_dimension: Number(document.getElementById('max_dimension').value),
    z3_timeout_ms: Number(document.getElementById('z3_timeout_ms').value),
    sleep_seconds: Number(document.getElementById('sleep_seconds').value),
    run_label: document.getElementById('run_label').value
  };
  await api('/api/start', 'POST', body); refresh();
}
async function stopRun() { await api('/api/stop', 'POST', {}); refresh(); }
async function verifyLean() {
  const body = { label: document.getElementById('proof_label').value, source: document.getElementById('lean_source').value };
  const res = await api('/api/verify_lean', 'POST', body);
  document.getElementById('verify_result').textContent = JSON.stringify(res, null, 2);
  refresh();
}
function esc(s) { return String(s ?? '').replace(/[&<>"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;'}[c])); }
function renderCandidate(c) {
  const checks = (c.checks || []).map(k => `<li class="${k.ok ? 'ok':'bad'}">${esc(k.name)}: ${esc(k.status)} — ${esc(k.details)}</li>`).join('');
  const arts = Object.entries(c.artifacts || {}).map(([k,v]) => `<li>${esc(k)}: <code>${esc(v)}</code></li>`).join('');
  return `<div class="candidate"><strong>${esc(c.candidate_id)}</strong> <span class="pill">${esc(c.status)}</span><br><span class="small">family=${esc(c.family)} N=${esc(c.dimension)} created=${esc(c.created_at)}</span><p>${esc(c.summary)}</p><ul>${checks}</ul><details><summary>Artifacts</summary><ul>${arts}</ul></details></div>`;
}
async function refresh() {
  const s = await api('/api/status');
  document.getElementById('status').innerHTML = `
    <div>Running: <span class="pill ${s.running ? 'ok':'bad'}">${s.running}</span></div>
    <div>Iteration: ${esc(s.iteration)}</div>
    <div>Z3 available: <span class="pill">${esc(s.z3_available)}</span></div>
    <div>Lean command: <code>${esc(JSON.stringify(s.lean_command))}</code></div>
    <div>Run root: <code>${esc(s.run_root)}</code></div>
    <div>Verified certificate: <span class="pill ${s.verified_certificate ? 'ok':'bad'}">${s.verified_certificate ? esc(s.verified_certificate.status) : 'none'}</span></div>
    ${s.last_error ? `<pre class="bad">${esc(s.last_error)}</pre>` : ''}
  `;
  document.getElementById('candidates').innerHTML = (s.candidates || []).slice().reverse().map(renderCandidate).join('') || '<p class="small">No candidates yet.</p>';
  document.getElementById('logs').textContent = (s.logs || []).join('\n');
}
setInterval(refresh, 1500);
refresh();
</script>
</body>
</html>
"""


class RHHandler(BaseHTTPRequestHandler):
    server_version = "RHProofFoundry/0.2"

    def _state(self) -> AppState:
        return self.server.app_state  # type: ignore[attr-defined]

    def log_message(self, fmt: str, *args: Any) -> None:
        # Reduce console noise; events are available in the UI ledger.
        sys.stderr.write("%s - - [%s] %s\n" % (self.address_string(), self.log_date_time_string(), fmt % args))

    def do_GET(self) -> None:  # noqa: N802
        parsed = urlparse(self.path)
        if parsed.path == "/":
            text_response(self, INDEX_HTML)
            return
        if parsed.path == "/api/status":
            json_response(self, self._state().to_jsonable())
            return
        if parsed.path == "/api/ledger":
            json_response(self, self._state().ledger.read_tail(500))
            return
        json_response(self, {"error": "not found"}, status=404)

    def do_POST(self) -> None:  # noqa: N802
        parsed = urlparse(self.path)
        try:
            body = read_request_body(self)
            if parsed.path == "/api/start":
                cfg = RunConfig(
                    max_iterations=int(body.get("max_iterations", 20)),
                    max_dimension=max(2, min(20, int(body.get("max_dimension", 8)))),
                    z3_timeout_ms=max(100, int(body.get("z3_timeout_ms", 10_000))),
                    sleep_seconds=max(0.0, float(body.get("sleep_seconds", 0.2))),
                    run_label=safe_slug(str(body.get("run_label", "default"))),
                )
                started = self._state().start(cfg)
                json_response(self, {"started": started, "status": self._state().to_jsonable()})
                return
            if parsed.path == "/api/stop":
                self._state().stop()
                json_response(self, {"stopped": True, "status": self._state().to_jsonable()})
                return
            if parsed.path == "/api/verify_lean":
                source = str(body.get("source", ""))
                label = str(body.get("label", "manual"))
                if not source.strip():
                    json_response(self, {"error": "empty Lean source"}, status=400)
                    return
                record = self._state().verify_user_lean_source(source, label=label)
                json_response(self, record)
                return
            json_response(self, {"error": "not found"}, status=404)
        except Exception as e:
            json_response(self, {"error": repr(e), "traceback": traceback.format_exc()}, status=500)


# -----------------------------
# CLI
# -----------------------------


def make_run_root(base: Optional[str], label: str = "session") -> Path:
    base_dir = Path(base or os.environ.get("RH_FOUNDRY_RUN_DIR", "./rh_foundry_runs")).expanduser().resolve()
    stamp = _dt.datetime.now().strftime("%Y%m%d_%H%M%S")
    return base_dir / f"{stamp}_{safe_slug(label)}"


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Single-file RH neuro-symbolic proof-search harness.")
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=8765)
    parser.add_argument("--run-dir", default=None)
    parser.add_argument("--label", default="session")
    parser.add_argument("--headless-once", action="store_true", help="Run one finite candidate generation cycle and exit.")
    args = parser.parse_args(argv)

    run_root = make_run_root(args.run_dir, args.label)
    state = AppState(run_root)
    state.log(f"Initialized {APP_NAME} {APP_VERSION} at {run_root}")
    state.log("Finite numerical/spectral checks are never promoted to RH proof status.")
    state.log("Formal proof status requires a Lean certificate against RHCanonical.Spec.")

    if args.headless_once:
        cfg = RunConfig(max_iterations=1, max_dimension=4)
        state.start(cfg)
        while state.running:
            time.sleep(0.05)
        print(json.dumps(state.to_jsonable(), indent=2))
        return 0

    httpd = ThreadingHTTPServer((args.host, args.port), RHHandler)
    httpd.app_state = state  # type: ignore[attr-defined]
    url = f"http://{args.host}:{args.port}/"
    print(f"{APP_NAME} {APP_VERSION}")
    print(f"Serving UI at {url}")
    print(f"Run root: {run_root}")
    print("Press Ctrl+C to stop.")
    try:
        httpd.serve_forever(poll_interval=0.5)
    except KeyboardInterrupt:
        state.stop()
        print("\nStopped.")
    finally:
        httpd.server_close()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
