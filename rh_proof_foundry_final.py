#!/usr/bin/env python3
"""
rh_proof_foundry_final.py

Final-build single-file frontend/backend harness for RH-oriented neuro-symbolic
proof search, formal proof gating, and proof-packet archival.

This file is intentionally honest:
  - It does not contain a new proof of the Riemann Hypothesis.
  - It does not promote finite numerical/spectral evidence to proof status.
  - It can generate the full proof-obligation package for a Hilbert-Pólya route.
  - It can verify a supplied/found Lean certificate against a trusted external
    formal RH specification.
  - It can build a Clay-style submission dossier only after the configured
    theorem prover accepts the infinite theorem and the trusted-spec audit passes.

The only status that means the internal formal gate passed is:
  FORMAL_CERTIFICATE_ACCEPTED_PROOF_GRADE_LOCAL

Even that status means local formal verification only. Official acceptance and
prize eligibility remain matters for publication, community review, and CMI.

Run UI:
  python rh_proof_foundry_final.py --host 127.0.0.1 --port 8765

Headless smoke test:
  python rh_proof_foundry_final.py --headless-once

Create proof-obligation packet:
  python rh_proof_foundry_final.py --make-proof-packet --label hp-route

Verify a Lean certificate file:
  python rh_proof_foundry_final.py --verify-lean-file RHCertificate.lean

Optional dependencies:
  pip install z3-solver
  # Install Lean 4 / Lake separately.

Environment variables:
  RH_FOUNDRY_LEAN_CMD                 e.g. "lake env lean" or "/path/to/lean"
  RH_FOUNDRY_RUN_DIR                  output directory, default ./rh_foundry_runs
  RH_FOUNDRY_TRUSTED_SPEC_PATH        path to trusted RHCanonical/Spec.lean
  RH_FOUNDRY_TRUSTED_SPEC_SHA256      expected sha256 of that trusted spec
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
import shlex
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
from typing import Any, Dict, Iterable, List, Optional, Tuple
from urllib.parse import parse_qs, urlparse

try:
    import z3  # type: ignore
except Exception:  # pragma: no cover - optional dependency
    z3 = None

APP_NAME = "RH Proof Foundry"
APP_VERSION = "1.0.0-final"

# Decimal approximations of the first non-trivial zero ordinates. They are used
# only for finite control candidates and are converted to exact rationals before
# symbolic finite checks. They are not proof data for RH.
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

# Active Lean code patterns rejected by the formal gate. Comments are stripped
# before scanning, so explanatory template comments can mention these words.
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

APPROVED_LEAN_AXIOMS = {
    # Lean/mathlib commonly reports these foundational axioms for classical math.
    # Tighten this after a full foundation audit of your project.
    "Classical.choice",
    "propext",
    "Quot.sound",
}

MILLION_DOLLAR_PROOF_OBLIGATIONS = [
    "Define the canonical formal target RHCanonical.RiemannHypothesis using the canonical Riemann zeta function.",
    "Define an exact Hilbert space Hspace, not a floating-point approximation.",
    "Define a dense domain D for the proposed operator H.",
    "Define H as an exact operator on D with no learned floating constants unless converted to certified exact objects.",
    "Prove D is dense in Hspace.",
    "Prove H maps D into Hspace and is linear on D.",
    "Prove H is symmetric on D.",
    "Prove H is self-adjoint, for example via equality of H and its adjoint, resolvent criteria, or deficiency indices.",
    "Prove the spectral theorem applies to H in the required form.",
    "Prove a spectral identity linking Spec(H) exactly to the non-trivial zeta-zero ordinates.",
    "Prove every non-trivial zeta zero produces a spectral point of H: no missing spectrum.",
    "Prove every relevant spectral point of H corresponds to a non-trivial zeta zero: no extra spectrum.",
    "Prove multiplicities are handled correctly.",
    "Prove the construction covers all zeros, not only finitely many checked zeros.",
    "Derive that every non-trivial zero has real part 1/2 from self-adjointness and the spectral identity.",
    "Export the final theorem exactly as: theorem rh_certificate : RHCanonical.RiemannHypothesis.",
]

PROOF_OBLIGATIONS_MD = """# Hilbert--Polya Proof Obligations for a Clay-Level RH Certificate

This packet is generated by RH Proof Foundry. It is not a proof. It is the
checklist that a proof certificate must satisfy before the software will mark it
as locally proof-grade.

## Required final theorem

```lean
import RHCanonical.Spec

theorem rh_certificate : RHCanonical.RiemannHypothesis := by
  -- complete proof term
```

The certificate must prove the canonical imported target. It must not redefine
`RiemannHypothesis` locally.

## Required mathematical construction

1. Define the canonical Riemann zeta function and the canonical statement of RH
   in the trusted `RHCanonical.Spec` dependency.
2. Construct an exact Hilbert space `Hspace`.
3. Construct an exact dense domain `D`.
4. Construct an exact operator `H` on `D`.
5. Prove `D` is dense.
6. Prove `H` is linear and well-defined on `D`.
7. Prove `H` is symmetric.
8. Prove `H` is self-adjoint.
9. Prove the spectral theorem applies.
10. Prove `Spec(H)` equals the ordinates of all non-trivial zeta zeros, with
    multiplicity.
11. Prove no zeta zero is missing from the spectrum.
12. Prove no spectral point is extra.
13. Derive `RHCanonical.RiemannHypothesis`.

## What does not count

- Floating-point eigenvalue agreement.
- Finite matching of the first `N` zeros.
- A local toy definition of RH.
- A proof that uses local untrusted assumptions.
- A certificate accepted only because the trusted spec was replaced by a fake
  file.

## Internal verification status meanings

- `FINITE_EVIDENCE_ONLY`: useful experiment, not a proof.
- `FORMAL_CERTIFICATE_ACCEPTED_BUT_SPEC_TRUST_UNVERIFIED`: Lean accepted the
  certificate, but the trusted-spec hash was not pinned or did not pass audit.
- `FORMAL_CERTIFICATE_ACCEPTED_PROOF_GRADE_LOCAL`: Lean accepted the certificate,
  the trusted-spec hash passed, static hygiene passed, and no disallowed axioms
  were detected. This is still not official Clay acceptance.
"""

LEAN_CERTIFICATE_TEMPLATE = """import RHCanonical.Spec

/-
RH Proof Foundry certificate template.

Replace the hole below with a complete formal proof against the trusted imported
statement RHCanonical.RiemannHypothesis. This template is expected to be rejected
until the proof term is filled.
-/

theorem rh_certificate : RHCanonical.RiemannHypothesis := by
  exact ?complete_formal_proof
"""

CLAY_DOSSIER_TEMPLATE = """# RH Proof Foundry Dossier

Status: {status}
Generated at: {created_at}
Proof id: {proof_id}

## Claimed theorem target

```lean
theorem rh_certificate : RHCanonical.RiemannHypothesis
```

## Internal verification summary

{verification_summary}

## Artifact checksums

{checksums}

## Important note

This dossier is an archival package for external mathematical review. It is not
an official Clay Mathematics Institute submission or acceptance notice. Official
recognition depends on publication, mathematical community review, and the
relevant prize rules.
"""

# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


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


def fraction_from_decimal(text: str, max_denominator: int = 10**45) -> Fraction:
    return Fraction(text).limit_denominator(max_denominator)


def fraction_to_str(q: Fraction) -> str:
    return f"{q.numerator}/{q.denominator}" if q.denominator != 1 else str(q.numerator)


def strip_lean_comments(source: str) -> str:
    """Remove Lean line and block comments before static code hygiene checks."""
    out: List[str] = []
    i = 0
    depth = 0
    while i < len(source):
        if depth == 0 and source.startswith("--", i):
            j = source.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
            continue
        if source.startswith("/-", i):
            depth += 1
            i += 2
            continue
        if depth > 0 and source.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth == 0:
            out.append(source[i])
        else:
            if source[i] == "\n":
                out.append("\n")
        i += 1
    return "".join(out)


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


# ---------------------------------------------------------------------------
# Data models
# ---------------------------------------------------------------------------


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


# ---------------------------------------------------------------------------
# Z3 finite algebraic gate
# ---------------------------------------------------------------------------


class FiniteSMTGate:
    """Exact finite-dimensional checks. Useful filters, never RH proof."""

    def __init__(self, timeout_ms: int = 10_000):
        self.timeout_ms = timeout_ms

    def z3_available(self) -> bool:
        return z3 is not None

    def _z3_q(self, q: Fraction):
        assert z3 is not None
        return z3.RealVal(fraction_to_str(q))

    def prove_real_symmetric_diagonal(self, diag: List[Fraction]) -> CheckResult:
        t0 = time.time()
        name = "finite_exact_self_adjointness"
        if z3 is None:
            return CheckResult(
                name=name,
                ok=True,
                status="proved_by_construction",
                details="A diagonal real Fraction matrix is exactly symmetric. Z3 not installed.",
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
            return CheckResult(name, True, "proved_by_z3", "Z3 proved exact finite real symmetry.", elapsed)
        if res == z3.sat:
            return CheckResult(name, False, "counterexample", "Z3 found finite asymmetry.", elapsed, model=str(solver.model()))
        return CheckResult(name, False, "unknown", f"Z3 returned unknown: {solver.reason_unknown()}", elapsed)

    def prove_diagonal_spectral_identity(self, diag: List[Fraction], target_roots: List[Fraction]) -> CheckResult:
        t0 = time.time()
        name = "finite_exact_spectral_identity"
        if len(diag) != len(target_roots):
            return CheckResult(name, False, "failed", "Dimension mismatch.")
        if z3 is None:
            ok = sorted(diag) == sorted(target_roots)
            return CheckResult(
                name=name,
                ok=ok,
                status="proved_by_fraction_fallback" if ok else "failed",
                details="Z3 not installed; exact Fraction equality used for diagonal control matrix.",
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
        solver.add(z3.Not(z3.ForAll([x], z3.simplify(p_h == p_t))))
        res = solver.check()
        elapsed = int((time.time() - t0) * 1000)
        if res == z3.unsat:
            return CheckResult(name, True, "proved_by_z3", "Z3 proved exact finite characteristic identity.", elapsed)
        if res == z3.sat:
            return CheckResult(name, False, "counterexample", "Z3 found polynomial mismatch.", elapsed, model=str(solver.model()))
        return CheckResult(name, False, "unknown", f"Z3 returned unknown: {solver.reason_unknown()}", elapsed)


# ---------------------------------------------------------------------------
# Formal Lean certificate gate
# ---------------------------------------------------------------------------


class FormalCertificateVerifier:
    """
    Gate for an actual infinite theorem certificate.

    The verifier does not prove RH. It checks a certificate file that must prove:
        theorem rh_certificate : RHCanonical.RiemannHypothesis
    against a trusted external spec.
    """

    def __init__(self, timeout_seconds: int = 120):
        self.timeout_seconds = timeout_seconds

    def lean_command(self) -> Optional[List[str]]:
        env_cmd = os.environ.get("RH_FOUNDRY_LEAN_CMD", "").strip()
        if env_cmd:
            return shlex.split(env_cmd)
        lake = shutil.which("lake")
        if lake:
            return [lake, "env", "lean"]
        lean = shutil.which("lean")
        if lean:
            return [lean]
        return None

    def static_hygiene(self, source: str) -> CheckResult:
        t0 = time.time()
        active = strip_lean_comments(source)
        for pattern in FORBIDDEN_LEAN_PATTERNS:
            if re.search(pattern, active):
                return CheckResult(
                    name="lean_static_hygiene",
                    ok=False,
                    status="rejected",
                    details=f"Forbidden active Lean pattern matched: {pattern}",
                    elapsed_ms=int((time.time() - t0) * 1000),
                )
        for pattern in REQUIRED_LEAN_PATTERNS:
            if not re.search(pattern, active):
                return CheckResult(
                    name="lean_static_hygiene",
                    ok=False,
                    status="rejected",
                    details=f"Required target pattern missing: {pattern}",
                    elapsed_ms=int((time.time() - t0) * 1000),
                )
        return CheckResult(
            name="lean_static_hygiene",
            ok=True,
            status="passed",
            details="Required trusted-target theorem shape present and no forbidden active tokens found.",
            elapsed_ms=int((time.time() - t0) * 1000),
        )

    def trusted_spec_audit(self) -> CheckResult:
        t0 = time.time()
        spec_path_text = os.environ.get("RH_FOUNDRY_TRUSTED_SPEC_PATH", "").strip()
        expected = os.environ.get("RH_FOUNDRY_TRUSTED_SPEC_SHA256", "").strip().lower()
        if not spec_path_text or not expected:
            return CheckResult(
                name="trusted_spec_hash_audit",
                ok=False,
                status="missing",
                details=(
                    "Set RH_FOUNDRY_TRUSTED_SPEC_PATH and RH_FOUNDRY_TRUSTED_SPEC_SHA256 "
                    "to pin the canonical RH spec. Without this, Lean acceptance is not proof-grade."
                ),
                elapsed_ms=int((time.time() - t0) * 1000),
            )
        spec_path = Path(spec_path_text).expanduser().resolve()
        if not spec_path.exists():
            return CheckResult(
                name="trusted_spec_hash_audit",
                ok=False,
                status="missing_file",
                details=f"Trusted spec path does not exist: {spec_path}",
                elapsed_ms=int((time.time() - t0) * 1000),
            )
        got = sha256_file(spec_path)
        ok = got.lower() == expected
        return CheckResult(
            name="trusted_spec_hash_audit",
            ok=ok,
            status="passed" if ok else "rejected",
            details=(f"Trusted spec sha256={got}." if ok else f"Trusted spec sha256 mismatch: got {got}, expected {expected}."),
            elapsed_ms=int((time.time() - t0) * 1000),
            artifact=str(spec_path),
        )

    def _run_lean(self, source_path: Path, cwd: Path) -> Tuple[int, str, str, int, Optional[str]]:
        cmd = self.lean_command()
        if not cmd:
            return 127, "", "Lean/Lake not found. Set RH_FOUNDRY_LEAN_CMD or install Lean 4.", 0, None
        t0 = time.time()
        try:
            proc = subprocess.run(
                cmd + [str(source_path)],
                cwd=str(cwd),
                text=True,
                capture_output=True,
                timeout=self.timeout_seconds,
            )
            return proc.returncode, proc.stdout, proc.stderr, int((time.time() - t0) * 1000), " ".join(cmd)
        except subprocess.TimeoutExpired as e:
            return 124, e.stdout or "", e.stderr or f"Lean timed out after {self.timeout_seconds}s.", int((time.time() - t0) * 1000), " ".join(cmd)
        except Exception as e:
            return 126, "", repr(e), int((time.time() - t0) * 1000), " ".join(cmd)

    def _parse_axioms(self, combined_output: str) -> List[str]:
        tokens: List[str] = []
        for line in combined_output.splitlines():
            low = line.lower()
            if "axiom" not in low and "depends on" not in low:
                continue
            # Lean output shapes vary. Parse bracket lists and whitespace/comma lists.
            bracket = re.search(r"\[(.*?)\]", line)
            payload = bracket.group(1) if bracket else line.split(":")[-1]
            for raw in re.split(r"[\s,]+", payload):
                token = raw.strip().strip("[]{}()'")
                token = re.sub(r"\x1b\[[0-9;]*m", "", token)
                if not token:
                    continue
                if token.lower() in {"axioms", "axiom", "depends", "on", "theorem", "declaration"}:
                    continue
                if token.endswith(":"):
                    token = token[:-1]
                if "." in token or token in {"propext"}:
                    tokens.append(token)
        return sorted(set(tokens))

    def verify(self, source: str, proof_dir: Path) -> Tuple[bool, bool, List[CheckResult], Dict[str, str]]:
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
            return False, False, checks, artifacts

        trust = self.trusted_spec_audit()
        checks.append(trust)

        rc, stdout, stderr, elapsed, cmd_text = self._run_lean(proof_path, proof_dir)
        out_path = proof_dir / "lean_stdout_stderr.txt"
        out_path.write_text(stdout + "\n--- STDERR ---\n" + stderr, encoding="utf-8")
        artifacts["lean_output"] = str(out_path)
        artifacts["lean_output_sha256"] = sha256_file(out_path)
        if cmd_text:
            artifacts["lean_command"] = cmd_text

        if rc != 0:
            checks.append(CheckResult(
                name="lean_kernel_check",
                ok=False,
                status="rejected" if rc not in {124, 127} else ("timeout" if rc == 124 else "not_run"),
                details=f"Lean exited with code {rc}.",
                elapsed_ms=elapsed,
                artifact=str(out_path),
                model=(stdout + "\n" + stderr)[-4000:],
            ))
            return False, False, checks, artifacts

        checks.append(CheckResult(
            name="lean_kernel_check",
            ok=True,
            status="accepted",
            details="Lean accepted the certificate against the configured project/import path.",
            elapsed_ms=elapsed,
            artifact=str(out_path),
        ))

        audit_path = proof_dir / "RHCertificate.axiom_audit.lean"
        audit_path.write_text(source + "\n\n#print axioms rh_certificate\n", encoding="utf-8")
        artifacts["lean_axiom_audit_source"] = str(audit_path)
        artifacts["lean_axiom_audit_source_sha256"] = sha256_file(audit_path)
        rc2, stdout2, stderr2, elapsed2, _ = self._run_lean(audit_path, proof_dir)
        axout_path = proof_dir / "lean_axiom_audit_output.txt"
        axout_path.write_text(stdout2 + "\n--- STDERR ---\n" + stderr2, encoding="utf-8")
        artifacts["lean_axiom_audit_output"] = str(axout_path)
        artifacts["lean_axiom_audit_output_sha256"] = sha256_file(axout_path)
        if rc2 != 0:
            checks.append(CheckResult(
                name="lean_axiom_audit",
                ok=False,
                status="not_completed",
                details=f"Axiom audit file exited with code {rc2}.",
                elapsed_ms=elapsed2,
                artifact=str(axout_path),
                model=(stdout2 + "\n" + stderr2)[-4000:],
            ))
            return True, False, checks, artifacts

        used_axioms = self._parse_axioms(stdout2 + "\n" + stderr2)
        disallowed = sorted(set(used_axioms) - APPROVED_LEAN_AXIOMS)
        artifacts["lean_axioms_detected"] = json.dumps(used_axioms)
        if disallowed:
            checks.append(CheckResult(
                name="lean_axiom_audit",
                ok=False,
                status="rejected",
                details="Disallowed/unaudited axioms detected: " + ", ".join(disallowed),
                elapsed_ms=elapsed2,
                artifact=str(axout_path),
            ))
            return True, False, checks, artifacts

        checks.append(CheckResult(
            name="lean_axiom_audit",
            ok=True,
            status="passed",
            details="No disallowed axioms detected. Detected axioms: " + (", ".join(used_axioms) if used_axioms else "none reported"),
            elapsed_ms=elapsed2,
            artifact=str(axout_path),
        ))

        proof_grade = trust.ok and all(c.ok for c in checks)
        return True, proof_grade, checks, artifacts


# ---------------------------------------------------------------------------
# Proof-packet/dossier builder
# ---------------------------------------------------------------------------


class ProofPacketBuilder:
    def __init__(self, run_root: Path, ledger: Ledger):
        self.run_root = run_root
        self.ledger = ledger

    def create_packet(self, label: str = "hilbert_polya_route") -> Dict[str, Any]:
        packet_id = f"proof_packet_{safe_slug(label)}_{_dt.datetime.now().strftime('%Y%m%d_%H%M%S')}"
        packet_dir = self.run_root / packet_id
        packet_dir.mkdir(parents=True, exist_ok=True)

        obligations_path = packet_dir / "PROOF_OBLIGATIONS.md"
        obligations_path.write_text(PROOF_OBLIGATIONS_MD, encoding="utf-8")

        template_path = packet_dir / "RHCertificate.template.lean"
        template_path.write_text(LEAN_CERTIFICATE_TEMPLATE, encoding="utf-8")

        manifest = {
            "packet_id": packet_id,
            "created_at": utc_now(),
            "app": APP_NAME,
            "version": APP_VERSION,
            "status": "PROOF_OBLIGATION_PACKET_NOT_A_PROOF",
            "required_final_theorem": "theorem rh_certificate : RHCanonical.RiemannHypothesis",
            "obligations": MILLION_DOLLAR_PROOF_OBLIGATIONS,
            "trusted_spec_required_env": {
                "RH_FOUNDRY_TRUSTED_SPEC_PATH": "path to RHCanonical/Spec.lean",
                "RH_FOUNDRY_TRUSTED_SPEC_SHA256": "sha256 hash of trusted spec file",
            },
        }
        manifest_path = packet_dir / "proof_packet_manifest.json"
        manifest_path.write_text(json.dumps(manifest, indent=2), encoding="utf-8")

        trusted_template = {
            "description": "Fill this after choosing the canonical RH formal spec.",
            "trusted_spec_path_env": "RH_FOUNDRY_TRUSTED_SPEC_PATH",
            "trusted_spec_sha256_env": "RH_FOUNDRY_TRUSTED_SPEC_SHA256",
            "lean_version": "pin externally",
            "mathlib_version": "pin externally",
            "lake_manifest_sha256": "pin externally",
        }
        trusted_path = packet_dir / "trusted_manifest.template.json"
        trusted_path.write_text(json.dumps(trusted_template, indent=2), encoding="utf-8")

        draft_dossier = packet_dir / "CLAY_DOSSIER_DRAFT.md"
        draft_dossier.write_text(
            CLAY_DOSSIER_TEMPLATE.format(
                status="DRAFT_NOT_SUBMISSION_READY",
                created_at=utc_now(),
                proof_id=packet_id,
                verification_summary="No formal proof certificate has been accepted yet.",
                checksums="Generated packet files only; no accepted proof certificate.",
            ),
            encoding="utf-8",
        )

        checksums_path = packet_dir / "checksums.sha256"
        lines = []
        for path in sorted(packet_dir.iterdir()):
            if path.is_file() and path.name != "checksums.sha256":
                lines.append(f"{sha256_file(path)}  {path.name}")
        checksums_path.write_text("\n".join(lines) + "\n", encoding="utf-8")

        record = {
            "packet_id": packet_id,
            "status": "PROOF_OBLIGATION_PACKET_NOT_A_PROOF",
            "created_at": utc_now(),
            "artifacts": {
                "dir": str(packet_dir),
                "proof_obligations": str(obligations_path),
                "lean_template": str(template_path),
                "manifest": str(manifest_path),
                "trusted_manifest_template": str(trusted_path),
                "draft_dossier": str(draft_dossier),
                "checksums": str(checksums_path),
            },
        }
        self.ledger.append({"event": "proof_packet_created", "record": record})
        return record

    def build_submission_dossier(self, certificate_record: Optional[Dict[str, Any]]) -> Dict[str, Any]:
        dossier_id = f"submission_dossier_{_dt.datetime.now().strftime('%Y%m%d_%H%M%S')}"
        dossier_dir = self.run_root / dossier_id
        dossier_dir.mkdir(parents=True, exist_ok=True)

        if not certificate_record:
            status = "PENDING_FORMAL_CERTIFICATE_NOT_SUBMISSION_READY"
            proof_id = "none"
            verification_summary = "No formal certificate has been accepted. This dossier is a placeholder."
            source_artifacts: Dict[str, str] = {}
        else:
            proof_id = str(certificate_record.get("proof_id", "unknown"))
            proof_grade = bool(certificate_record.get("proof_grade_ok"))
            accepted = bool(certificate_record.get("accepted_by_lean"))
            if proof_grade:
                status = "LOCAL_PROOF_GRADE_PACKET_READY_FOR_EXTERNAL_PUBLICATION_REVIEW"
            elif accepted:
                status = "LEAN_ACCEPTED_BUT_TRUST_AUDIT_NOT_PROOF_GRADE"
            else:
                status = "CERTIFICATE_REJECTED_NOT_SUBMISSION_READY"
            checks = certificate_record.get("checks", [])
            verification_summary = "\n".join(
                f"- {c.get('name')}: {c.get('status')} — {c.get('details')}" for c in checks
            ) or "No checks recorded."
            source_artifacts = dict(certificate_record.get("artifacts", {}))

        checksums_lines: List[str] = []
        copied: Dict[str, str] = {}
        for key, value in source_artifacts.items():
            p = Path(str(value))
            if p.exists() and p.is_file():
                dest = dossier_dir / safe_slug(f"{key}_{p.name}")
                shutil.copy2(p, dest)
                copied[key] = str(dest)
                checksums_lines.append(f"{sha256_file(dest)}  {dest.name}")
            elif isinstance(value, str) and len(value) < 1000:
                # Small metadata values such as command strings or JSON lists.
                meta_path = dossier_dir / safe_slug(f"{key}.txt")
                meta_path.write_text(value, encoding="utf-8")
                copied[key] = str(meta_path)
                checksums_lines.append(f"{sha256_file(meta_path)}  {meta_path.name}")

        dossier_path = dossier_dir / "CLAY_SUBMISSION_DOSSIER.md"
        dossier_path.write_text(
            CLAY_DOSSIER_TEMPLATE.format(
                status=status,
                created_at=utc_now(),
                proof_id=proof_id,
                verification_summary=verification_summary,
                checksums="\n".join(checksums_lines) if checksums_lines else "No proof artifacts copied.",
            ),
            encoding="utf-8",
        )
        checksums_lines.append(f"{sha256_file(dossier_path)}  {dossier_path.name}")
        checksums_path = dossier_dir / "checksums.sha256"
        checksums_path.write_text("\n".join(checksums_lines) + "\n", encoding="utf-8")

        record = {
            "dossier_id": dossier_id,
            "created_at": utc_now(),
            "status": status,
            "proof_id": proof_id,
            "artifacts": {
                "dir": str(dossier_dir),
                "dossier": str(dossier_path),
                "checksums": str(checksums_path),
                **copied,
            },
            "official_verification": "PENDING_EXTERNAL_PUBLICATION_COMMUNITY_AND_CMI_REVIEW",
        }
        (dossier_dir / "dossier_record.json").write_text(json.dumps(record, indent=2), encoding="utf-8")
        self.ledger.append({"event": "submission_dossier_built", "record": record})
        return record


# ---------------------------------------------------------------------------
# Candidate generation
# ---------------------------------------------------------------------------


class CandidateGenerator:
    """Generates finite exact controls plus proof-obligation packets."""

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
            "interpretation": "Finite exact matrix matching finitely many rationalized zero ordinates.",
            "quarantine_reason": "Finite spectral matching cannot prove a universal infinite theorem.",
        }
        matrix_path.write_text(json.dumps(matrix_payload, indent=2), encoding="utf-8")

        record = CandidateRecord(
            candidate_id=candidate_id,
            created_at=utc_now(),
            family="finite_diagonal_control",
            dimension=n,
            status="FINITE_EVIDENCE_ONLY",
            summary=(
                "Exact finite control matrix generated. It can pass finite spectral checks, "
                "but it does not define an infinite Hilbert-Pólya operator or prove RH."
            ),
            artifacts={"finite_matrix": str(matrix_path)},
            notes=[
                "Finite evidence is quarantined from proof status.",
                "A real proof must be a formal certificate for the imported infinite RH theorem.",
            ],
        )

        record.checks.append(self.smt_gate.prove_real_symmetric_diagonal(diag))
        record.checks.append(self.smt_gate.prove_diagonal_spectral_identity(diag, roots))

        finite_manifest_path = candidate_dir / "finite_manifest.json"
        record.artifacts["finite_manifest"] = str(finite_manifest_path)
        finite_manifest_path.write_text(json.dumps(record.to_jsonable(), indent=2), encoding="utf-8")
        self.ledger.append({"event": "candidate_generated", "candidate": record.to_jsonable()})
        return record


# ---------------------------------------------------------------------------
# Application state and worker
# ---------------------------------------------------------------------------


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
        self.proof_packets: List[Dict[str, Any]] = []
        self.dossiers: List[Dict[str, Any]] = []
        self.verified_certificate: Optional[Dict[str, Any]] = None
        self.last_certificate: Optional[Dict[str, Any]] = None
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
        verifier = FormalCertificateVerifier()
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
                "lean_command": verifier.lean_command(),
                "trusted_spec_path": os.environ.get("RH_FOUNDRY_TRUSTED_SPEC_PATH", ""),
                "trusted_spec_sha256_set": bool(os.environ.get("RH_FOUNDRY_TRUSTED_SPEC_SHA256", "")),
                "last_error": self.last_error,
                "last_certificate": self.last_certificate,
                "verified_certificate": self.verified_certificate,
                "proof_packets": self.proof_packets[-20:],
                "dossiers": self.dossiers[-20:],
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

            for _ in range(self.config.max_iterations):
                if self.stop_event.is_set():
                    break
                with self.lock:
                    self.iteration += 1
                    iteration = self.iteration

                candidate = generator.generate_finite_control_candidate(iteration, self.config.max_dimension)
                with self.lock:
                    self.candidates.append(candidate)
                    self.candidates = self.candidates[-200:]

                ok_checks = sum(1 for c in candidate.checks if c.ok)
                self.log(f"Generated {candidate.candidate_id}: {ok_checks}/{len(candidate.checks)} finite checks passed; status={candidate.status}.")

                if self.verified_certificate:
                    self.log("A proof-grade local formal certificate exists; stopping finite search loop.")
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

    def create_proof_packet(self, label: str = "hilbert_polya_route") -> Dict[str, Any]:
        record = ProofPacketBuilder(self.run_root, self.ledger).create_packet(label)
        with self.lock:
            self.proof_packets.append(record)
        self.log(f"Created proof-obligation packet {record['packet_id']}.")
        return record

    def verify_user_lean_source(self, source: str, label: str = "manual") -> Dict[str, Any]:
        proof_id = f"proof_{safe_slug(label)}_{sha256_text(source)[:12]}"
        proof_dir = self.run_root / proof_id
        verifier = FormalCertificateVerifier()
        accepted, proof_grade, checks, artifacts = verifier.verify(source, proof_dir)
        if proof_grade:
            status = "FORMAL_CERTIFICATE_ACCEPTED_PROOF_GRADE_LOCAL"
        elif accepted:
            status = "FORMAL_CERTIFICATE_ACCEPTED_BUT_SPEC_TRUST_UNVERIFIED"
        else:
            status = "FORMAL_CERTIFICATE_REJECTED_OR_NOT_RUN"
        record = {
            "proof_id": proof_id,
            "created_at": utc_now(),
            "status": status,
            "accepted_by_lean": accepted,
            "proof_grade_ok": proof_grade,
            "checks": [asdict(c) for c in checks],
            "artifacts": artifacts,
            "official_verification": "PENDING_EXTERNAL_PUBLICATION_COMMUNITY_AND_CMI_REVIEW",
            "note": (
                "This is a local formal gate. Official validation requires external publication, "
                "expert review, and any applicable prize-process review."
            ),
        }
        proof_dir.mkdir(parents=True, exist_ok=True)
        (proof_dir / "certificate_record.json").write_text(json.dumps(record, indent=2), encoding="utf-8")
        self.ledger.append({"event": "formal_certificate_checked", "record": record})
        with self.lock:
            self.last_certificate = record
            if proof_grade:
                self.verified_certificate = record
                self.running = False
                self.stop_event.set()
            self.logs.append(f"[{utc_now()}] Formal certificate check result: {status}.")
        if proof_grade:
            dossier = self.build_dossier()
            self.log(f"Built proof-grade local dossier {dossier['dossier_id']}.")
        return record

    def build_dossier(self) -> Dict[str, Any]:
        builder = ProofPacketBuilder(self.run_root, self.ledger)
        record = builder.build_submission_dossier(self.verified_certificate or self.last_certificate)
        with self.lock:
            self.dossiers.append(record)
        self.log(f"Built dossier {record['dossier_id']} with status {record['status']}.")
        return record


# ---------------------------------------------------------------------------
# Web frontend
# ---------------------------------------------------------------------------


INDEX_HTML = r"""
<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>RH Proof Foundry Final</title>
  <style>
    :root { color-scheme: light dark; }
    body { font-family: system-ui, -apple-system, Segoe UI, Roboto, sans-serif; margin: 0; line-height: 1.45; }
    header { padding: 22px 28px; border-bottom: 1px solid color-mix(in srgb, CanvasText 20%, transparent); }
    main { display: grid; grid-template-columns: minmax(320px, 520px) 1fr; gap: 16px; padding: 16px; }
    section { border: 1px solid color-mix(in srgb, CanvasText 20%, transparent); border-radius: 14px; padding: 14px; background: color-mix(in srgb, Canvas 96%, CanvasText 4%); }
    h1 { margin: 0 0 6px; }
    h2 { margin: 0 0 10px; font-size: 18px; }
    label { display: block; font-size: 13px; margin-top: 8px; opacity: .85; }
    input, textarea, button { font: inherit; box-sizing: border-box; }
    input, textarea { width: 100%; padding: 8px; border-radius: 8px; border: 1px solid color-mix(in srgb, CanvasText 25%, transparent); background: Canvas; color: CanvasText; }
    textarea { min-height: 220px; font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; font-size: 13px; }
    button { margin: 8px 6px 0 0; padding: 8px 12px; border-radius: 8px; border: 1px solid color-mix(in srgb, CanvasText 25%, transparent); cursor: pointer; }
    pre, code { font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; font-size: 12px; white-space: pre-wrap; }
    .grid { display: grid; grid-template-columns: 1fr 1fr; gap: 8px; }
    .pill { display: inline-block; padding: 2px 7px; border-radius: 999px; background: color-mix(in srgb, CanvasText 12%, transparent); font-size: 12px; }
    .ok { color: #138a36; }
    .bad { color: #b00020; }
    .warn { color: #9a6700; }
    .candidate, .packet, .dossier { margin-bottom: 10px; padding: 10px; border-radius: 10px; background: color-mix(in srgb, Canvas 92%, CanvasText 8%); }
    .small { font-size: 12px; opacity: .82; }
    @media (max-width: 900px) { main { grid-template-columns: 1fr; } }
  </style>
</head>
<body>
  <header>
    <h1>RH Proof Foundry — Final Build</h1>
    <div class="small">Finite search + Z3 finite gate + Hilbert–Pólya proof-obligation packet + Lean trusted-spec certificate gate + dossier archive.</div>
  </header>
  <main>
    <div>
      <section>
        <h2>Finite candidate search</h2>
        <div class="grid">
          <div><label>Max iterations</label><input id="max_iterations" type="number" value="20" min="1" max="100000" /></div>
          <div><label>Max finite dimension</label><input id="max_dimension" type="number" value="8" min="2" max="20" /></div>
          <div><label>Z3 timeout ms</label><input id="z3_timeout_ms" type="number" value="10000" min="100" /></div>
          <div><label>Sleep seconds</label><input id="sleep_seconds" type="number" value="0.2" min="0" step="0.1" /></div>
        </div>
        <label>Run label</label><input id="run_label" value="default" />
        <button onclick="startRun()">Start finite search</button>
        <button onclick="stopRun()">Stop</button>
        <button onclick="refresh()">Refresh</button>
      </section>

      <section style="margin-top:16px">
        <h2>Million-dollar proof packet</h2>
        <p class="small">Creates the formal Hilbert–Pólya proof-obligation packet. This is not a proof; it is the checklist and Lean target a real certificate must satisfy.</p>
        <label>Packet label</label><input id="packet_label" value="hilbert_polya_route" />
        <button onclick="createPacket()">Create proof-obligation packet</button>
        <button onclick="buildDossier()">Build dossier from latest certificate</button>
      </section>

      <section style="margin-top:16px">
        <h2>Formal Lean certificate check</h2>
        <p class="small">Accepted source must import <code>RHCanonical.Spec</code> and prove <code>theorem rh_certificate : RHCanonical.RiemannHypothesis</code>. Set <code>RH_FOUNDRY_TRUSTED_SPEC_PATH</code> and <code>RH_FOUNDRY_TRUSTED_SPEC_SHA256</code> for proof-grade local status.</p>
        <label>Label</label><input id="proof_label" value="manual" />
        <label>Lean source</label><textarea id="lean_source">import RHCanonical.Spec

theorem rh_certificate : RHCanonical.RiemannHypothesis := by
  exact ?complete_formal_proof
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
        <h2>Proof packets & dossiers</h2>
        <div id="packets"></div>
        <div id="dossiers"></div>
      </section>
      <section style="margin-top:16px">
        <h2>Recent finite candidates</h2>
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
async function createPacket() {
  const res = await api('/api/create_proof_packet', 'POST', {label: document.getElementById('packet_label').value});
  document.getElementById('verify_result').textContent = JSON.stringify(res, null, 2);
  refresh();
}
async function buildDossier() {
  const res = await api('/api/build_dossier', 'POST', {});
  document.getElementById('verify_result').textContent = JSON.stringify(res, null, 2);
  refresh();
}
async function verifyLean() {
  const body = { label: document.getElementById('proof_label').value, source: document.getElementById('lean_source').value };
  const res = await api('/api/verify_lean', 'POST', body);
  document.getElementById('verify_result').textContent = JSON.stringify(res, null, 2);
  refresh();
}
function esc(s) { return String(s ?? '').replace(/[&<>\"]/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','\"':'&quot;'}[c])); }
function renderCandidate(c) {
  const checks = (c.checks || []).map(k => `<li class="${k.ok ? 'ok':'bad'}">${esc(k.name)}: ${esc(k.status)} — ${esc(k.details)}</li>`).join('');
  const arts = Object.entries(c.artifacts || {}).map(([k,v]) => `<li>${esc(k)}: <code>${esc(v)}</code></li>`).join('');
  return `<div class="candidate"><strong>${esc(c.candidate_id)}</strong> <span class="pill">${esc(c.status)}</span><br><span class="small">family=${esc(c.family)} N=${esc(c.dimension)} created=${esc(c.created_at)}</span><p>${esc(c.summary)}</p><ul>${checks}</ul><details><summary>Artifacts</summary><ul>${arts}</ul></details></div>`;
}
function renderPacket(p) {
  const arts = Object.entries(p.artifacts || {}).map(([k,v]) => `<li>${esc(k)}: <code>${esc(v)}</code></li>`).join('');
  return `<div class="packet"><strong>${esc(p.packet_id)}</strong> <span class="pill warn">${esc(p.status)}</span><ul>${arts}</ul></div>`;
}
function renderDossier(d) {
  const arts = Object.entries(d.artifacts || {}).map(([k,v]) => `<li>${esc(k)}: <code>${esc(v)}</code></li>`).join('');
  return `<div class="dossier"><strong>${esc(d.dossier_id)}</strong> <span class="pill ${String(d.status).includes('READY') ? 'ok':'warn'}">${esc(d.status)}</span><ul>${arts}</ul></div>`;
}
async function refresh() {
  const s = await api('/api/status');
  document.getElementById('status').innerHTML = `
    <div>Running: <span class="pill ${s.running ? 'ok':'bad'}">${s.running}</span></div>
    <div>Iteration: ${esc(s.iteration)}</div>
    <div>Z3 available: <span class="pill">${esc(s.z3_available)}</span></div>
    <div>Lean command: <code>${esc(JSON.stringify(s.lean_command))}</code></div>
    <div>Trusted spec path: <code>${esc(s.trusted_spec_path || '(not set)')}</code></div>
    <div>Trusted spec hash set: <span class="pill">${esc(s.trusted_spec_sha256_set)}</span></div>
    <div>Run root: <code>${esc(s.run_root)}</code></div>
    <div>Verified certificate: <span class="pill ${s.verified_certificate ? 'ok':'bad'}">${s.verified_certificate ? esc(s.verified_certificate.status) : 'none'}</span></div>
    ${s.last_error ? `<pre class="bad">${esc(s.last_error)}</pre>` : ''}
  `;
  document.getElementById('packets').innerHTML = (s.proof_packets || []).slice().reverse().map(renderPacket).join('') || '<p class="small">No proof packets yet.</p>';
  document.getElementById('dossiers').innerHTML = (s.dossiers || []).slice().reverse().map(renderDossier).join('') || '<p class="small">No dossiers yet.</p>';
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
    server_version = "RHProofFoundryFinal/1.0"

    def _state(self) -> AppState:
        return self.server.app_state  # type: ignore[attr-defined]

    def log_message(self, fmt: str, *args: Any) -> None:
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
            if parsed.path == "/api/create_proof_packet":
                record = self._state().create_proof_packet(str(body.get("label", "hilbert_polya_route")))
                json_response(self, record)
                return
            if parsed.path == "/api/build_dossier":
                record = self._state().build_dossier()
                json_response(self, record)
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


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def make_run_root(base: Optional[str], label: str = "session") -> Path:
    base_dir = Path(base or os.environ.get("RH_FOUNDRY_RUN_DIR", "./rh_foundry_runs")).expanduser().resolve()
    stamp = _dt.datetime.now().strftime("%Y%m%d_%H%M%S")
    return base_dir / f"{stamp}_{safe_slug(label)}"


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Final RH proof-search/proof-certificate harness.")
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=8765)
    parser.add_argument("--run-dir", default=None)
    parser.add_argument("--label", default="session")
    parser.add_argument("--headless-once", action="store_true", help="Run one finite candidate generation cycle and exit.")
    parser.add_argument("--make-proof-packet", action="store_true", help="Create a Hilbert-Pólya proof-obligation packet and exit.")
    parser.add_argument("--verify-lean-file", default=None, help="Verify a Lean certificate file and exit.")
    parser.add_argument("--print-obligations", action="store_true", help="Print proof obligations and exit.")
    args = parser.parse_args(argv)

    if args.print_obligations:
        print(PROOF_OBLIGATIONS_MD)
        return 0

    run_root = make_run_root(args.run_dir, args.label)
    state = AppState(run_root)
    state.log(f"Initialized {APP_NAME} {APP_VERSION} at {run_root}")
    state.log("Finite numerical/spectral checks are never promoted to RH proof status.")
    state.log("Proof-grade local status requires Lean acceptance plus trusted-spec hash audit.")

    if args.make_proof_packet:
        record = state.create_proof_packet(args.label)
        print(json.dumps(record, indent=2))
        return 0

    if args.verify_lean_file:
        source_path = Path(args.verify_lean_file).expanduser().resolve()
        if not source_path.exists():
            print(json.dumps({"error": f"Lean file not found: {source_path}"}, indent=2), file=sys.stderr)
            return 2
        record = state.verify_user_lean_source(source_path.read_text(encoding="utf-8"), label=source_path.stem)
        print(json.dumps(record, indent=2))
        return 0 if record.get("proof_grade_ok") else 1

    if args.headless_once:
        cfg = RunConfig(max_iterations=1, max_dimension=4)
        state.start(cfg)
        while state.running:
            time.sleep(0.05)
        # Also create a proof-obligation packet so headless runs show the full final-build capability.
        state.create_proof_packet("headless_obligations")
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
