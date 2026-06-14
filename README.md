# RH Proof Foundry

**RH Proof Foundry** is a single-file Python research harness for experimenting with a neuro-symbolic workflow around the Riemann Hypothesis.

It is designed to separate three very different things:

1. **Finite numerical or algebraic evidence**
2. **SMT-checked finite constraints**
3. **A formal theorem-prover certificate for an infinite mathematical statement**

The project is intentionally conservative: finite spectral matches, Z3 checks, and numerical outputs are never promoted to a proof of the Riemann Hypothesis.

> **Important:** This repository does **not** currently prove the Riemann Hypothesis. It is a research harness for generating, checking, archiving, and eventually verifying candidate proof artifacts.

---

## What this project does

`rh_proof_foundry.py` provides a self-contained browser UI and backend using only the Python standard library.

It can:

- Run a local browser interface
- Generate finite spectral control candidates
- Save candidate artifacts, manifests, logs, and ledger entries
- Use exact rational arithmetic for finite checks
- Use Microsoft Z3, if installed, as an optional finite SMT gate
- Attempt to verify a Lean certificate against a trusted external RH specification
- Archive any accepted formal-certificate record as pending external review

The only internal proof-gate status is:

```text
FORMAL_CERTIFICATE_ACCEPTED_BY_CONFIGURED_THEOREM_PROVER
```

Even that means only that the locally configured theorem prover accepted the certificate against the trusted spec you supplied. It is not official mathematical, journal, community, or Clay Mathematics Institute verification.

---

## What this project does not claim

This project does **not** claim that:

- A finite matrix proves RH
- Matching finitely many known Riemann zero ordinates proves RH
- A zero numerical loss proves RH
- Z3 alone can prove RH
- A locally accepted file automatically qualifies for a Millennium Prize claim
- The included finite candidate generator is an infinite Hilbert–Pólya operator

The current built-in generator intentionally produces finite control candidates that are quarantined as:

```text
FINITE_EVIDENCE_ONLY
```

This makes the harness useful for pipeline development without allowing fake proof promotion.

---

## Architecture

```text
Browser UI
   ↓
Python backend
   ↓
Finite candidate generator
   ↓
Exact rational finite checks
   ↓
Optional Z3 finite SMT gate
   ↓
Lean certificate gate
   ↓
Archived artifact record
   ↓
External mathematical / publication / community verification
```

The intended long-term role of each component is:

| Component | Role |
|---|---|
| Python harness | Orchestration, UI, artifacts, logs |
| Candidate generator | Produces candidate structures or proof attempts |
| Exact rational checks | Avoids false confidence from floating point arithmetic |
| Z3 | Fast finite algebraic/logical rejection or confirmation |
| Lean/Lake | Formal proof checking against a trusted RH spec |
| External review | Human mathematical review, publication, and official assessment |

---

## Repository contents

A minimal repo can start with:

```text
.
├── rh_proof_foundry.py
├── README.md
├── .gitignore
└── LICENSE
```

Suggested `.gitignore`:

```gitignore
__pycache__/
*.pyc
.venv/
venv/
rh_foundry_runs/
.lake/
build/
.DS_Store
```

---

## Requirements

### Required

- Python 3.10 or newer

The core web UI and backend use only the Python standard library.

### Optional

For Z3 finite SMT checks:

```bash
pip install z3-solver
```

For formal certificate checking:

- Lean 4
- Lake
- A trusted Lean project containing `RHCanonical.Spec`

The Python harness does not ship a fake RH spec. This is deliberate.

---

## Quick start

Clone the repo and run:

```bash
python rh_proof_foundry.py --host 127.0.0.1 --port 8765
```

Then open:

```text
http://127.0.0.1:8765/
```

You should see the RH Proof Foundry UI with controls for starting and stopping finite candidate generation, viewing logs, and checking Lean certificate source.

---

## Headless smoke test

To run one candidate cycle and exit:

```bash
python rh_proof_foundry.py --headless-once
```

This prints a JSON status payload and creates a run directory containing candidate artifacts.

---

## CLI options

```bash
python rh_proof_foundry.py [options]
```

| Option | Default | Description |
|---|---:|---|
| `--host` | `127.0.0.1` | Host for the local web server |
| `--port` | `8765` | Port for the local web server |
| `--run-dir` | `./rh_foundry_runs` | Base output directory |
| `--label` | `session` | Label used in the run directory name |
| `--headless-once` | off | Run one finite candidate generation cycle and exit |

Example:

```bash
python rh_proof_foundry.py --run-dir ./runs --label experiment_001 --headless-once
```

---

## Environment variables

| Variable | Purpose |
|---|---|
| `RH_FOUNDRY_RUN_DIR` | Default base directory for run outputs |
| `RH_FOUNDRY_LEAN_CMD` | Command used to run Lean, for example `lake env lean` |

Example:

```bash
export RH_FOUNDRY_RUN_DIR=./rh_foundry_runs
export RH_FOUNDRY_LEAN_CMD="lake env lean"
python rh_proof_foundry.py
```

---

## Web API

The local server exposes a small JSON API.

### `GET /api/status`

Returns application state, recent candidates, logs, run directory, Z3 availability, and Lean command discovery.

### `GET /api/ledger`

Returns recent JSONL ledger events.

### `POST /api/start`

Starts the candidate generation loop.

Example payload:

```json
{
  "max_iterations": 20,
  "max_dimension": 8,
  "z3_timeout_ms": 10000,
  "sleep_seconds": 0.2,
  "run_label": "default"
}
```

### `POST /api/stop`

Requests the worker loop to stop.

### `POST /api/verify_lean`

Checks a Lean source string against the formal certificate gate.

Example payload:

```json
{
  "label": "manual_attempt",
  "source": "import RHCanonical.Spec\n\ntheorem rh_certificate : RHCanonical.RiemannHypothesis := by\n  exact some_complete_proof\n"
}
```

---

## Formal certificate requirements

A Lean certificate must import the trusted external spec:

```lean
import RHCanonical.Spec
```

and prove exactly:

```lean
theorem rh_certificate : RHCanonical.RiemannHypothesis := by
  -- complete proof here
```

The gate rejects files containing forbidden tokens such as:

```text
sorry
admit
axiom
constant
unsafe
set_option
```

It also rejects local redefinitions of the target RH statement, such as defining a local `RiemannHypothesis` or declaring a local `RHCanonical` namespace.

At the moment, the hygiene scanner is intentionally blunt and scans the whole submitted source. Avoid forbidden words even in comments when testing the gate.

---

## Output artifacts

Each run creates a timestamped directory such as:

```text
rh_foundry_runs/20260614_120000_session/
```

Inside, the harness may create:

```text
ledger.jsonl
cand_000001_diag_N3_.../
├── finite_matrix_diagonal.json
├── finite_manifest.json
└── RHCertificate.template.lean
proof_manual_.../
├── RHCertificate.lean
├── lean_stdout_stderr.txt
└── certificate_record.json
```

Common artifact types:

| File | Purpose |
|---|---|
| `ledger.jsonl` | Append-only event log |
| `finite_matrix_diagonal.json` | Exact finite control matrix data |
| `finite_manifest.json` | Candidate metadata and finite check results |
| `RHCertificate.template.lean` | Template for a future formal proof certificate |
| `RHCertificate.lean` | User/prover-submitted Lean certificate source |
| `lean_stdout_stderr.txt` | Captured theorem prover output |
| `certificate_record.json` | Formal certificate check result |

---

## Status meanings

| Status | Meaning |
|---|---|
| `FINITE_EVIDENCE_ONLY` | Candidate passed, failed, or skipped finite checks but is not an RH proof |
| `FORMAL_CERTIFICATE_REJECTED_OR_NOT_RUN` | Lean certificate failed hygiene, failed kernel check, or Lean was unavailable |
| `FORMAL_CERTIFICATE_ACCEPTED_BY_CONFIGURED_THEOREM_PROVER` | Local theorem prover accepted the submitted certificate against the configured trusted spec |
| `PENDING_EXTERNAL_PUBLICATION_COMMUNITY_AND_CMI_REVIEW` | Any internally accepted certificate still needs external human and official review |

---

## Installing Z3 support

Z3 is optional. Without it, the current finite diagonal control checks fall back to exact Python `Fraction` equality where possible.

Install Z3 with:

```bash
pip install z3-solver
```

Then restart the app. `/api/status` should report:

```json
"z3_available": true
```

---

## Installing Lean support

Lean is optional for running the UI, but required for formal certificate checking.

A typical workflow is:

```bash
# From inside your Lean project
lake env lean path/to/RHCertificate.lean
```

To let the Python harness use that command:

```bash
export RH_FOUNDRY_LEAN_CMD="lake env lean"
python rh_proof_foundry.py
```

The configured Lean project must provide:

```lean
import RHCanonical.Spec
```

and the imported module must define:

```lean
RHCanonical.RiemannHypothesis
```

The harness deliberately does not define this itself, because a self-defined target could make it too easy to prove a toy theorem instead of the real RH statement.

---

## Research direction

The current script is a proof-search harness, not a completed prover. Useful future work includes:

- Replacing the finite diagonal control generator with real candidate synthesis
- Adding a neural operator candidate generator
- Exporting exact symbolic operator definitions
- Generating Lean proof obligations from candidate structures
- Adding stronger Z3/SymPy checks for finite algebraic identities
- Formalizing the trusted RH target and analytic prerequisites in Lean
- Connecting candidate operators to a rigorous infinite-dimensional spectral theorem
- Producing reproducible proof manifests suitable for external review

---

## Development notes

Run one smoke test:

```bash
python rh_proof_foundry.py --headless-once
```

Run the UI:

```bash
python rh_proof_foundry.py
```

Start a search through the UI or with:

```bash
curl -X POST http://127.0.0.1:8765/api/start \
  -H 'Content-Type: application/json' \
  -d '{"max_iterations": 5, "max_dimension": 4, "z3_timeout_ms": 5000, "sleep_seconds": 0.1, "run_label": "curl_test"}'
```

Read status:

```bash
curl http://127.0.0.1:8765/api/status
```

Stop the worker:

```bash
curl -X POST http://127.0.0.1:8765/api/stop -H 'Content-Type: application/json' -d '{}'
```

---

## Security and trust model

This project runs local code and may invoke external binaries such as Lean/Lake through `RH_FOUNDRY_LEAN_CMD`.

Recommended precautions:

- Run only on your own machine or trusted infrastructure
- Do not expose the server publicly without authentication and hardening
- Treat submitted Lean source as executable input to a local toolchain
- Pin Lean, Lake, and mathlib versions for serious experiments
- Archive all artifacts, hashes, commands, and dependency versions
- Never treat finite numerical evidence as proof of RH

---

## Clay / prize note

A locally accepted formal certificate is not the same as official recognition. A serious result would still need human-readable exposition, expert review, publication, community acceptance, and any official process required by the relevant prize organization.

This repository is therefore best understood as proof-search infrastructure, not a prize-claiming mechanism.

---

## License

Add the license you want for the repository, for example MIT, Apache-2.0, or a private/proprietary license.

---

## Disclaimer

This software is experimental research infrastructure. It is intended to help organize candidate generation, finite checking, and formal certificate attempts. It does not currently contain a proof of the Riemann Hypothesis and should not be represented as doing so.
