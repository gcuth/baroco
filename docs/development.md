# Development

How to build, test and change baroco. Read [design.md](design.md) first for the architecture.

## Setup

- [elan](https://github.com/leanprover/elan) for Lean; `lean-toolchain` pins the version (4.36.0).
- [uv](https://docs.astral.sh/uv/) and Python 3.11 or later for the MCP server in `mcp/`.

```sh
lake build        # the library and the executable (.lake/build/bin/baroco)
lake test         # the Lean tests
lake lint         # the Lean linters

cd mcp
uv sync           # the Python environment, from uv.lock
uv run pytest     # the Python tests; they drive the built executable
```

Run everything, exactly as CI does, before each commit:

```sh
scripts/ci.sh
```

CI (`.github/workflows/ci.yml`) runs that script on Linux and macOS with Python 3.11 and 3.14.

## Layout

| Path | Content |
|---|---|
| `Baroco/` | the Lean library: every check |
| `Baroco/Source/` | L0 and L1: bytes, blocks, inline spans, tokens, words; alignment of two versions |
| `Baroco/Syntax/` | L2: the Universal Dependencies scheme, validation of an annotation, derived views (clauses, subjects, noun phrases) |
| `Baroco/Lexicon/` | word classes and triggers as data; the audit |
| `Baroco/Oblig/` | obligations: generation and discharge |
| `Baroco/Read/` | a reading and its well-formedness; the blind packet; the intent sheet; comparison of readings |
| `Baroco/Arg/` | L5: the argument map, schemes and critical questions, attacks, labels, proposition status |
| `Baroco/State/` | profiles, the reader state after each unit, and the coherence checks (T3) |
| `Baroco/Logic/` | L6: terms and forms, the parser, semantics, propositional validity, finite models and their search, the tactic set, modal logic, the verdict procedure |
| `Baroco/Validity/` | the validity checks (T4), built on `Logic/` |
| `Baroco/Style/` | the style rules; `Pack/` has one module per pack |
| `Baroco/Report/` | findings, the report, source waivers, Argdown export |
| `Baroco/Cert/` | the certificate generator (T5) |
| `Baroco/Command/` | one module per subcommand |
| `Baroco/Wire/` | JSON and text formats, the command line, SHA-256 |
| `Main.lean` | the executable |
| `BarocoTest/` | the Lean tests, mirroring `Baroco/` |
| `mcp/baroco_mcp/` | the MCP server: `server.py` (tools), `store.py` (workspace), `procs.py` (child processes), `prover.py` (runs Lean), `parser.py` (optional UD parser) |
| `mcp/tests/` | the Python tests |
| `kit/` | the manual and protocol texts served by `guide`; subagent files; the skill |
| `lexicon/`, `profiles/` | data: word classes, triggers, common words; the three profiles |
| `schema/` | a JSON Schema for each wire format |
| `fixtures/` | test data |
| `eval/` | evaluation sets and their scripts |
| `scripts/` | `ci.sh`, `bump.sh`, `forbidden.sh` |
| `LICENSES/` | third-party notices |

## Rules for code

### Tests first

A check is not written before its fixtures exist. Every style rule has at least three fixtures that fire and three that do not; every other check has at least two of each.

### The checking path is total

Every function that contributes to a verdict must be one the Lean kernel can evaluate, because a certificate re-runs it there. The checking path is everything under `Baroco/` outside `Baroco/Wire/`. On it there must be no `partial` definition, `unsafe`, `implemented_by`, `extern` or well-founded recursion. Nowhere may there be `sorry`, `native_decide` or an `axiom`.

Two mechanisms enforce this:

- `scripts/forbidden.sh` greps the sources. It reads text, not syntax, so **do not write those words in comments either**. `scripts/forbidden.test.sh` tests it against `fixtures/forbidden/`.
- `BarocoTest/Audit.lean` inspects the compiled environment as part of `lake test`. It also rejects any axiom other than `propext`, `Classical.choice` and `Quot.sound`.

### Strict tools

Lean builds with `autoImplicit` off, every linter on and warnings as errors. Python passes `ruff` with every rule, `mypy --strict`, `pyright` strict, and `pytest` with 100% branch coverage. `mcp/pyproject.toml` lists the few exceptions with their reasons. Do not suppress a warning; fix the code.

### Keep the kernel in mind

Code on the checking path runs in the kernel during certification, where string comparison is slow and nothing is cached. [certificate.md](certificate.md#cost) explains the conventions that follow from this (words carry numeric codes; checks compare numbers).

### Plain data and functions

Lean code is structures and total functions. Python code is functions and dataclasses, and makes no decision about a check.

## Tests

### Lean tests

`BarocoTest/` mirrors `Baroco/`. Tests are `#guard` lines and `example … := by decide` on small literals, so they run when the module compiles.

### Golden tests

`fixtures/golden/<subcommand>/<case>.in.json` is a request and `<case>.out.json` the expected response. `pytest` sends each request to the built executable and compares. A response with an `error` field means the executable must reject the request. Every subcommand needs at least one case of each kind.

The golden cases double as schema examples: every request and response is validated against `schema/`, and a request that the executable rejects for its form must also violate its schema.

Placeholders in fixture files: `{{version}}` is the executable's version. For `certify`, whose response contains the generated Lean file, `{{cert}}` is the SHA-256 of that file and `{{job}}` its first eight digits; the file itself is checked by running Lean on it, not by comparison.

### The oracle

`mcp/tests/oracle.py` and its companions (`oracle_syntax`, `oracle_oblig`, `oracle_reading`, `oracle_logic`, `oracle_valid`, `oracle_state`, `oracle_diff`, `oracle_intent`) are an independent model of the executable in plain Python. A test asserts that the golden files are exactly what the oracle produces, so the Lean implementation and the Python model must agree on every recorded case.

After a deliberate change to a format or a message, regenerate the files and review the diff:

```sh
cd mcp && uv run python -m tests.oracle
```

The `guide` cases are not generated: they record the kit texts, and are updated by hand when those texts change.

### Other fixtures

| Directory | Content |
|---|---|
| `fixtures/rules/<rule>.json` | cases for one style rule: a text and the expected hits. A case can carry a syntax annotation, a reading, registers or rule settings |
| `fixtures/syntax/malformed/` | CoNLL-U files with a fault. `# expect = SYN-ECHO 2 3` names the finding that validation must give |
| `fixtures/schema/<format>/valid`, `invalid` | examples for the formats that are not a request or response; the executable must also accept the valid ones and reject the invalid ones |
| `fixtures/proofs/` | proof files for two steps of the worked example, as the executable writes them |
| `fixtures/forbidden/` | sources that `forbidden.sh` must accept or reject |
| `fixtures/draft/words.txt` | the fixed word list from which the acceptance tests build their 5,000-word draft |
| `fixtures/lexicon/`, `fixtures/profiles/` | the lexicon and the profiles that the server tests use: the repository's base lexicon, triggers and common words (as links), an empty house lexicon, and the three profiles with empty backgrounds |

The owner edits `lexicon/house.json` and the background lists in `profiles/`. The tests therefore never read those two: they run the server against the frozen copies in `fixtures/`, so the suite gives the same result whatever the house style is. The evaluation scripts in `eval/` do use the owner's files, as a real measurement should.

### Acceptance tests

`mcp/tests/test_acceptance*.py` run the server end to end and hold these budgets:

| Operation | Budget |
|---|---|
| `doc_open` on 5,000 words, all rules | 2 s |
| `check` at T3 on 5,000 words with two readings | 3 s |
| a propositional step at T4 | 0.2 s |
| a certificate for 2,000 words | 10 min |

They also run the worked example (a four-sentence cosmological argument) from source text to report and to certificate, and check that a blind reader driven only by tool results can complete a reading.

Tests that need Lean (`test_acceptance_certificate.py`, `test_acceptance_validity.py`, parts of `test_prover.py`) are slow; the certificate tests alone take several minutes.

## Things that are generated or compiled in

- Kit texts: `Main.lean` embeds `kit/usage.md` and `kit/protocols/*.md` with `include_str`. After editing one, run `lake build`. Tests pin their structure: the tool table, the scheme and critical-question tables, the check tables and one sample output must match the executable; each section must stay under 40,000 characters, because a subagent cannot open a file and Claude Code spills larger results to disk.
- `Baroco/Source/NfcData.lean` holds the Unicode tables for the NFC quick check. It is generated: `cd mcp && uv run python -m tests.unicode_tables`. A test compares the two.
- The version: `lakefile.toml` holds it and `mcp/pyproject.toml` repeats it; a test fails if they differ.

## Releasing

```sh
scripts/bump.sh <major.minor.patch>   # lakefile.toml, pyproject.toml, uv.lock
scripts/ci.sh
git commit -am "…" && git tag v<version>
```

Versions follow Semantic Versioning. A change a user can see raises the minor number; anything else raises the patch number.

The wire schema id (`"schema": "baroco/0.1"`) names the wire format, not the release. It changes only when a released format changes, and readers require an exact match: there is no compatibility layer.
