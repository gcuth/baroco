# Certificates

A certificate is a Lean file that restates the results of baroco's checks for one version of a document and one reader's reading, as theorems. Lean's kernel checks it. The results then no longer rest on the compiled checker: they rest on the definitions of the checks, the kernel, and three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

A certificate describes the document as it is. Each theorem states an exact result, which may be a non-empty list of faults: a text with an open obligation gets a theorem that says so, and an invalid step gets `step_<id>_invalid`. **A certified document is not a faultless one.** Read what the theorems state.

A certificate also says nothing about whether the reading is right, or whether the lexicon is complete. It is about the text as this reader read it.

## Making one

1. If the reading has forms, run `check` with tier `T4` first. A step that needs a proof gets its verdict there, and a step with no verdict gets no theorem.
2. Call `certify` with the handle and the reader. It writes the file, starts Lean on it, and returns at once with a job handle such as `essay-3f9a@v001#1a2b3c4d`, the list of theorems with what each states, and the reason for each step that has none.
3. Call `job` with the job handle until the state is no longer `running`.

| State | Meaning | What to do |
|---|---|---|
| `running` | Lean is checking the file | ask again later |
| `certified` | Lean accepted the file, and every theorem uses permitted axioms only | read the theorems |
| `failed` | Lean rejected the file, a theorem is unproved, or the kernel replay failed | if a reading, an annotation or the lexicon changed since `certify`, call `certify` again |
| `stopped` | the run hit its time limit | certify a shorter document, or try again when the machine is idle |
| `lost` | the server stopped before the run ended | call `certify` again |

A version has one certificate. Calling `certify` again replaces it and stops a job that is still running.

## What the file contains

The file is `cert/Cert.lean` in the version's directory. Everything in it is in the namespace `Certificate`.

### Literals

The literals are definitions whose values are the data of the workspace: `source`, `parts` (the blocks), `lexicon`, `settings` (rule settings), `annotations` (the syntax annotation in force for each paragraph), `reading`, and one `profile_<name>` per profile. Three more (`parses`, `paras`, `obligations`) are derived, and a theorem pins each of them to the others.

Client text enters the file only inside string and character literals of printed values. The file contains no Lean code written by a client.

### Guards

The guards are `#guard` lines that read each workspace file with `include_str`, parse it with the wire parser, and compare the result with the literal. They tie the literals to the files. Lean's evaluator runs them; they are tests, not theorems. If a file changes afterwards, the certificate no longer checks.

### Theorems

Each theorem states the result of one check on the literals, and most are proved by `decide +kernel`: the kernel evaluates the check.

| Theorem | States |
|---|---|
| `cover_ok` | the blocks, tokens and words account for every byte of the source, once |
| `syntax_wf` | each annotation in force is a well-formed annotation of its paragraph's words |
| `doc_is` | the paragraphs as the checks read them: words, sentences, quoted words |
| `obligations_are` | the obligations the document raises |
| `reading_wf`, `reading_scope` | the reading is well formed; the paragraphs it reads |
| `open_obligations` | the unanswered obligations in those paragraphs |
| `style_idle` | the style rules that did not run (off, or missing a layer) |
| `audit_clarity` | the lexicon audit for the `clarity` pack |
| `style_<pack>` | the rules of the pack that fail. `style_clarity` exists only if the audit certifies the pack |
| `step_<id>_forms` | the forms of a deductive step are those of the reading |
| `step_<id>_valid` / `_invalid` | the premises entail the conclusion, or do not |
| `alt_<id>_<n>_…` | the same, for each live alternative form |
| `step_<id>_frames` | for a modal step, the frame condition of each modality |
| `commitments_forms`, `commitments_clash` | only if the author's commitments are inconsistent |
| `labels`, `labels_questions` | the label of each step: under the map's attacks, and with the reader's critical questions |
| `trace_<profile>` | the coherence findings for each profile: check, severity and place |

Read `style_<pack>` together with `style_idle`. An empty list of failing rules does not mean every rule ran.

The style theorems evaluate the rules as this one reader reads the document. `report` evaluates them for every reader, so it can list more.

Step verdicts are proved, not evaluated:

| Verdict | Proof |
|---|---|
| valid by truth table | `propValid_sound (by decide +kernel)` |
| valid by proof | `by baroco_fo`: the certificate does not trust the earlier run; it proves the step again |
| valid because the premises are inconsistent | `Entails.of_fls` with one of the two above |
| invalid | `countermodel_refutes <model> (by decide +kernel)`: the file names the model and the kernel evaluates the forms in it |

A modal step is stated as a modal entailment over Kripke models, and proved through the library theorems `modalEntails_of_entails` and `countermodel_refutes_modal`. Those theorems establish that the translation into first-order logic is correct, so a reader of the certificate does not have to trust it.

### Axioms

The file ends with `#print axioms` for every theorem. The server reads the output and classifies each theorem:

- `proved`: Lean printed its axioms and all are permitted.
- `forbidden`: the proof uses another axiom. A proof that Lean did not accept shows up here, because Lean records it as depending on `sorryAx`. A proof that trusted the compiler would depend on `Lean.ofReduceBool`.
- `unchecked`: Lean printed nothing for it.

A run certifies the file only if Lean accepted the whole file and every theorem is `proved`.

## Kernel replay

After Lean accepts the file, the server replays it with the toolchain's kernel checker (`leanchecker --fresh`). The checker re-verifies every declaration of the file and of the modules it imports, without the elaborator. It is a second line of defence. A replay that fails makes the job `failed`; a replay that times out, or a toolchain without the checker, leaves the state alone and is recorded. The replay does not look at axioms; the axiom check does that.

## What is stored

| File under `cert/` | Content |
|---|---|
| `Cert.lean` | the certificate file |
| `lexicon/<name>.json`, `profiles/<name>.json` | the lexicon documents and profiles the certificate is about, so that a later edit does not change it |
| `job.json` | the job: version, reader, versions of baroco and Lean, each theorem and what it states, content hashes |
| `run.json` | what the server read from Lean's run: accepted or not, timed out or not, the axioms printed, the duration |
| `certificate.json` | the result: state, versions, hashes of source, reading and lexicon, each theorem with its state and axioms, the duration, the replay |

The text of a `job` result gives the one-sentence summary:

> For source bd0d29d3719a, reading b1@95a79eb6ec9e, lexicon c092f0223806 and baroco `<version>` on Lean 4.36.0: the file states these results.

## Cost

The kernel evaluates every check, and it is far slower than compiled code. Expect about 10 seconds for one paragraph, 40 seconds for 440 words and 3 minutes for 2,000 words. The server allows 10 minutes, so a text much beyond 3,000 words must be certified in parts. The replay adds about a minute, most of it spent on the library itself.

Three design choices keep the kernel's work tractable. Anyone changing the checks should know them.

- No string comparison on the hot path. The kernel compares numbers quickly and strings slowly. A word holds its characters as a list, and its key is also encoded as a number (`Word.code`). A check that reads every word converts the class members to numbers once and then compares numbers.
- The document is restated once. The literal `paras` holds the tokenised paragraphs and `doc_is` proves it once. Without it every theorem would tokenise the text again.
- Rules compute only what they need. The kernel caches nothing between uses, so a rule that reads the answers to one kind of obligation computes only that kind.

One known slow spot remains: rules that read a syntax row compare forms and lemmas as strings, so a version with every paragraph annotated takes longer than the figures above.

Registered source texts are not part of a certificate: they can be far longer than the document. `style_idle` lists `STY-Q02` as not run.
