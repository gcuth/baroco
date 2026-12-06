# baroco

A logical checker for argumentative, philosophical, and scholarly prose (with a Lean 4 core and an MCP surface).

`docs/SPEC.md` is the specification. `TODO.md` is the build plan and shows what is complete.

## Status

Milestones M0 (skeleton), M1 (words and lexical style), M2 (syntax and structural style), M3 (uptake), M4 (coherence), M5 (validity) and M6 (certification) are complete. This build has six tiers of checks, T0 to T5. Tier T4 is the work of milestone M5: `check` gives a verdict to each step that the text presents as necessary, from the forms of its propositions, and the worked example of the specification gives the findings of appendix C (see "Validity checks"). On the evaluation set E2, the tier gives a verdict to 61 of 62 arguments, and no verdict is wrong (see "Evaluation"). Tier T5, the certificate of a document, is the work of milestone M6: `certify` writes a Lean file that states the result of each check as a theorem, the server runs Lean on it as a job, replays it with the kernel checker of the toolchain, and `job` gives the state of the job and the certificate (see "Certificate"). The certificate of the worked example of the specification builds with permitted axioms only, and the certificate of a text of 2,000 words builds in about 3 minutes. Milestone M7 is a set of extensions, and each one is separate. This build has these parts of it: `report` gives the argument maps of a version in Argdown syntax, the obligations have the kinds `DEF`, `CMP`, `EX`, `QUOTE` and `CITE`, the rule `STY-Q01` reads the answers to the kind `QUOTE`, the rule `STY-Q02` compares quoted words with the registered text of their source, the tool `source_put` registers such a text, the check `DIFF-ATTACH` finds a word to which two syntax annotations give two heads, the tool `syntax_parse` makes a parser of Universal Dependencies a reader of the syntax layer, `eval/` has the evaluation set E4 with its measures of agreement, and tier T4 gives a verdict to a modal step with letters only, for the frame conditions of its modalities (see "Validity checks"). Two conditions are open, and only the owner can meet them: the measures of the evaluation set E3 with model readers, for the threshold of M3 and for the threshold of M4 (see "Evaluation"). Milestone M4 gave these parts to the build: the obligations have the kinds `SCOPE`, `MODAL`, `QUANT`, `NEGC`, `TERM` and `RANGE`, a bare plural subject raises a `QUANT` in a paragraph with a syntax annotation, a reading has an argument map, the style rules that need a reading run, `reader_state` gives the state of a reader after a unit of a reading, and `check` runs the checks of tier T3 (the coherence of a text) on the reading of a reader: the checks of the technical terms, of the references, of the promises, of the back references, of the questions, of the claims, of the inferences, of the suppositions and of the dialectic, and the background probe. These are the checks of the specification, section 10.2. The tier has the checks of the argument map too (section 11.2): those of the schemes of the steps, of their support and of the thesis. `check` gives the labels of the steps under the attacks of the map. `report` and `doc_status` give the findings of the tier for a profile. The checks of the logic (tier T4) and the certificates (tier T5) are the work of milestones M5 and M6.

Tier T0 needs no annotation by a model. `doc_open` cuts a draft into blocks, tokens and words and stores them in the workspace; `style_check` reports the findings of the style rules that need only the words and the Markdown structure; `finding_set` records a decision about a finding; `report` gives every finding with its decision; `doc_revise` makes the next version of a document from a revised text; `doc_status` says where the work is; and `lexicon` shows the word classes, lists the words that nobody classified, and records decisions about them.

Tier T1 needs a syntax annotation: a reader gives each word of a paragraph its lemma, its part of speech, its head and its relation, as a treebank of Universal Dependencies does. `syntax_put` validates the annotation of a paragraph, and the workspace stores an accepted annotation. The style rules then read the sentences and the tree of the annotation in force for a paragraph: the rules of the pack `clarity` and some rules of the pack `tropes` need the annotation, and other rules give a narrower or a more complete result with it. A finding that a live alternative of the annotation removes has the flag `analysis-dependent`. The lexicon audit reads lemmas and lists the verbs and the nouns that need a decision on a class, and the report says whether the pack `clarity` is certified for the document.

Tier T2 shows what the text says to a reader who does not know what the author wants to say. `obligations` gives the questions that a reader of a text answers. `blind_packet` gives a blind reader what it may see of a document and nothing else, and `reading_put` takes the reading of a reader, validates it and stores it. `intent_put` takes the intent sheet of the author. `diff` compares the readings of two readers, or the intent sheet and a reading. `report` and `doc_status` give the findings of each reading and of each comparison, and the style rules `STY-S01`, `STY-S03`, `STY-S08`, `STY-T05` and `STY-Q01` read the answers of each reader. The rules `STY-P04`, `STY-P05` and `STY-P06` read what joins the sentences of a paragraph for each reader, and the rules `STY-C03` to `STY-C06` read what the units of each reader do. A finding names the readers on whose layers it rests, and it has a flag for their independence. The agent kit has the protocol text of each role, the subagent files and the skill.

`kit/usage.md` describes the tools, the section "Style rules" lists the rules, the section "Syntax annotations" describes the layer, the section "Obligations" describes the questions, the section "Readings" describes the answers, the section "Blind packet" describes what a blind reader gets, the section "Intent sheet" describes the statement of the author, the section "Comparison" describes `diff`, the section "Profiles" describes the readers that a check assumes, the section "Reader state" describes `reader_state`, and the section "Coherence checks" describes `check`. `TODO.md` has the list of tasks, the decisions that the specification leaves to the builder, and the actions that only the owner can do.

`doc_open` reads a draft of 5,000 words, runs each rule and stores the version in about 0.3 seconds; `mcp/tests/test_acceptance.py` holds this condition and the other conditions of milestone M1. With a syntax annotation of each paragraph of such a draft, `style_check` takes about 0.6 seconds; `mcp/tests/test_acceptance_syntax.py` holds this condition and the other conditions of milestone M2. A subcommand runs the style rules one time for its response.

For such a draft with the complete readings of two readers, `obligations` and `reading_put` take less than 0.1 seconds each, `diff` takes about 0.3 seconds, and `doc_status` and `report` take about 1.4 seconds each. The style rules read the document as each of the two readers reads it. A view of the document holds its obligations, so the rules that read the answers of a reading do not compute the obligations again (decision D162 in `TODO.md`). `mcp/tests/test_acceptance_uptake.py` holds this condition and the second condition of milestone M3: a blind reader with the handle of a document of 1,000 words and the five tools of its protocol reads the document to its end. The reader of the test is a program that reads the text of each result only. It shows that the tools and their texts are enough to complete a reading, and not that a reading is correct: the evaluation set E3 is for that.

With an argument map in each of the two readings (a proposition for each unit and a step for each paragraph), `check` at tier T3 takes about 0.4 seconds for such a draft, `reader_state` takes about 0.2 seconds, and `doc_status` and `report` take about 1 second and 1.2 seconds. The specification asks for less than 3 seconds for `check`. `mcp/tests/test_acceptance_coherence.py` holds this condition and the second condition of milestone M4: the background probe lists the technical terms of a fixture exactly.

A propositional step has its verdict fast: `check` at tier T4 takes about 0.02 seconds for a step with a few letters, and the specification asks for less than 0.2 seconds. The largest truth table that the tier reads has 16 letters and 65,536 rows: a valid step with 16 premises over 16 letters takes about 0.19 seconds, because the tier reads the table one more time for each premise, to see if the conclusion needs it. A step that needs a proof takes the time of Lean: about 1 second for the second step of the worked example.

`mcp/tests/test_acceptance_validity.py` holds this condition for the propositional arguments of the evaluation set E2 and for a chain of conditionals over 8 letters. It holds a second condition of milestone M5 too: the worked example of the specification, appendix C, gives the findings that the appendix states. The test goes from the text to the report with the tools of the server: `doc_open`, `reading_put` with the reading of the appendix, `check` with the tiers T3 and T4, which runs Lean on the proof of the second step, and `report` for the profile `sceptic`. The report has the five findings of the appendix, each with its check, its severity and its words: `LOG-GAP` at the word `So`, `LOG-ALT` at the first sentence, `LOG-CIRCULAR` at the second sentence, `ARG-THESIS-OUT` at the last sentence, and `READ-CLAIM-BARE` at the two premises (a finding for each place). It has one finding more, of tier T2: `DIFF-SCOPE` for the live alternative that the reader gave for the scope of the first sentence. The countermodel of the first step has two events, as in the appendix; each event caused itself, where the appendix has two events that caused each other.

## Layout

| Path | Content |
|---|---|
| `Baroco/` | the Lean library: every check |
| `Baroco/Doc.lean` | the view of a document that the checks share: paragraphs, sentences, and the syntax annotation in force for a paragraph |
| `Baroco/Command/` | one module for each subcommand |
| `Baroco/Source/` | layers L0 and L1: characters, lines, blocks, tokens, words; the alignment of two versions |
| `Baroco/Lexicon/` | word classes and triggers as data, and the audit of the words of a document |
| `Baroco/Validity/` | the checks of the validity of the steps (tier T4): the forms and the verdict of each step that the text presents as necessary, with the liberties of its forms, the premises that its conclusion repeats and those that it does not need, the verdict with each live alternative of its forms, the words of the lexical map with their lemmas, the verdict with one symbol for two symbols of one word, the consistency of the commitments of the author, the units that are held to say one thing, and the findings `LOG-INCONSISTENT`, `LOG-IDLE`, `LOG-CIRCULAR`, `LOG-GAP`, `LOG-ALT`, `LOG-EQUIVOC`, `LOG-DRIFT`, `LOG-ROUNDTRIP` and `LOG-UNKNOWN`; the forms of a reading in words, and their reviews |
| `Baroco/Cert/` | the certificate file of a document (tier T5): the subject of a certificate, the literals of the file, the tests that tie each literal to its file of the workspace, the theorems, and what a run of Lean on the file says of each theorem. `Baroco/Style/Pack.lean` has the rules of a pack that fail and the rules that do not run, and `Baroco/Style/Audit.lean` has the audit of the pack `clarity` |
| `Baroco/Circle.lean` | the circles of a relation: the sets of names that lead to each other. The definitions of terms and the steps of a map can form circles |
| `Baroco/Logic/` | the logic of the forms (layer L6): terms, forms and signatures, the parser of the text of a form, the meaning of a form (its truth in a model, and entailment), the test of validity by propositional reasoning, with the proof that a step with this test is valid, the finite models, with the proofs that such a model refutes a step or shows that premises are consistent, the search for such a model, the tactic set `baroco_fo` for a proof that Lean checks (`Logic/Tactic.lean`, which no module of the executable imports), the text of the proof file of a step, the texts of a form and of a finite model in controlled English, and the verdict procedure for the premises and the conclusion of a step (`Logic/Verdict.lean`): the consistency of the premises, the verdict valid, invalid or unknown, and the need for each premise of a valid step, from the truth table, from the search and from the record of a run of Lean on the proof file. `Logic/Modal.lean` has modal logic for propositional letters: Kripke models, the truth of a form at a world, the frame conditions `K`, `T`, `S4`, `S5` and `KD45`, and the standard translation of a modal step into a first-order step, with the proofs that a proof of the first-order step is a proof of the modal step and that a finite countermodel of it refutes the modal step. `Signature.pose` gives a step as the verdict procedure reads it: the first-order step of a modal step, and each other step as it is |
| `Baroco/Oblig/` | obligations: the questions that the server puts to the reader of a text |
| `Baroco/Read/` | the reading of a text by a reader: the record of the reader, chains, units, answers and a gist; the checks of its form; the blind packet; the intent sheet of the author; the comparison of two readings, and of the intent sheet with a reading |
| `Baroco/Arg/` | the argument map of a reading (layer L5): propositions, steps, attacks and a thesis; the schemes of argument, with their slots and their critical questions; the attacks that have an effect, the labels of the steps, and the status of the propositions |
| `Baroco/State/` | the profile of a reader that a check assumes, the state of a reader after each unit of a reading, and the checks of the coherence of a text (tier T3), which read these states |
| `Baroco/Report/` | findings, the report, the waivers in the source, and the argument maps in Argdown syntax |
| `Baroco/Style/` | style rules; `Pack/` holds the rules of each pack |
| `Baroco/Syntax/` | layer L2: the scheme of Universal Dependencies, the rows of an annotation, the validation of an annotation, and the views of an annotation (clauses, subjects, noun phrases) |
| `Baroco/Wire/` | the JSON and text formats, the command line, and the SHA-256 stamps |
| `Main.lean` | the executable `baroco` |
| `BarocoTest/` | the Lean tests, in the same layout as `Baroco/` |
| `mcp/baroco_mcp/` | the Python package `baroco-mcp`: `server.py` is the MCP server, `store.py` keeps the workspace, `procs.py` runs child processes, and `prover.py` runs Lean on a proof file |
| `mcp/tests/` | the Python tests |
| `kit/` | the texts that `guide` serves (the usage text, and in `protocols/` the protocol text of each role), the subagent files in `agents/` and the skill in `skill/` |
| `lexicon/` | the base lexicon, the starting triggers, the house lexicon and the list of common words |
| `profiles/` | the three profiles: `specialist`, `layperson` and `sceptic` |
| `schema/` | a JSON Schema file for each wire format |
| `fixtures/` | test data |
| `eval/` | the evaluation sets and their scripts: `corpora/e2/` has the arguments of set E2, and `e2.py` measures the set; `corpora/e3/` has the passages, the variants and the terms of set E3, and `e3.py` measures the set |
| `scripts/` | the check script and the version script |
| `LICENSES/` | the notices of third-party material: StoryLangLib (lexicon, schemes of argument, labels of the steps), SCOWL (list of common words), and the Unicode Character Database (tables of the check for NFC) |

## Build

The Lean part needs [elan](https://github.com/leanprover/elan). The file `lean-toolchain` pins the Lean version. The Python part, in `mcp/`, needs [uv](https://docs.astral.sh/uv/) and Python 3.11 or later.

```sh
lake build    # build the library and the executable
lake test     # run the Lean tests
lake lint     # run the Lean linters
.lake/build/bin/baroco --version
```

A build fails on each compiler warning and each linter warning.

```sh
cd mcp
uv sync            # create the Python environment from uv.lock
uv run pytest      # run the Python tests
```

The Python checks are `ruff` with every rule, `mypy --strict`, `pyright` in strict mode, and `pytest` with 100% branch coverage. `mcp/pyproject.toml` lists each exception with its reason.

## Proved properties

These theorems are in the library. `BarocoTest/Audit.lean` checks that each uses only the permitted axioms.

| Theorem | Statement |
|---|---|
| `Baroco.Source.pieces_flatten` | The tokenizer only groups characters: the pieces of a text (tokens and runs of whitespace), joined, are the text. |
| `Baroco.Source.tokenize_forms` | The tokens of a text are its pieces that are not whitespace. |
| `Baroco.Source.tokenize_slice` | Each token is the slice of the text at the byte offsets of the token. |
| `Baroco.sortBy_perm` | The sort that puts hits and findings in text order only moves items: it does not drop, add or change one. |
| `Baroco.Logic.propValid_sound` | A step that the truth table shows is valid: its premises entail its conclusion in each model. |
| `Baroco.Logic.evalFin_iff` | The computed truth value of a form in a finite model is its truth in this model. |
| `Baroco.Logic.countermodel_refutes` | A finite model in which each premise is true and the conclusion is false refutes a step: the premises do not entail the conclusion. |
| `Baroco.Logic.model_satisfies` | A finite model in which each premise is true shows that the premises are consistent. |
| `Baroco.Logic.Search.satisfy_sound`, `countermodel_sound` | The search gives models only: each form is true in a model that it gives, and a countermodel that it gives has true premises and a false conclusion. |
| `Baroco.Logic.resultOf_invalid` | A step with the verdict `invalid` is not valid. |
| `Baroco.Logic.resultOf_table` | A step with the verdict `valid` by the truth table is valid. |
| `Baroco.Logic.resultOf_consistent` | Premises that the verdict procedure finds consistent are consistent. |
| `Baroco.Logic.resultOf_inconsistent` | A step whose premises the truth table shows to be inconsistent is valid. |
| `Baroco.Logic.needOf_idle`, `needOf_needed` | A premise that the truth table shows to be idle is idle: the other premises entail the conclusion. The conclusion needs a premise that the procedure finds necessary. |

A verdict `valid` from a proof of the tactic set has no theorem in the library: Lean checks the proof file of the step in a run of its own, and the procedure reads the record of this run.

## Command line

```sh
baroco --version
baroco --help                      # lists the subcommands
baroco <subcommand> < request.json > response.json
```

A subcommand reads one JSON request from standard input and writes one JSON response, on one line, to standard output. It reads and writes no file. The request and the response each carry `"schema": "baroco/0.1"`.

| Exit code | Meaning | Standard output |
|---|---|---|
| 0 | a result | the result |
| 2 | a rejected request | `{"schema": ..., "error": {"code": ..., "message": ...}}`; the message says how to correct the request |
| 64 | a command line that `baroco` cannot use | nothing; the usage text is on standard error |

Each response has the field `text`: text for a reader. The other fields hold the same data in structured form.

An optional field of a request can have the value `null`: this is the same as no field. Each request schema permits it, and a test makes sure of this for each optional field of each subcommand.

A line of the text for a finding has the id of the finding, its check, its severity, its place with the quoted words, and its message. The line names the readers on whose layers the finding rests, and the flags of the finding. It ends with the status, if a decision was made:

```
F-0002 STY-W02 error p01 [1, 2) "delve": Stock vocabulary (class stock). [waived]
F-0003 STY-S03 error p02 [21, 25) "Is that so?": Question answered at once (a rhetorical question). Readers: b1. Flags: corroborated.
```

A subcommand that rejects the layer of a reader gives the errors of this one layer: such a line has no id, and it does not name the reader.

```sh
echo '{"schema": "baroco/0.1"}' | baroco guide                      # the topics and the first call
echo '{"schema": "baroco/0.1", "topic": "usage"}' | baroco guide    # the usage text
echo '{"schema": "baroco/0.1", "topic": "usage", "section": "Readings"}' | baroco guide  # one section

# open a draft with the base lexicon; `jq` builds the request
jq -n --rawfile text draft.md --slurpfile base lexicon/base.json \
  '{schema: "baroco/0.1", text: $text, lexicon: {base: $base[0]}}' | baroco doc_open
```

| Subcommand | Request | Response |
|---|---|---|
| `guide` | `topic` and `section` (optional) | the topics with their sections and the first call, the text of one topic, or the text of one section of a topic |
| `doc_open` | `text`, `lexicon`, `title`, `packs` and `sources` (optional) | the handle of the first version of a document, the kind and the word count of each block of text, the findings about the source, the findings of the style rules that need only the words and the Markdown structure, and in `records` the record of its blocks (layer L0) and the record of the words of each paragraph (layer L1) |
| `doc_revise` | `doc`, `source`, `blocks`, `text`, `lexicon`, `log`, `syntax`, `readings`, `intent`, `packs` and `sources` (optional) | the handle of the next version of a document, the status of each block of text (`unchanged`, `changed` or `new`), the ids of the removed blocks, the stale annotations, the stale paragraphs of the readings and of the intent sheet, the findings, and for the workspace the layer records (`records`), the syntax annotations (`annotations`), the readings (`readings`) and the intent sheet (`intent`) of the new version |
| `doc_status` | `doc`, `source`, `blocks`, `lexicon`, `log`, `records`, `syntax`, `readings`, `intent`, `profile`, `proofs` and `sources` (optional) | the state of the layers of each paragraph: the record of the words, the syntax annotation of each reader and the reading of each reader; the number of open obligations of each reading; the state of the intent sheet; the number of findings of each tier, T0 to T4, with the number of open findings, and the tool to call next |
| `words` | `source`, `blocks`, `paras` | the words of the paragraphs that the request names, as lists and as compact text |
| `style_check` | `source`, `blocks`, `lexicon`, `log`, `syntax`, `readings`, `sources`, `packs` and `paras` (optional) | the findings of the style rules, and the rules with the fact that each ran or did not run; with `paras`, the findings in these paragraphs only |
| `lexicon` | `op`, `lexicon`; for `get`: `cls` (optional); for `audit`: `doc`, `source`, `blocks`, `common` and `syntax` (optional); for `put`: `entries`, `reader` | `get`: the merged lexicon, which is the members of each class, the register of each word that has one, the senses of each term that has them, and the drops; with `cls`, one class. `audit`: the words of a version that nobody classified, and with syntax annotations the verbs and the nouns that need a decision on a class. `put`: the decisions of a reader, and in `local` the new local lexicon document |
| `finding_set` | `log`, `finding`, `status`, `reason` and `blame` (optional) | the record of the decision |
| `report` | `doc`, `source`, `blocks`, `lexicon`, `format`, `log`, `syntax`, `readings`, `intent`, `profile`, `proofs`, `sources` and `min_severity` (optional) | every current finding of the tiers T0 to T4 in text order, as Markdown or as JSON, or the argument maps of the readings as an Argdown document (the format `argdown`), with what tier T4 knows of each reading with forms, with the checks that ran and that did not run, the syntax annotations and their states, the number of obligations and of places where a narrow trigger raised none, the numbers of each reading, the record of each reader, the agreement of each comparison, the state of the intent sheet, the waivers, the lexicon overrides, the registers of the words of the document, the lists of the lexicon audit and the packs that are certified |
| `syntax_parse` | `source`, `blocks`, `para`, `reader`, `lexicon`, and `parsed`, `log` and `syntax` (optional) | without `parsed`: the words of one paragraph as CoNLL-U text for a parser of Universal Dependencies. With the output of the parser in `parsed`: the result of the validation of its rows, as `syntax_put` gives it |
| `syntax_put` | `source`, `blocks`, `para`, `reader`, `conllu`, `lexicon`, and `log` and `syntax` (optional) | the result of the validation of the syntax annotation of one paragraph by one reader: `accepted`, the number of sentences and of rows, the findings, and for an accepted annotation the text for the file of the workspace and the obligations that the annotation adds |
| `reading_put` | `source`, `blocks`, `lexicon`, `reader`, and `chains`, `units`, `answers`, `map`, `forms`, `gist`, `reviews`, `remove`, `reading`, `syntax` and `log` (optional) | the result of the merge of sections of a reading into the stored reading of the reader: `accepted`, the findings, and for an accepted reading its record for the workspace, the numbers of the obligations and the first open obligations |
| `blind_packet` | `source`, `blocks`, `lexicon`, `level`, and `syntax`, `readers`, `paras` and `reader` (optional) | what a blind reader may see of a version, as text: the record of the reader, the protocol text, the text of the paragraphs, and the word table and the obligations of each paragraph that the reader reads; at the level `syntax` also the rows of the annotations; for a new reader, the record of an empty reading for the workspace |
| `source_put` | `key` and `text` | for the text of a source that a document cites: the citation key, the number of the words of the text and its SHA-256. The server then keeps the text in the workspace, for the rule `STY-Q02` |
| `intent_put` | `source`, `blocks`, `lexicon`, and `thesis`, `claims`, `referents`, `opponents`, `terms`, `intent` and `syntax` (optional) | the result of the validation of the intent sheet of the author: `accepted`, the findings, and for an accepted sheet its record for the workspace and the numbers of its parts |
| `diff` | `source`, `blocks`, `lexicon`, `a`, `b`, and `readings`, `intent`, `syntax`, `log` and `kinds` (optional) | the comparison of two sides of a version: the agreement for each kind of item, and a finding of the check `DIFF-<KIND>` for each contested item |
| `check` | `source`, `blocks`, `lexicon`, `reader`, `tiers`, `profile`, and `readings`, `syntax`, `log`, `proofs` and `steps` (optional) | the findings of the checks of the tiers `tiers` on the reading of the reader `reader`, for the profile in `profile`; the paragraphs that an open obligation blocks; the labels of the steps of the argument map; with tier T4, the verdict of each step that the text presents as necessary, and the proof files that the verdicts wait for |
| `reader_state` | `source`, `blocks`, `lexicon`, `reader`, `profile`, `at`, and `readings` and `syntax` (optional) | the state of a reader after the unit `at` of the reading of the reader `reader`, for the profile in `profile`: the state, what the unit added to it, and what the unit removed from it |
| `certify` | `doc`, `source`, `blocks`, `lexicon`, `reader`, and `readings`, `syntax`, `proofs` and `profiles` (optional) | the certificate file of the version for the reading of the reader `reader`: the text of a Lean file in `cert`, the names of its literals, each theorem of the file with its result, and the handle and the record of the job that runs Lean on the file |
| `job` | `job`, and `record`, `run` and `running` (optional) | the state of the job of a certificate: `running`, `lost`, `certified`, `failed` or `stopped`. When the run of Lean ended, the certificate of the document |
| `obligations` | `source`, `blocks`, `lexicon`, `syntax`, `paras` and `kinds` (optional) | the obligations of a version: each question that a reader answers, with its id, its words and the form of its answer; the number of places where each narrow trigger raised nothing; the annotation in force for each paragraph |

A subcommand that works on a version of a document reads the source text in the field `source` and the record of layer L0 in the field `blocks`. The MCP server reads both from the workspace; its tool takes a handle in the field `doc`. A record of layer L0 that has the right form and does not describe the source is rejected with the code `bad-blocks`. The record also holds `last_id`, the highest paragraph id that a version of the document used: a paragraph id does not change between versions, and no id is used for two paragraphs.

The field `records` of a response holds the layer records for the workspace. The name of a record is the name of its file without `.json`. The MCP server stores these records and does not return them to the client.

The findings log of a version is the file `findings.jsonl`. A line is the record of a finding, with its id, or the record of a decision about a finding. A request carries the lines in the field `log`. The checks compute the current findings again in each call; the log gives each finding its id and its last decision, by the key of the finding. The field `append` of a response holds the new records. The MCP server appends them to the file and does not return them to the client. A finding is the same finding when its check, its evidence, its paragraph, its span and its quoted words are the same: these make its key.

The texts that `guide` serves are in `kit/`. The topic `usage` is `kit/usage.md`. Each other topic is a protocol text in `kit/protocols/`: it says what one role does, with which tools, and by which rules.

| Topic | File | The role |
|---|---|---|
| `read-blind` | `read-blind.md` | a blind reader: a new agent that has the text and nothing else |
| `annotate-syntax` | `annotate-syntax.md` | a syntax reader: gives the annotation of each paragraph |
| `formalise` | `formalise.md` | the reader of an argument map: gives the forms of its propositions |
| `review-forms` | `review-forms.md` | a reviewer: a new agent that has the words of the text and the forms of another reader in words |
| `triage` | `triage.md` | the owner or the drafting session: decides what is at fault for each finding |
| `revise` | `revise.md` | the drafting session: makes the next version, and gets its layers |

The texts are compiled into the executable, so an edit of a text needs `lake build`. The specification names five protocol texts. The sixth one, `review-forms`, is for the fresh agent of the round-trip review (the specification, section 11.8): this agent gets the lines `Forms in words` of a response of `check` from the session that starts it, and it calls no tool that gives a finding or a verdict.

A text has sections: a section starts at a heading of the second level, and it ends before the next one. A line of a fenced block is no heading. `guide` with no topic lists the sections of each topic, and `guide` with a topic and the field `section` gives the text of one section, with its heading. So a reader gets the part of the usage text that its work needs: a blind reader calls `guide` for the section `Readings`, which is a small part of the text. The name of a section is the text of its heading, letter for letter. A section that the topic does not have is the rejection `unknown-section`, and its message names the sections. A section with no topic is the rejection `no-topic`.

## MCP server

`baroco-mcp` is an MCP server on standard input and standard output (protocol revision 2026-07-28). Each tool is one subcommand of `baroco` with the same name. The server starts the executable `.lake/build/bin/baroco` of this repository once for each call, so run `lake build` first.

To register the server with a client, give the client this command and, if necessary, the workspace directory:

```json
{
  "mcpServers": {
    "baroco": {
      "command": "uv",
      "args": ["run", "--project", "/path/to/baroco/mcp", "baroco-mcp"],
      "env": {"BAROCO_HOME": "/path/to/workspace"}
    }
  }
}
```

A tool result has a text for the reader, and the response of the subcommand without `records`, `append`, `local`, `annotation`, `annotations`, `reading`, `readings`, `intent`, `prove`, `cert`, `job_record` and `parse` as structured content: the first eight fields are for the workspace, `prove` is for the server, which runs Lean on the proof files of `check` (see "Validity checks"), `cert` and `job_record` are the certificate file and the record of its job, which the server writes to the workspace (see "Certificate"), and `parse` is the words of a paragraph for the parser of the server (see "The parser reader").

Lean runs as a child of the server, in its own process group and with a limit of time: 20 seconds for the proof file of a step, 10 minutes for a certificate file, and 10 minutes for the replay of a certificate file by the kernel checker. The server runs one Lean job at a time. The run of Lean on a certificate file is a job that outlives the call of the tool `certify`: the tool `job` gives its state. When the server stops, it stops each job. When the input of a tool is not valid, the result is an error, and its text says how to correct the input. The server writes its diagnostics to standard error.

## Agent kit

`kit/` has what a session needs to work with the server: the texts that `guide` serves, two subagent files for Claude Code, and a skill.

| File | It is | Copy it to |
|---|---|---|
| `kit/agents/blind-reader.md` | the subagent `baroco-blind-reader`: a new agent that reads a document with the handle and nothing else | `.claude/agents/` |
| `kit/agents/syntax-reader.md` | the subagent `baroco-syntax-reader`: gives the syntax annotation of each paragraph | `.claude/agents/` |
| `kit/skill/SKILL.md` | the skill `baroco`: when to use each tier, the order of the calls, the independence rule and the order of the decisions | `.claude/skills/baroco/SKILL.md` |

```sh
mkdir -p .claude/agents .claude/skills/baroco
cp /path/to/baroco/kit/agents/*.md .claude/agents/
cp /path/to/baroco/kit/skill/SKILL.md .claude/skills/baroco/SKILL.md
```

The directories are those of the project in which you write. The same directories in your home directory make the kit available in each project.

- The files name each tool as Claude Code names a tool of an MCP server with the name `baroco`, for example `mcp__baroco__blind_packet`. So register the server with this name, as the section "MCP server" shows.
- The field `tools` of a subagent file is the list of the tools that the subagent has. The blind reader has `guide`, `blind_packet`, `words`, `obligations` and `reading_put`, and the syntax reader has `guide`, `doc_status`, `words` and `syntax_put`. These are the tools that the protocol text of the role names. A subagent of the kit has no tool of Claude Code, so it can open no file.
- The field `omitClaudeMd: true` starts a subagent without the instruction files of the user and of the project. The instructions of an author are no part of what a blind reader gets.
- The field names are those of the documents of Claude Code on 2026-12-03 (`code.claude.com/docs/en/sub-agents` and `code.claude.com/docs/en/skills`). Claude Code ignores a field that it does not know, and it reports no error. So `mcp/tests/test_kit.py` has the list of the known fields, and a file of the kit has no other field.
- In a client with no subagent files, the drafting session starts a new agent and gives it the handle of the document and the name of its protocol topic, and nothing else.

The kit cannot make sure of the independence of a reader:

- The server does not see what a caller tells a subagent. The record of a reader says `fresh` because the caller of `blind_packet` got a packet and nothing else from the server. The subagent file tells a blind reader to stop if its caller says more than the handle and the paragraph ids.
- The documents of Claude Code say that a subagent gets some details of its environment, such as the working directory, and the git status of the project. They do not say that `omitClaudeMd` removes them, and they name the setting `includeGitInstructions` for the git status. If the name of a directory, the name of a branch or a commit message says what the text is to say, a blind reader can see it.
- Two readers that are one model have the same habits, so their agreement is no proof that the text is clear to a person.

Claude Code saves a text result of more than 50,000 characters to a file, and a subagent of the kit cannot open a file. So the packet of a blind reader has about 500 words of the text, and a subagent asks `guide` for one section of the usage text. A test keeps each of these texts below 40,000 characters.

## Markdown

A draft is a Markdown text. The segmenter in `Baroco/Source/Block.lean` cuts it into blocks, and it reads the part of Markdown that the specification names. Each line that is not blank is in one block.

| Block | Kind | Markdown | Words |
|---|---|---|---|
| paragraph | `para` | lines of text | yes |
| heading | `heading` | a line that starts with 1 to 6 characters `#` | yes |
| list item | `item` | a line that starts with `-`, `*`, `+`, or a number with `.` or `)` | yes |
| block quotation | `quote` | lines that start with `>` | yes |
| footnote definition | `footnote` | a line that starts with `[^label]:` | yes |
| code block | `code` | the lines between two fences of 3 or more backticks or tildes | no |
| HTML comment | `comment` | the lines from `<!--` to `-->`; a comment can waive a rule for the next block of text (section "Style rules") | no |
| another construct | `unsupported` | a table, an HTML block, a thematic break or a setext heading, display mathematics, an indented block, a link reference definition; a code block that no fence closes, an HTML comment that no `-->` closes, an HTML comment with text after its end | no |

A block with words is a paragraph in the sense of the specification: it has an id `p01`, `p02`, ... and a word table. The marker of such a block, for example `#`, `>` or `-`, is markup: it is no word. The rules follow CommonMark where the two overlap: a blank line ends a block, a line that starts no block continues the block of text before it, and a list item with a number other than 1 does not interrupt a paragraph.

A block of text has inline spans. `Baroco/Source/Inline.lean` finds them.

| Inline span | Type | Markdown | Words |
|---|---|---|---|
| emphasis | `emph` | `*text*` or `_text_` | the text between the delimiters |
| strong emphasis | `strong` | `**text**` or `__text__` | the text between the delimiters |
| link | `link` | `[text](destination)`; an autolink `<scheme:...>` has no text | the text of the link |
| code span | `code` | text between two runs of backticks of one length | no |
| citation | `cite` | `[@key, p. 12]`, or `@key` with no letter or digit before it | no |
| footnote reference | `note` | `[^label]` | no |
| mathematics | `math` | `$...$` with no space inside the two `$` and no digit after the second; `$$...$$` | no |
| HTML comment | `comment` | `<!-- ... -->` | no |

The rules of the scanner are simple to state. A backslash before a punctuation mark makes the mark plain text. No space follows the opening delimiter of emphasis, and no space is before the closing delimiter. A delimiter `_` inside a word is plain text, and so is a run of three delimiters or more. The text of a link is scanned by itself, so emphasis does not go across the end of a link. Markup that is not complete is plain text, and the tokenizer reads it.

The segmenter and the inline scanner can be wrong, so their result is not on trust. `Cover.check` in `Baroco/Source/Cover.lean` is a small function that reads the result as data and does not call them. It accepts a result only if the blocks are the slices of the source at their byte ranges and each byte outside them is whitespace; if each byte of a block of text is in one token, in one stretch of markup, or is whitespace; if the words of each token make up the token; if each typed span has the shape of its type; and if no two spans cross. Each fault gives the finding `SRC-COVER`, an error that blames the tool. The kernel evaluates the check.

The server does not change a character of a draft. A draft that is not in Unicode Normalization Form C can have one word in two forms, and such a word does not match its entry in the lexicon. `Baroco/Source/Nfc.lean` runs the quick check of Unicode Standard Annex #15, which has three results. A draft that is not in NFC, or that is possibly not in it, gives the finding `SRC-NFC`, a note about the document as a whole that names the first character with the fault. The result "possibly" is for a character that can combine with the character before it, such as a combining accent: only the normalization itself decides such a text, and the library does not have its tables. The two tables of the quick check are in `Baroco/Source/NfcData.lean`. This module is generated: `uv run python -m tests.unicode_tables` in the directory `mcp` writes it from the Unicode data of Python, and a test compares the two. The tables are of Unicode 14.0, so a character of a later version is read as a character with no fault.

Each construct that the segmenter does not read gives the finding `SRC-UNSUPPORTED`, a warning about the document as a whole, so nothing is left out with no report. In CommonMark, a code block or a comment with no end goes on to the end of the source, and text after the end of a comment on its line is in the block of the comment. The checks do not read these lines, so each of these blocks gives the finding too. The checks do not read the construct. `doc_open` gives the kind of each block of text, and the numbers of the other blocks in `other_blocks`.

Some rules are about paragraphs only: the second kind of `STY-P01`, the paragraph part of `STY-P03`, and `STY-F04` do not read a heading, a list item, a block quotation or a footnote definition.

The Markdown structure is a layer of each document, with the name `markdown`. `STY-F02` and `STY-F04` read it: a block starts with emphasis when a mark of emphasis or of strong emphasis starts at the first byte of its content, after its marker. The rule reads this first mark only. Emphasis with no word, for example strong emphasis around a code span, gives no hit, because a hit points at words.

## Versions

An author revises a draft, and `doc_revise` makes the next version of the document from the new text. A handle names one version: `essay-3f9a@v002` is the second version of the document `essay-3f9a`.

A paragraph id does not change between versions. `Baroco/Source/Align.lean` aligns the blocks of text of the new text with the blocks of the version before it, and each block of the new text has one of three statuses:

| Status | Meaning | Id |
|---|---|---|
| `unchanged` | a block of the version before, with the same kind, text and markup | the id of that block, also when the block moves |
| `changed` | a block of the version before, with another text | the id of that block |
| `new` | no block of the version before | the next id that no version used |

A block of the version before with no partner in the new text is removed. The record of layer L0 holds the last id that a version used, so no later version uses the id of a removed block again.

The alignment does not read the order of the blocks. First, each new block takes the first free old block with the same text. Then each other new block, in text order, takes the free old block that is most like it. Two blocks are alike when they share half or more of their distinct runs of two words, counted against the block with more runs. A run is of the keys of the words with a letter or a digit, so punctuation marks, capital letters and markup do not count. A block with one word is compared by its words, and a block with no word has no partner with another text.

A layer record has a stamp: the SHA-256 of the text that it depends on. The record of the words of a paragraph has the stamp of the text of the paragraph. `doc_status` compares each stamp with the text of the version. A record with another stamp is stale: it is the record of another text. The MCP server gives the subcommand the records of the workspace in the field `records`. `doc_revise` writes each record of a new version again, so a record of this build is stale only after a change of the workspace by hand. `doc_status` also counts the findings of each tier and names the tool to call next. This build has the checks of tier T0.

`doc_status` gives the state of the layer of syntax too. The MCP server gives the subcommand the annotations of the workspace in the field `syntax`. Each paragraph has a state for each reader who gave an annotation of a paragraph of the version: `current`, `stale`, or `absent` if the reader gave no annotation of this paragraph. A paragraph with no word has no annotation. A gap in a layer comes before the findings in the choice of the next call: `doc_revise` for a record of the words that is not current, then `syntax_put` for the first annotation of a reader that is not current, then `report` for an open finding.

The new version also takes the syntax annotations of the version before it. The MCP server gives `doc_revise` the annotations of the workspace in the field `syntax`: for each reader, the CoNLL-U text for each paragraph. The field `annotations` of the response holds each annotation of a paragraph that the new version keeps, and the server writes these files with the other files of the new version. The annotation of a removed paragraph stays in the version before. A file has no stamp: an annotation is `current` if it is a correct annotation of the words that its paragraph has now, and `stale` if it is not. So a change of the markup of a paragraph keeps its annotation, and a change of its words does not. The field `stale` of the response names the stale annotations. A stale annotation takes no part in a check, and a reader must send a new annotation with `syntax_put`.

The new version takes the findings log of the version before it. The quoted words of a finding are in its key, so a finding is the same finding in the two versions when its check, its evidence, its paragraph, its span and its quoted words are the same. Such a finding keeps its id and its decision: a waiver stays. The decision `fixed` does not stay. If a finding with this decision is still in the new text, the fault was not corrected, so `doc_revise` opens the finding again and puts the record of this in the log.

## Lexicon

A word class is data. `lexicon/base.json` holds the closed classes for every text; `lexicon/NOTICE.md` names its sources. `lexicon/house.json` holds the additions of the owner. The local lexicon of a workspace holds the decisions for that workspace. `lexicon/triggers.json` holds the starting triggers. The four documents merge in the order base, triggers, house, local, and a later document only adds. A member of a class is one of three kinds:

| Kind | Example | Use |
|---|---|---|
| a form in lower case | `"delve"` | matches a word with this form; in a paragraph with a syntax annotation in force, it also matches a word with this lemma. The forms of a verb are listed one by one, because the lexical checks run before a syntax annotation gives lemmas |
| a multiword member | `["it", "is", "worth", "noting"]` | matches words with these forms that follow each other in one paragraph |
| a lemma and a part of speech | `"leverage/VERB"` | matches a word with this lemma and this part of speech, in a paragraph with a syntax annotation in force; a response counts these members in `inactive_entries` if a paragraph with a word has no such annotation |

A rule that reads the tree of an annotation finds the members of a class in the same ways: by the form of a word, by its lemma, and by its lemma and its part of speech.

A lexicon document writes a form as its key: ASCII letters in lower case, the apostrophe `'` and the hyphen `-`. A word of a text is compared by the key of its form. Thus `Here’s`, with the right single quotation mark, matches `here` and `'s`, and a compound with a non-breaking hyphen matches the member with `-`. A letter outside ASCII keeps its case, so `École` does not match `école`. A mark of one character is its own key: the member `’` of the class `decor` matches only that mark.

A later document removes a member from a class only with `drop`: `{"drop": {"stock": ["robust"]}}`. Each report lists the drops under "Lexicon overrides", so an override cannot be silent.

`register` gives a register to a word: `technical` (a term of a field), `proper` (a proper name), `rare` (an uncommon word that is not a term) or `plain`. A later document replaces the register that an earlier document gives. The field `decided` names the reader who decided a register of the document, and the field `added` names the reader who added a member to a class of the document.

`sense` gives senses to a word that the text uses in more than one sense: `{"sense": {"cause": ["efficient", "final"]}}`. A word has two senses or more, and the id of a sense has lower-case letters, digits and hyphens, with a letter first. Only a word with the register `technical` raises a question for its senses (see "Obligations"). A later document replaces the senses that an earlier document gives to a word.

A request carries the four documents in the field `lexicon`, with the names `base`, `triggers`, `house` and `local`. Only the base document is necessary.

A trigger is a form, or forms that follow each other, that raise an obligation: a question that the server puts to the reader of a text, such as "what does `it` refer to?". A lexicon document holds triggers in the field `trigger`, by the kind of obligation:

```json
{"schema": "baroco/0.1", "cls": {},
 "trigger": {"CONN": {"therefore": {"types": ["inference"]},
                      "since": {"types": ["inference", "explanation", "temporal"]},
                      "for": {"types": ["inference", "explanation"], "narrow": ["SCONJ", "CCONJ"]}},
             "REF": {"it": {}, "the former": {}, "that": {"narrow": ["PRON", "DET"]}},
             "ATTR": {"on * 's account": {}}}}
```

- The kinds with triggers in this build are `REF`, `CONN`, `ATTR`, `STANCE`, `PROM`, `BACK`, `SCOPE`, `MODAL`, `QUANT`, `NEGC`, `CMP`, `EX` and `RANGE`. `lexicon/triggers.json` has the starting triggers of the specification, appendix B, for these kinds. The appendix has no forms for the last four kinds. The forms of the kinds `NEGC` and `RANGE` are the words of the patterns of the rules `STY-S01` and `STY-S08` of appendix A. The forms of the kind `EX` are those of the specification, section 8.2: `for example`, `such as` and `consider`. The forms of the kind `CMP` are 15 frequent comparatives, such as `more`, `less` and `better`, and the word `than`.
- The forms of the kind `SCOPE` are scope-bearing forms, as the forms of the kinds `MODAL` and `QUANT` are too. A form of the kind `SCOPE` raises no obligation of its own: a sentence with two scope-bearing items or more raises one (see "Obligations"). A weak form has `"weak": true`: `a`, `an` and `some` in the starting triggers. The kind has the form `n't` too: the tokenizer makes this word of the negation in `doesn't`. The specification names attitude verbs as scope-bearing, and appendix B gives no forms for them: a house lexicon can add such forms to the kind.
- The forms of the kind `NEGC` are negations and correction forms. A correction form has `"correction": true`: `but`, `rather`, `instead`, the dashes `—`, `–`, `---` and `--`, and the semicolon. Each other form of the kind is a negation: `not`, `n't`, `never` and `no`. A form of the kind raises no obligation of its own: a negation with a correction form after it raises one (see "Obligations").
- The forms of the kind `CMP` are comparatives and end forms. An end form has `"end": true`: `than` in the starting triggers. Each other form of the kind is a comparative. A comparative with no end form after it raises one obligation (see "Obligations").
- The forms of the kind `RANGE` are start forms and end forms. An end form has `"end": true`: `to` in the starting triggers. Each other form of the kind is a start form: `from`. A start form with an end form after it in its sentence raises one obligation.
- A trigger is forms in lower case with one space between each two of them, as the tokenizer gives them: `kant's` is the two words `kant` and `'s`. The form `*` is any one word with a letter or a digit, and it is not the first form.
- A trigger of the kind `CONN` names the relations that the connective can signal, in the field `types`. The relations are `inference`, `explanation`, `condition`, `concession`, `contrast`, `temporal`, `purpose`, `elaboration`, `instance`, `restatement`, `alternative`, `addition` and `none`.
- A narrow trigger names parts of speech in the field `narrow`. Most uses of such a form raise no question: `that` is mostly no pronoun, and `for` is mostly a preposition. A narrow trigger raises an obligation only in a paragraph with a syntax annotation in force, where the row of its first word has one of these parts of speech.
- A later document replaces a trigger of the same kind with the same forms.

`lexicon` with the operation `get` gives the triggers of the merged lexicon in the field `triggers`. The section "Obligations" says what the triggers raise.

`lexicon/common-words.txt` holds the forms that each reader knows: about 69,000 keys, one on each line. It comes from the word lists of SCOWL up to the size 50, the size of a medium dictionary, with the spellings of each region; `lexicon/NOTICE.md` names the version and the changes. A word of a draft that is not in the list needs a register in the local lexicon. The list is the same for each text, and no tool changes it.

`lexicon` with the operation `audit` lists the words of a version that nobody classified, because a rule cannot flag such a word. The audit has three lists. Each list gives a word once, with the number of its places and its first place. `Baroco/Lexicon/Audit.lean` has the rules.

The list `undecided` has the words that need a register: a word that is not in the list of common words, has no register, and is no member of a class of the lexicon.

- A word is compared by the key of its form. With no syntax annotation, the audit reads forms, and the list of common words has the forms of each word.
- In a paragraph with a syntax annotation in force, the audit also reads the lemma of a word. A decision about the lemma is a decision about each of its forms, and a word with no decision is in the list under its lemma. A lemma `_` is no lemma.
- A word with a digit and a word of one character are no words of the vocabulary. The second word of a token, such as `n't`, is a part of a contraction. None of them needs a decision.
- The list of common words has no compound with a hyphen. A compound needs no decision if each of its parts needs none: `well-known` is known.

The lists `verbs` and `nouns` need the syntax layer, because they ask for the part of speech of a word. They read the paragraphs with an annotation in force, and the response names these paragraphs in the field `in_force`.

- `verbs` has the verbs with no decision on the class `animate`, which holds the verbs that only a person does: each word with the part of speech `VERB` (an auxiliary is no verb here).
- `nouns` has the nouns that look like nominalisations, with no decision on the class `nominal`, which holds the nouns that name an action. A word with the part of speech `NOUN` looks like a nominalisation if its lemma has one of these endings after three characters or more: `tion`, `sion`, `ment`, `ance`, `ence`, `ancy`, `ency`, `ity`, `ure`, `al`, `ing`, `sis`, `age`. A final `s` is not read. So `payment` and `removal` look like one, and `thing`, `page` and `city` do not.
- A word has a decision if its form or its lemma has an entry in the lexicon: it is a member of a class, or it has a register. A member with a part of speech, such as `leverage/VERB`, is an entry for a word with this lemma and this part of speech. A member of the class is a decision for the class, and each other entry is a decision against it: give the register `plain` to a verb that is not only for persons. The list of common words is no decision here.

The MCP server reads the list from `lexicon/common-words.txt` and gives it to the subcommand in the field `common`, and it gives the annotations of the workspace in the field `syntax`.

`lexicon` with the operation `put` records the decisions of a reader: `{"op": "put", "entries": {"register": {"supervenience": "technical"}, "cls": {"animate": ["argue"]}}, "reader": "b1"}`. A decision is the register of a word, in the field `register`, a member of a class, in the field `cls`, or the senses of a technical term, in the field `sense`. The response has the new local document in the field `local`. The MCP server stores it as the local lexicon of the workspace, the file `lexicon/local.json`. The other fields of the local document stay.

- A register goes into the field `register` of the local document, with the name of the reader in the field `decided`. A register that the owner wrote in a file has no name in `decided`. A later decision about a word replaces the register and the reader.
- A member goes into its class in the field `cls`, with the name of the reader in the field `added`: `{"added": {"animate": {"argue": "b1"}}}`. A member of a request is a form, or a lemma and a part of speech such as `lead/VERB`; the owner writes a member of more than one word in a lexicon file. A member that the class has in the lexicon is no new member: the local document does not change for it, and the decision has the field `before`. A member that a lexicon document drops from the class stays out of it: such a request is rejected with the code `dropped-member`.
- The senses of a term go into the field `sense` of the local document, in place of the senses that the document had for the word: `{"sense": {"cause": ["efficient", "final"]}}`. Only a technical term has senses. The word has the register `technical` in the lexicon or in the same request; if not, the request is rejected with the code `not-a-term`.

Each report has the section "Lexicon overrides": the members that a lexicon document drops from a class, and the members that readers added to classes, each with the name of its reader.

Each report has the section "Lexicon audit": the verbs with no decision on the class `animate` and the nouns that look like nominalisations with no decision on the class `nominal`, for the paragraphs with a syntax annotation in force. The section says whether the pack `clarity` is certified for the document. A pack is certified if its rules could flag each word that they ask about: for the pack `clarity`, each paragraph with a word has a syntax annotation in force, and the two lists are empty. The other packs read closed classes, so they need no list of the audit. The JSON form has the fields `audit` and `certified`.

Each report has the section "Registers": the words of the document that have a register, in the order of their first places, each with its register and with the reader who decided it. A register with no name of a reader is "in a lexicon file". So a reader of the report sees which words were classified, and by whom.

## Style rules

A style rule is a function from a document to hits, with an id, a severity and, for some rules, a budget. A rule with a budget gives a finding only for each hit over the budget: the budget permits the first hits of the text. The budget `{"limit": 2}` permits 2 hits in a document. The budget `{"limit": 1, "per": 200}` permits 1 hit for each 200 words, rounded up. The budget `{"limit": 1, "per": 10, "unit": "clauses"}` permits 1 hit for each 10 clauses, rounded up: it counts the clauses of the paragraphs with a syntax annotation in force. The unit `words` is the unit of a budget with no field `unit`, and a response does not name it.

The rules are in the five packs of the specification: `tropes`, `clarity`, `format`, `estimative` and `scholarly`. A request to `doc_open` or to `style_check` can name the packs that run, in the field `packs`. With no field `packs`, each pack runs. The report always runs each pack. A response names the packs that ran, and each rule in its list names its pack. The pack `tropes` holds the rules `STY-W`, `STY-T` and `STY-C`, the rules `STY-S01` to `STY-S09` and the rules `STY-P01` to `STY-P03`. The pack `clarity` holds the rules from `STY-S10` and from `STY-P04`; each of its rules in this build needs a syntax annotation, and `STY-S12` needs a reading too. The other rules of the pack `scholarly` need a reading or the text of the source.

| Rule | Title | Pack | Needs | Refined by | Severity | Budget | Detection |
|---|---|---|---|---|---|---|---|
| `STY-W01` | Emphasis adverb | `tropes` | words | none | ban | none | class `emphasis-adverb` |
| `STY-W02` | Stock vocabulary | `tropes` | words | none | ban | none | class `stock` |
| `STY-W03` | Grand noun | `tropes` | words | none | ban | none | class `grand-noun`, without the words with the register `technical` |
| `STY-W04` | Doing work | `tropes` | words | syntax | ban | none | a form of `do` (class `do`), then at most three words, then `work`; a word between is not a punctuation mark, not a form of `not` (class `not`) and not a form of `do`. In a paragraph with a syntax annotation: only if `work` is below the form of `do` in the tree, and the clause has a subject that is no person |
| `STY-W05` | Force word | `tropes` | words | none | ban | none | class `force-word`, without the words with the register `technical` |
| `STY-W06` | Copula substitute | `tropes` | words | syntax | ban | none | class `copula-substitute`. In a paragraph with a syntax annotation, also a verb whose lemma is in the class `copula-verb` (`mark`, `represent`), with a noun as its object and a subject that is no person: the hit is the verb and the noun phrase of the object |
| `STY-W07` | Sincerity marker | `tropes` | words | none | ban | none | class `sincerity` |
| `STY-W08` | Intensifiers | `tropes` | words | none | warn | 1 for each 200 words | class `intensifier` |
| `STY-W09` | Adverb load | `tropes` | words, syntax | none | warn | 2 for each 100 words | a word with the part of speech `ADV` whose form ends in `-ly`, if the form is not in the class `plain-ly` (`only`, `early`); the budget counts the words of the paragraphs with a syntax annotation |
| `STY-S01` | Denial then correction | `tropes` | words, reading | none | warn; ban for a reader who finds nobody that put the denied claim forward | none | for a reader: each obligation of the kind `NEGC` that the reader answers, at the words from the negation to the correction form (`but`, `rather`, `instead`, a dash or a semicolon). The hit is a ban if the answer names no unit that puts the denied claim forward (`{"claim": null}`), and a warning if it names one. A place with no answer, or with a reason for no answer, is no hit |
| `STY-S02` | Countdown of denials | `tropes` | words | syntax | ban | none | two sentences or more in a row that open with a word of the class `denial`, then a sentence of at most 8 words that does not |
| `STY-S03` | Question answered at once | `tropes` | words | syntax, reading | ban | none | a sentence that ends in `?`, then a sentence of at most 8 words that is not a question. For a reader, also each other question that the reader takes as rhetorical (the `QUEST` answer `rhetorical`); the hit is the question |
| `STY-S04` | Repeated openings | `tropes` | words | syntax | ban | none | three sentences or more in a row with the same first two words |
| `STY-S05` | Triad or semicolon chain | `tropes` | words | syntax | warn | 1 for each 300 words, for the triads | a sentence with two semicolons or more: each is a finding. In a paragraph with a syntax annotation, also a triad: a word with two conjuncts (`conj`), where the three words have one part of speech; the hit is the words from the first conjunct to the end of the last one |
| `STY-S06` | Filler transition | `tropes` | words | none | ban | none | class `throat` |
| `STY-S07` | Trailing participle | `tropes` | words, syntax | none | ban | none | an adverbial clause (`advcl`) whose head is a verb in `-ing`, after a comma, at the end of its sentence, where the verb is in the class `significance-verb`, or the noun phrase of its object has a word of the class `vague` or `significance`; the hit is the clause |
| `STY-S08` | Range without a scale | `tropes` | words, reading | none | warn | none | for a reader: each obligation of the kind `RANGE` whose answer names no scale (`{"scale": null}`), at the words from `from` to `to`. The two things are then no ends of a range, as in `from startups to banks`. A place with a scale, with no answer, or with a reason for no answer, is no hit |
| `STY-S09` | Gerund fragment | `tropes` | words, syntax | none | ban | none | a sentence whose root is a verb in `-ing`, with no finite verb (`VerbForm=Fin`), after a sentence of its paragraph with a finite verb; a sentence with a verb or an auxiliary that has no feature `VerbForm` is no hit |
| `STY-P01` | Short sentence for effect | `tropes` | words | syntax | warn; ban for a paragraph of one short sentence | 1 for each 300 words | a sentence of at most 4 words in a paragraph of more than one sentence; a paragraph of one sentence with at most 8 words |
| `STY-P02` | Short abstract claim | `tropes` | words, syntax | reading | ban | none | a sentence of an annotation with at most 6 words and an end mark that has a word of the class `significance`; the hit is the sentence. For a reader, also such a sentence with no word of the class whose subject is abstract: the subject of the root of the sentence is of a chain of the kind `abstract` |
| `STY-P03` | List written as prose | `tropes` | words | syntax | warn | none | three sentences of one paragraph, or three paragraphs, in a row that open with a word of the class `ordinal` |
| `STY-T01` | False suspense | `tropes` | words | none | ban | none | class `suspense` |
| `STY-T02` | Classroom frame | `tropes` | words | none | ban | none | class `classroom` |
| `STY-T03` | Analogy frame | `tropes` | words | none | warn | none | class `analogy` |
| `STY-T04` | Invitation to imagine | `tropes` | words | none | ban | none | class `imagine` |
| `STY-T05` | Asserted obviousness | `tropes` | words | reading | warn; ban for a reader who finds no support | none | class `obvious`. For a reader, the hit is a ban if nothing in the text supports the claim (the `STANCE` answer at the first word names no unit) |
| `STY-T06` | Inflated stakes | `tropes` | words | syntax | ban | none | a word of the class `significance` directly before a word of the class `vague`, or a word of the class `scope` directly before a word of the class `trend`. In a paragraph with a syntax annotation, the tree decides: a word of the second class with a dependent `amod` or `compound` whose subtree has a word of the first class; the hit is the words from the one to the other |
| `STY-T07` | Vague attribution | `tropes` | words, syntax, markdown | none | ban | none | in a sentence with no citation: a phrase of the class `weasel` (`experts say`), or a passive clause with no agent whose verb is in the class `attribution` (`is seen as`); the hit for the passive is the passive auxiliaries and the verb. A passive that shares a word with such a phrase gives no second hit |
| `STY-T08` | Coined label | `tropes` | words, syntax | reading | warn; ban for a reader who finds no unit that defines a label that recurs | none | a noun phrase whose head is a noun of the class `problem-noun` (`paradox`, `trap`, `divide`) with a dependent that says what the label is about: an adjective (`amod`), a part of a compound (`compound`) or a nominal modifier (`nmod`), as in `the complexity trap` and `the paradox of choice`. A noun of the class alone is no label, and a head with the register `technical` is a declared term. The hit is the noun phrase. The name of a label is the lemmas of its words with no determiner. For a reader, the hit is a ban if the label is two times or more in the paragraphs with an annotation and no unit of the reader with the force `define` or `stipulate` has the head of one of them |
| `STY-T09` | Hype or filler | `tropes` | words | none | ban | none | classes `hype` and `filler` |
| `STY-T10` | Staged candour | `tropes` | words | none | warn | none | class `candour` |
| `STY-C01` | Announced conclusion | `tropes` | words | none | ban | none | class `conclusion` |
| `STY-C02` | Duplicated text | `tropes` | words | none | ban | none | a paragraph that shares half or more of its runs of 5 words with an earlier paragraph, where the same is true for the earlier paragraph; a run of 12 words or more that is in the text for the second time |
| `STY-C03` | Point restated | `tropes` | words, reading | none | warn | none | for a reader: more than 3 units with the force `assert` express one proposition; the units of the first paragraph and of the last paragraph of the document do not count; the hits are the units after the third one |
| `STY-C04` | Signposting at every level | `tropes` | words, reading | none | warn | 1 for each 250 words | for a reader: each unit with the force `meta`. Also a paragraph with a unit of the force `promise` and a unit of the force `recall`, at the words from the first of these units to the last one: the budget does not count this hit |
| `STY-C05` | Concession dismissed | `tropes` | words, reading | none | warn | none | for a reader whose map has a step: a unit of the author with the force `concede`, where the next unit is an assertion of the author, each of the two expresses a proposition, and no step of the map replies; the hit is the unit that grants the point |
| `STY-C06` | Stacked analogies | `tropes` | words, reading | none | warn | none | for a reader: 3 units or more in a row of one paragraph, where each unit has the force `exemplify` and expresses a premise of a step with the scheme `analogy`; the hit has the words from the first of these units to the last one |
| `STY-C07` | Flat rhythm | `tropes` | words | syntax | note | none | the document has 12 sentences or more, and the coefficient of variation of their lengths is under 0.35 |
| `STY-S10` | Agentless passive | `clarity` | words, syntax | none | warn | 1 for each 10 clauses | a passive clause whose head has no dependent with the relation `obl:agent`; the hit is the passive auxiliaries and the verb |
| `STY-S11` | Action hidden in a noun | `clarity` | words, syntax | none | warn | none | a clause whose subject is a noun of the class `nominal` (`investigation`, `decision`), where the verb is in the class `light` (`make`, `take`) or is a copula: a dependent with the relation `cop`, or a form of the class `be` that is the head of the clause; the hit is the words from the noun phrase of the subject to the verb |
| `STY-S12` | Inanimate actor | `clarity` | words, syntax, reading | none | warn | none | for a reader: an active clause whose verb is in the class `animate` (`argue`, `believe`), where the word that does the action is of a chain of the kind `object`, `abstract` or `place`. This word is the subject of the clause; a clause with no subject of its own shares one, and the actor of a relative clause is the noun that the clause is about. A word is of a chain if a mention of the chain has it, or if the answer of the reader to its obligation `REF` names the chain. The hit is the words from the actor to the verb |
| `STY-S13` | Late subject | `clarity` | words, syntax | none | warn | none | a sentence where 12 words or more come before the subject of its root; the subject starts at the first word of its subtree; the hit is the noun phrase of the subject |
| `STY-S14` | Stacked asides | `clarity` | words, syntax | none | warn | none | a sentence of 35 words or more that has a parenthetical (a word with the relation `parataxis` or `appos`) and a relative clause (a word with the relation `acl:relcl`); the hit is the sentence |
| `STY-S15` | Noun stack | `clarity` | words, syntax | none | warn | none | three words or more in a row in one sentence with the part of speech `NOUN`; a noun whose form or lemma has the register `technical` is in no stack and ends a row; the hit is the nouns |
| `STY-S16` | Dramatic dash or colon | `clarity` | words, syntax | none | ban for a dash, warn for a colon | none | a dash (`-`, `–`, `—`, `--`, `---`) or a colon between two clauses: the head of the mark in the tree is the head of a clause on one side of it, and the sentence has a clause on the other side; a clause is on a side if its head and the subject among its dependents are on that side; the hit is the mark |
| `STY-S17` | Cleft for emphasis | `clarity` | words, syntax | none | warn | none | a predicate with a copula, a dependent `it` and, after it, a dependent clause that starts with `that`: with `it` as an expletive (`expl`) each such clause counts, and with `it` as a subject the clause is a relative clause (`acl:relcl`, `advcl:relcl`); the hit is the words from `it` to `that`. Also a clause that starts with `what` as the subject of a copula: the subject is a clause (`csubj`) or has a relative clause; the hit is the subject and the copula |
| `STY-S18` | Bare relative clause | `clarity` | words, syntax | none | warn | none | a verb with the relation `acl:relcl` that has no dependent with one of the relations `obj`, `iobj`, `ccomp`, `xcomp`, `obl`, `advcl`, `advmod`, `nmod`, `csubj` and `dep`; the relative pronoun at the start of the clause does not count. A clause after a comma or an opening bracket, the clause of a cleft with `it`, and a clause in a sentence whose root has an expletive are no hits; the hit is the clause |
| `STY-P04` | Closing sentence adds nothing | `clarity` | words, reading | syntax | warn | none | for a reader: the last sentence of a paragraph of three sentences or more, where the units of the sentence express propositions, a unit before the sentence expresses each of these propositions, and no chain has its first mention in the sentence; the hit is the sentence |
| `STY-P05` | Unconnected neighbours | `clarity` | words, reading | syntax | warn | none | for a reader with chains: two sentences in a row of one paragraph that have no link; the hit is the second sentence |
| `STY-P06` | Contrast with nothing | `clarity` | words, reading | syntax | warn | none | for a reader with chains: a connective that the reader takes as a contrast (`"type": "contrast"`) between sides in two sentences or more, where the sentence of the side in `to` has no link to the sentence of a side in `from`; the answer to the connective is no link; the hit is the connective |
| `STY-F01` | Em dashes | `format` | words | none | ban | 2 for each document | class `em-dash` |
| `STY-F02` | Bold opening of a list item | `format` | markdown | none | ban | none | a list item whose content starts with strong emphasis; the hit is the words of the emphasis |
| `STY-F03` | Decorative character | `format` | words | none | ban | none | each word that is a member of the class `decor`, or that has a character of the class: `doesn’t` has the right single quotation mark |
| `STY-F04` | Emphasis as structure | `format` | markdown | none | ban | none | a paragraph whose content starts with emphasis or with strong emphasis; the hit is the words of the emphasis |
| `STY-F05` | Heading | `format` | markdown | none | warn | none | each heading with a word; the rule is off by default |
| `STY-E01` | Vague likelihood word | `estimative` | words | reading | warn | none | class `likelihood-vague`; for a reader, only a word in a unit that the author asserts |
| `STY-E02` | Mixed scale terms | `estimative` | words | none | warn | none | when a document has terms of both classes `estimative-first` and `estimative-second`: each term of the class that is not the class of the first term of the document |
| `STY-E03` | Likelihood and confidence together | `estimative` | words | syntax | warn | none | a sentence with a term of the estimative scale and a member of the class `confidence`: the words from the first of them to the last |
| `STY-E04` | Certainty word | `estimative` | words | reading | warn | none | class `certainty`, without the words that are a part of a term of the scale, such as `certain` in `almost certain`; for a reader, only a word in a unit that the author asserts |
| `STY-Q01` | Quotation with no source | `scholarly` | markdown, reading | none | ban | none | for a reader: each obligation of the kind `QUOTE` whose answer names no source (`{"source": null}`), at the quoted words. A quotation with a source, with no answer, or with a reason for no answer, is no hit |
| `STY-Q02` | Quotation not found in its source | `scholarly` | markdown, sources | syntax | ban | none | a quotation whose words are not in the registered text of its source. A citation is for a quotation when it is in a sentence with a word of the quotation. The rule reads a quotation if each source that its citations name has a registered text; the hit is the quoted words |
| `STY-Q03` | Quotation with no locator | `scholarly` | markdown | syntax | warn | none | a sentence with quoted words and a citation, where no citation of the sentence has a page or a section; the hit is the quoted words |

Some rules of the specification list more than one layer. Such a rule runs when the layers that it needs are present, and each other layer refines its result: the column "Refined by" names it. A rule that ran without a refining layer gives an approximation. For example, `STY-W04` cannot see that the subject of `do` is a person. Each response names these layers in the field `without` of the rule, the text of a result has a line such as `Run without the layer syntax: STY-W04, STY-W06, STY-T06.`, and the report says `run without the layer syntax`.

A rule ran without the syntax layer in two cases: the version has no current annotation; or a paragraph with a word has no annotation in force. In the second case, the text of a result names the paragraphs: `Run without the layer syntax for p03, p04: STY-S02, STY-S03.`

The layer of the readings is the well-formed readings of the version. This build reads it for each rule with `reading` in the column "Needs" or in the column "Refined by". The rules `STY-S01`, `STY-S08`, `STY-S12`, `STY-P04` to `STY-P06`, `STY-C03` to `STY-C06` and `STY-Q01` need the layer: such a rule does not run in a version with no well-formed reading, and each of its findings rests on the reading of a reader. `STY-S12` and `STY-P02` read the kinds of the chains of a reading: the reader says what a chain is about, and so if a subject is a person, a thing, a place or an abstract thing. The kind `place` is in the list of the kinds for the rule `STY-S12` of the specification. The specification gives the rule the layers of the syntax and of the readings. The rule reads the obligations of the kind `NEGC`, which read words only, so it needs no syntax annotation: where the words after a negation correct no denial, the reader gives a reason for no answer. The rule `STY-S08` reads the obligations of the kind `RANGE` in the same way. A version can have the readings of more than one reader, and no reading is in force. So a rule that a reading refines reads the document as each reader reads it:

- With no well-formed reading, the rule has the findings of the words.
- A finding of the words stays a finding if the rule gives it for one reader at least. It names no reader, so it keeps its id and its decision when a reader reads the text.
- A finding that the rule gives for a reader, and does not give for the words alone, rests on the reading of this reader. It names the reader in the field `readers`, before the reader of a syntax annotation on which it also rests. Each reader has a finding of its own, so a finding stays the same finding when another reader reads the text.
- A finding that rests on a reading has the flag for the independence of its readers: `not-independent` or `corroborated` (see "Comparison").

The rules `STY-E01` and `STY-E04` are about what the author asserts. For a reader, a hit of such a rule stays only if the unit of its first word has the force `assert` and the holder `author`: the word `might` in a view that the text reports, in a question or in a supposition is no estimate of the author. The unit of a word is the shortest unit of the reading that has the word, so a clause with the words of another holder is a unit of its own inside a sentence of the author. A hit at a word of no unit stays, because the reading says nothing about the word. As for each rule that a reading refines, a finding of the words stays a finding if one reader at least keeps it.

The rules `STY-C03` to `STY-C06` read what the units of a reading do: the force of each unit, the propositions that it expresses, and the steps of the argument map. They read the units in the order of the text: by the paragraphs of the document, and in a paragraph by the first word. For `STY-C03`, the first paragraph and the last paragraph are the first block and the last block of the kind `para`: a heading is no paragraph. An introduction and a conclusion say the point of a text, so their units do not count. For `STY-C05`, a step replies to a point that the text grants in three cases: the point is one of its premises; the step attacks a step that has the point as a premise or as its conclusion; or the assertion after the point is a premise or the conclusion of the step. The text then reasons from the point, against what the point is held to show, or for the claim that it puts against the point. A step for the point itself is no reply. The rule reads only a map with a step and two units that each express a proposition: with less, a reading does not say that the text gives no reply.

The rules `STY-P04`, `STY-P05` and `STY-P06` read what joins the sentences of a paragraph for a reader. Two sentences have a link if a chain of the reading has a mention in each of them, or if an answer of the reader joins them. The chains of a sentence are those with a mention that has a word of the sentence, and those that the answers to the obligations `REF` at its words name. An answer has ends: the first word of its obligation, the words of each unit that it names, and the words that it names. It joins two sentences if it has an end in each of them. So a connective joins the sentences of its sides, a question joins its sentence to the sentence of the unit that answers it, and a word that points at a part of the discourse joins its sentence to this part. The specification names the chains and the connectives; each other answer that names a unit or some words is a link too, because the reader gives it as one.

Each of the three rules says that a reading does not have something: a new chain, a new proposition or a link. So the rules read a sentence only if the reading says something about each of its words that could have a link: the reading has an answer to each obligation at the words of the sentence, and the sentence has no place where a narrow form raised no obligation (see "Obligations"). A reader gets no question about a narrow form, such as `that`, in a paragraph with no syntax annotation, so the reading cannot say what the word points at. For the same reason, `STY-P05` and `STY-P06` read only a reading with a chain, and `STY-P04` reads only a last sentence whose units express a proposition: a reading with no chain does not say what two sentences share, and a unit with no proposition does not say what its sentence adds. A place comes before a sentence if it starts before the sentence and has no word of it.

For example, the words `Of course` are a warning of `STY-T05`. A reader `a1` answers the obligation `STANCE` at these words with `{"support": []}`: for this reader, the words are a ban, with the reason `class obvious, and nothing in the text supports the claim`. If `a1` is the only reader, the report has the ban and not the warning. If a second reader names a unit that supports the claim, the report has the warning and the ban of `a1`.

A rule ran without the layer of the readings if the version has no well-formed reading, or if no such reading reads a paragraph with a word. In the second case, the text of a result names the paragraphs (`Run without the layer reading for p03: STY-S03, STY-T05.`), and the report has the line `No well-formed reading reads p03.` `style_check`, `doc_revise`, `doc_status` and `report` read the readings of the version, so each of them gives the same findings of the rules. A finding of a rule that a reading refines is in the tier of its rule in `doc_status`, and a finding of a rule that needs a reading is in the tier `T2`. A waiver of the source for a block leaves out the hits of each reader in the block.

Some rules read sentences. With no syntax annotation, these are the provisional sentences: a paragraph is cut at `.`, `?`, `!` and `…`, with exceptions for the class `abbreviation`, for initials, and for an end mark before a word in lower case. A code span, mathematics and a citation key with no brackets have no words, and each stands for a word of its sentence: after an end mark, such a span starts a sentence, also before a word in lower case, as in `It is so. @smith2020 says no.` A span that stands for a word has no word number, so a sentence that starts with one opens with the words after it. This split can be wrong, so each of these rules names `syntax` in "Refined by". A pattern of sentences is in one paragraph, and a count of words does not count punctuation marks. The finding for three paragraphs that open with ordinals points at the ordinal of the first paragraph.

`STY-Q02` compares the words of a quotation with the registered text of its source. The tool `source_put` registers the text of a source by its citation key, and the server keeps it in the workspace. A request of `doc_open`, `doc_revise`, `doc_status`, `style_check` or `report` can hold the registered source texts in the field `sources`: for the citation key of a source, its text, as in `{"smith2020": "The result is robust in each run."}`. The executable cuts a source text into words as it cuts a document. The layer `sources` is present if the request has one source text or more: without one, a result has the line `Not run, because the layer sources is absent: STY-Q02.`

- A citation is for a quotation when it is in a sentence that has a word of the quotation, so each citation of a block quotation is for it. The sentence of a citation is that of the rule `STY-Q03`.
- The rule reads a quotation if it has a citation, and if each source that its citations name has a registered text. If one of these sources has no registered text, the words can be the words of that source, and the rule does not read the quotation.
- The rule compares the keys of the words that have a letter or a digit. So the case of a letter and the punctuation make no difference, and the words of a quotation can go from one paragraph of the source to the next.
- An ellipsis (`...` or `…`) says that the quotation leaves out words of the source, and words in square brackets are words that the quotation adds, such as `[sic]`. The words between such marks are a run. A quotation is in a text if each of its runs is in the text, in the order of the quotation. Full stops with a space between them are no ellipsis.
- A quotation is a hit if its words are in the text of none of its sources. The finding names the first of them: `the words are not in the registered text of the source @smith2020`.

The certificate of a version does not have the registered source texts: a source text can be much longer than the document, and the kernel of Lean compares texts slowly (see "The cost of the kernel"). In a certificate file, the theorem `style_idle` names the rule `STY-Q02` as a rule that does not run.

`STY-Q03` reads citations in pandoc form. A citation is for a quotation when the two are in one sentence. A citation in brackets after the end mark is of the sentence before it, and a key with no brackets between two sentences is of the sentence after it. A citation has a locator if its text outside its keys has a digit, a section sign or a paragraph sign, as in `[@smith2020, p. 12]`. A key with no brackets has its locator in brackets after it, as in `@smith2020 [p. 12]`. The test does not see a locator with no digit, such as a page in Roman numerals: waive the rule for such a block.

Some rules ask who does the action of a clause. With a syntax annotation, the answer is the subject of the clause; a conjunct has the subject of the clause before it, an open complement has the object or the subject of the clause that governs it, and the subject of a relative clause stands for the noun of the clause. A person is a proper noun, or a word whose form or lemma is in the class `person`. So `we do the hard work` and `Kant does the work` are no hits of `STY-W04`, and `the distinction does a lot of work` is one. A rule that needs the syntax layer reads only the paragraphs with an annotation in force, and a budget of such a rule counts the words of these paragraphs.

Some rules read the clauses of an annotation. The head of a clause is a verb (`VERB` or `AUX`), or a word with a copula (`cop`). It is the root of its sentence, or it has one of the relations `ccomp`, `xcomp`, `advcl`, `acl`, `csubj` and `parataxis`, or it is a conjunct of the head of a clause. A clause is passive if its head has a dependent with the relation `nsubj:pass`, `csubj:pass` or `aux:pass`.

The copula of a clause is the dependent of its head with the relation `cop`, or the head itself if it is a form of the class `be`, as in `the decision is that we go`. `STY-S11` and `STY-S17` read it.

A declared term is a word with the register `technical`. `STY-W03` and `STY-W05` give no finding for such a word, and for `STY-S15` such a noun is in no noun stack. A term of more than one word has no entry of its own: give the register to its nouns, or waive the rule for the block.

A rule can have a second reaction for the hits of one kind. `STY-P01` gives a warning for a short sentence, and a ban for a paragraph of one short sentence. `STY-S16` is a ban for a dash and a warning for a colon. The budget of a rule does not count the hits of the second kind: each of them is a finding. For `STY-P01`, a sentence ends in an end mark, so a title is not a sentence.

The classes `estimative-first` and `estimative-second` hold the two columns of terms of the estimative scale of ICD 203. A term inside a longer term, such as `likely` in `very likely`, is not a term of its own.

For `STY-C02`, a run of words is a run of the keys of the words with a letter or a digit, so punctuation marks and capital letters do not hide a copy. The rule sorts the runs of the document with a merge sort, so its time grows as `n log n` with the number of words.

A rule does not read each part of a document. A code block is no block of text, and a code span and mathematics are opaque spans, so they have no words. A rule also does not read the inside of a quotation: a hit whose words are all between two double quotation marks, or all in a block quotation, is no hit, because the words are not the words of the author. A quotation mark with no partner quotes nothing, and a single quotation mark is not read as a mark of a quotation, because it can be an apostrophe. The rules of the pack `format` are about the characters of the document, so they read quotations too.

An author can waive a rule for one block of text. The waiver is an HTML comment on lines of its own before the block:

```markdown
<!-- baroco: allow STY-F01 because the dashes are in a quoted title -->
The book has the title "Words --- and things --- in order".
```

The words of the comment are `baroco:`, `allow`, the id of a rule, `because`, and a reason. The waiver is for the next block of text after the comment. The rule leaves out its hits in this block: they are no findings, and they do not count for a budget. A response names the blocks for which the source waives a rule: in the field `waived` of the rule, and in a line of its text such as `Waived in the source: STY-F01 in p03.` The report lists each waiver of the source with its reason and with the number of hits that it leaves out. It also lists each finding that `finding_set` waived, so no waiver is silent.

A comment that starts with `baroco:` and is no waiver in effect gives the finding `SRC-WAIVER`, a warning about the document as a whole. The comment has another form, it is inside a block of text, no rule has its id, or no block of text follows it. `Baroco/Report/Waiver.lean` reads the comments.

A rule can give a finding about the document as a whole. Such a finding has no paragraph, no span and no quote, and the report lists it under "Document". `STY-C07` is such a rule. The coefficient of variation is the standard deviation of the sentence lengths divided by their mean. The rule compares squares by cross-multiplication, so it uses whole numbers only.

A request to `style_check` can name paragraphs in the field `paras`. The rules still read the whole document, and the findings log still gets each new finding, but the response lists the findings in these paragraphs only. A finding about the document as a whole is in no paragraph.

The findings of a document are in text order: by paragraph, then by the first word of the span, then by the word after its last word, then by the id of the rule. The findings about the document as a whole are last.

The owner changes a rule in `lexicon/house.json` or in the local lexicon, in the field `rules`:

```json
{"schema": "baroco/0.1", "cls": {},
 "rules": {"STY-W08": {"severity": "note", "budget": {"limit": 1, "per": 100}},
           "STY-F01": {"off": true}}}
```

A severity in a setting is the severity of each finding of the rule, also for a rule with two reactions.

One rule is off by default: `STY-F05`, which finds each heading. It is for a text that must have no heading. The setting `{"off": false}` turns it on.

Each response lists every rule with its severity and budget after these settings, and with its status: `run`, `not-run` (a layer that the rule needs is absent) or `off` (by a setting, or by default).

## Syntax annotations

A syntax annotation is the work of a reader: a model session, a parser or a person. It gives each word of a paragraph its lemma, its part of speech, its features, its head and its relation, in the scheme of Universal Dependencies. `syntax_put` takes the annotation of one paragraph by one reader as CoNLL-U text, and validates it against the words of the paragraph.

The text has one row for each word: ten columns with a tab between each two of them (ID, FORM, LEMMA, UPOS, XPOS, FEATS, HEAD, DEPREL, DEPS, MISC). A blank line ends a sentence, and the ids start again at 1 in each sentence. The head 0 is the root. A line that starts with `#` is a comment. A range line, such as `2-3`, gives the form of a token of two words. The column MISC can give a second analysis of a word: `Alt=<head>:<relation>:<live|remote>`. The validation does not read the columns XPOS and DEPS, and it does not compare the form of a range line with the token.

```
# text = It doesn't follow.
1	It	it	PRON	_	_	4	nsubj	_	_
2-3	doesn't	_	_	_	_	_	_	_	_
2	does	do	AUX	_	Mood=Ind|Tense=Pres|VerbForm=Fin	4	aux	_	_
3	n't	not	PART	_	_	4	advmod	_	_
4	follow	follow	VERB	_	VerbForm=Inf	0	root	_	_
5	.	.	PUNCT	_	_	4	punct	_	_
```

A text with a fault of this form is rejected with the code `bad-conllu`. The message names each line with a fault, 10 lines at most. A paragraph with no word, such as a paragraph that is one code span, has no annotation: a request for it is rejected with the code `no-words`.

The reader can give a second analysis of a word in the column MISC: `Alt=<head>:<relation>:<live|remote>`. An alternative gives one other head and one other relation to one word. With the alternative in the place of the head of its word, the heads of the sentence still make a tree with one root: the checks `SYN-ROOT` and `SYN-CYCLE` make sure of this.

The checks run in this order. Each finding points at words of the paragraph and names the reader.

| Check | Severity | Condition |
|---|---|---|
| `SYN-ECHO` | error | each row has the form of its word, character for character |
| `SYN-COVER` | error | the rows cover each word of the paragraph, in order, once |
| `SYN-ROOT` | error | each sentence has one root: one row with the head 0; this row, and no other row, has the relation `root`. An alternative keeps the root: the alternative of the root has the head 0, and no other alternative has it |
| `SYN-CYCLE` | error | the heads of a sentence make a tree: a head is a row of the sentence and not the row itself, and no heads make a cycle. The head of an alternative is a row of the sentence too, and it is not the word itself or a word below it |
| `SYN-LABEL` | error | each part of speech is one of the 17 tags, and each relation is one of the 37 universal relations or one of the 16 subtypes for English; a subtype that is not in the list gives a note, and the checks read its universal relation |
| `SYN-FEAT` | warn | a word with the tag `VERB` or `AUX` has the feature `VerbForm`; a finite word with the tag `VERB` has the feature `Tense`, but not in the imperative mood |
| `SYN-PUNCT` | warn | a punctuation mark is the head of no word; it can be the head of a punctuation mark |
| `SYN-ESCAPE` | warn | 2 words in 100 of the paragraph, at most, have the tag `X` or the relation `dep` |
| `SYN-NONPROJ` | note | each word between a word and its head is below that head in the tree: no arc crosses a different arc |
| `SYN-LONG` | note | a sentence has 60 words at most; a punctuation mark is no word in this count |

`SYN-ECHO` and `SYN-COVER` come from an edit report: a shortest list of the words with no row, the rows of no word and the rows with a form that is not the form of their word. If the forms of the rows are not the words of the paragraph, a row has no sure place, so the other checks do not run. `Baroco/Syntax/Edit.lean` follows the token diff of StoryLangLib.

A paragraph can have the current annotations of two readers or more: two model sessions, or a model session and a parser. The check `DIFF-ATTACH` compares the annotation in force of a paragraph with each other current annotation of it (the specification, section 9.6). A word to which the two give two heads has a finding: a note at the word that names the two readers and the two heads, as in `The readers parser and s1 give the word "telescope" two heads: "man" (3) and "saw" (1). The structure of the sentence is possibly ambiguous.` A word that one of the two takes as a punctuation mark has no finding. `Baroco/Syntax/Attach.lean` has the check. The finding is a finding of the syntax layer: it is in the results of `style_check`, `report`, `doc_status` and `doc_revise` with the warnings and the notes of the annotations, and it is of tier T1.

The MCP tool `syntax_put` takes the handle of the last version of a document in the field `doc`, with `para`, `reader` and `conllu`.

### The parser reader

A statistical parser of Universal Dependencies can be a reader of the syntax layer (the specification, section 9.6). The parser is an optional part, and it is off by default: the server has one only if the environment variable `BAROCO_PARSER` holds its command. The server has no other dependency for it.

- The command reads CoNLL-U text on standard input: the words of the sentences of one paragraph, each with its id and its form, and `_` in each other column. It writes CoNLL-U text with the same sentences and the same words on standard output. The program `udpipe` of UDPipe 1 is such a command: `BAROCO_PARSER="udpipe --tag --parse /path/to/english.udpipe"`. Another parser needs a small program that reads and writes this format.
- The executable starts no process, so the subcommand `syntax_parse` has two calls. The first call has `para` and `reader`: the response has the words of the paragraph for the parser, in the field `parse`. The sentences are the provisional sentences of the paragraph. The second call has the output of the parser in the field `parsed`. The rows of the parser get the forms of the words, and they are an annotation of the paragraph by the reader: the response is that of `syntax_put`.
- A parser must keep the sentences and the words that it gets. An output with another number of sentences, or with another number of rows in a sentence, is rejected (`parser-output`), and an output that is not CoNLL-U text is rejected too (`bad-conllu`). A comment, a range line, and the columns XPOS, DEPS and MISC of the output are not read.
- The tool `syntax_parse` takes `doc`, `para` and `reader` (the name `parser` without this argument). The server runs the parser between the two calls, with 120 seconds for one paragraph, and writes an accepted annotation to the file of the reader. A parser that cannot start, that does not end or that ends with an error is an error of the tool.
- A parser can be wrong, so the checks of `syntax_put` accept or reject its rows (principle P6). The annotation in force for a paragraph is that of the first reader in the order of the names: the rows of the reader `parser` are in force where a reader `s1` has rows too. The check `DIFF-ATTACH` reports each word to which the two give two heads.

The syntax layer of a version is the current annotations of its readers. `style_check`, `report`, `doc_status` and `doc_revise` get the annotations of the workspace in the field `syntax` of their requests, and validate each of them again. For the style rules, one annotation is in force for a paragraph: the current annotation of the reader whose name is first in the order of the names (decision D39 in `TODO.md`). The sentences of such a paragraph are the sentences of the annotation, and not the provisional sentences. The field `in_force` of a response names the reader for each paragraph, and the text has a line such as `Syntax in force: s1 for p01, p02.`

A finding rests on an annotation if the rule does not give its hit for the document without the annotations: for example, a short sentence that only the annotation cuts, or a word that matches a member of a class by its lemma. Such a finding names the reader of the annotation in force for its paragraph, in its field `readers`. The readers of a finding are in its key, so the triage can blame the reading. A finding that the rule gives without the annotations too names no reader: it is the same finding before and after a reader gives an annotation, with its id and its decision. A lemma is compared by its key, as a form is. The detectors that read a closed list of forms, such as the forms of `do`, compare forms only (decision D40 in `TODO.md`).

A hit can depend on the analysis of a word. A paragraph with an annotation in force has one more analysis for each live alternative of one of its words: the rows with the alternative in the place of the head and the relation of the word. If a rule gives a hit for the paragraph alone, and does not give it for the paragraph alone with one of these analyses, the finding of the hit has the flag `analysis-dependent`, and its message names the word: `The hit is not there with the alternative analysis of "daily".` A remote alternative gives no flag. A hit that only an alternative gives is no finding. The flag and the message are not in the key of a finding, so the finding keeps its id and its decision.

The report names each stored annotation with its state. Its section "Checks" has a line for the annotations in force, a line for the current annotations that are not in force (those of a second reader), a line for the stale annotations, and a line for the paragraphs with no annotation in force. The JSON form has the same data in the fields `in_force` and `syntax`.

The warnings and the notes of each current annotation, of each reader, are current findings of the document. `doc_status` counts them in tier T1, which the response has if the version has a current annotation.

The response for an accepted annotation has the obligations that the annotation adds to the paragraph, in the field `obligations`: those that the paragraph has with the annotation and does not have, by id, with no annotation. They are the units of the clauses, and the obligations of the narrow triggers to which the annotation gives a listed part of speech. The field `in_force` names the annotation in force for the paragraph after the call. If this is the annotation of another reader, whose name is first in the order of the names, the new annotation adds no obligation, and the text of the response says so. For this, a request carries the lexicon and the annotations that the workspace has, in the fields `lexicon` and `syntax`.

An annotation with an error is rejected: the response has `accepted: false`, and its findings say which rows to correct. These findings have no id, and the findings log gets no record. An annotation with no error is accepted. Its warnings and its notes are findings of the document, with ids and decisions as the findings of the style rules have them. The field `annotation` of the response holds the text for the workspace: the text of the request with a line feed after each line and with no blank line at its end.

## Obligations

An obligation is a question that the server puts to the reader of a text, at some words of a paragraph. The server computes the obligations from the words, the triggers of the lexicon and the syntax annotation in force, so a reader cannot leave a question out. `obligations` gives them for a version of a document. A request can name paragraphs in the field `paras` and kinds in the field `kinds`.

| Kind | Raised by | Question | Answer |
|---|---|---|---|
| `UNIT` | each sentence with a word; in a paragraph with a syntax annotation in force, also the head of each clause | what does it say, with what force, and who says it? | `units` |
| `REF` | a pronoun or a demonstrative: `it`, `they`, `this`, `the former`; `that` and `one` are narrow | what does it refer to? | `reference` |
| `CONN` | a connective: `so`, `because`, `if`, `however`, `it follows that`; `for`, `as`, `before`, `after` and `until` are narrow | which relation does it signal, and between which units? | `relation` |
| `ATTR` | a reporting verb or a frame: `argues`, `according to`, `on * 's account` | whose view is it, how far does the view extend, and does the author endorse it? | `attribution` |
| `STANCE` | a word of assurance or a hedge: `surely`, `of course`, `perhaps`, `seems` | what in the text supports the marked claim? | `support` |
| `QUEST` | each sentence that ends in a question mark | is it a real question, and where does the text answer it? | `question` |
| `PROM` | a forward reference: `I will argue`, `below` | what does it promise, and where does the text deliver it? | `promise` |
| `BACK` | a back reference: `as noted`, `above`, `recall` | what does it point at? | `pointer` |
| `SCOPE` | a sentence with two scope-bearing words or more: `every`, `no one`, `not`, `must`, `if`, `a` | which takes scope over which? | `order` |
| `MODAL` | a modal word: `must`, `may`, `can`, `have to`, `necessarily` | which kind of modality does it have? | `modality` |
| `QUANT` | a quantifier: `every`, `all`, `no`, `most`, `a few`, `almost all` | how many does it say, and of which things? | `quantity` |
| `NEGC` | a negation with a correction after it: `not ..., but ...`; `not ... — ...`; `not .... Rather, ...` | was the denied claim put forward, and where? | `denial` |
| `TERM` | the first use of a technical term: a word with the register `technical` in the lexicon | in which sense does the text use the term? | `sense` |
| `DEF` | in a paragraph with a syntax annotation, a singular noun phrase with the determiner `the` and no earlier mention of its noun: `the door`, after no word `door` | what makes it definite? | `definiteness` |
| `CMP` | a comparative with no `than` after it in its sentence: `the new tool is better` | what does it compare with? | `standard` |
| `EX` | a form that introduces an example: `for example`, `such as`, `consider` | which general claim does it give an example of? | `instance` |
| `QUOTE` | a quotation: the words between two double quotation marks, or a block quotation | who is quoted? | `source` |
| `CITE` | a sentence with one citation or more: `The result is robust [@smith2020].` | which claim do the citations support? | `claim` |
| `RANGE` | the word `from` with the word `to` after it in one sentence: `from startups to banks` | which scale joins the two ends of the range? | `scale` |

The record of an obligation (`schema/obligation.json`) has these fields:

- `id`: `O:<paragraph>:<KIND>:<first word>`, for example `O:p01:CONN:6`. The obligations of a paragraph are a function of the words of this paragraph, so an id does not change when another paragraph changes. The kinds `TERM` and `DEF` are the exceptions: the first use of a term and the first mention of a noun are facts about the document.
- `kind`, `para`, and `span`: the words that raise the question. The specification names the last field `at`; it is `span` here, as in a finding.
- `question`: the question as text. The question of a trigger and of a clause quotes the words of the text: `Which relation does "So" signal, and between which units?`
- `answer_type`: the name of the form of answer of the kind, from the table.
- `source`: `sentence`, `clause`, `subject`, `comparative`, `phrase`, `quotation`, `citation`, `trigger` or `term`. For a trigger, the field `trigger` has its text, for example `on * 's account`. The source `subject` is a bare plural subject of a clause of the syntax annotation in force, the source `comparative` is a word with the comparative degree in this annotation, and the source `phrase` is a noun phrase of this annotation. For the kind `NEGC`, the trigger is the negation, and for the kind `RANGE` it is the start form. For the source `term`, the field `term` has the key of the technical term: the word of the lexicon that has the register. The field `senses` has the ids of the senses of the term, if the lexicon gives it senses.
- `items`, for the kind `SCOPE` only: the words of each scope-bearing item of the sentence, in the order of the text, for example `[[0, 1], [3, 4]]`.

The rules:

- In one kind, the trigger with the most forms wins at a word, and no trigger of the kind starts inside its words: `even if` raises one `CONN`.
- The kinds do not hide each other: `it follows that` raises a `CONN`, and its word `it` raises a `REF`. A reader answers such a question in a few words.
- Quoted words raise obligations too. A reading can say that the question is for the author of the quoted words.
- A sentence with two scope-bearing items or more raises a `SCOPE` at its words. An item is a place where a form of the kinds `SCOPE`, `MODAL` or `QUANT` matches the words. The forms of the three kinds match as one list, and the longest match wins: `a few` is one item, and so is `no one`. The forms `a`, `an` and `some` are weak: a sentence whose items are all weak raises nothing. The question names each item with the number of its first word: `Which takes scope over which: "Every" (0), "a" (3)?`
- A negation with a correction form after it raises a `NEGC`. The negations are `not`, `n't`, `never` and `no`. The correction forms are `but`, `rather`, `instead`, a dash and a semicolon. The correction form is in the sentence of the negation, or it is the first word of the next sentence, and no other negation or correction form is between the two. The obligation has the words from the negation to the correction form: `Was the claim that the text denies with "not", before "but", put forward, and where?`
- In a paragraph with a syntax annotation, a singular noun phrase with the determiner `the` raises a `DEF`, if no earlier word of the document mentions its noun: `What makes "The door" definite?` The noun is a common noun without the feature `Number=Plur`, and the determiner is a dependent before it with the relation `det` and the lemma `the`. A word mentions the noun if it has the form of the noun, or the form of its lemma, in a paragraph with an annotation or with none. A plural form is no mention: a reader then says that the thing is familiar. The obligation has the words from the determiner to the noun, and its source is `phrase`. As the kind `TERM` does, this kind depends on the paragraphs before the paragraph of the obligation. A phrase can name no one thing, as in `on the other hand`: a reader says so with a reason for no answer.
- A comparative raises a `CMP` at its words if the text does not say what the comparison is with: `What does "better" compare with?` The comparatives are forms of the lexicon, such as `more`, `less` and `better`. In a paragraph with a syntax annotation, a word with the feature `Degree=Cmp` is a comparative too, such as `faster`: its source is `comparative`. A comparative raises nothing if the next comparative or end form after it is the end form `than` in its sentence. In `better and more simple than the old one`, the word `than` is after `more`, so `better` raises the question, and a reader gives the words of the standard. A comparative can have another sense, as in `more or less`: a reader says so with a reason for no answer.
- A form that introduces an example raises an `EX` at its words: `Which general claim does "for example" give an example of?` The words `for example` are a connective too, so they raise a `CONN` with the same words. The form `consider` has other senses, as in `consider the offer`: a reader says so with a reason for no answer.
- A quotation raises a `QUOTE` at its words: `Who is quoted here?` A quotation is the words between two double quotation marks, or the words of a block quotation. Marks with no word between them raise nothing. The marks can be for a word that the text mentions, and for no words of a speaker: a reader says so with a reason for no answer.
- A sentence with one citation or more raises a `CITE` at its words, and the question names each citation by its first key: `Which claim of the text has the support of the citations @smith2020 and @lee2019?` A citation has no words. Between two words of one sentence, it is of that sentence. Between two sentences, a citation in brackets is of the sentence before it, and a key with no brackets is of the sentence after it, as for the rule `STY-Q03`.
- The word `from` with the word `to` after it in its sentence raises a `RANGE`, if no other `from` or `to` is between the two. The obligation has the words from the one to the other: `Which scale joins the two ends of the range in "from startups to"?` The pattern reads words only, so it has places that give no range, such as `from here it is easy to see`: a reader says so with a reason for no answer.
- A word with the register `technical` in the lexicon is a use of a technical term, and the first use of each term in the document raises a `TERM`. In a paragraph with a syntax annotation, the lemma of a word names its term, so `premises` is a use of the term `premise`. The obligations of this kind depend on the paragraphs before them: a paragraph has no `TERM` for a term that an earlier paragraph uses. The record has the term in the field `term`. A text can use a term in more than one sense. The lexicon then has the senses of the word (`lexicon` with the operation `put`, in the field `sense`): each use of such a term raises a `TERM`, the question names the senses, and the record has their ids in the field `senses`.
- A match of the scope-bearing forms is an item if one of its forms raises an obligation there: a narrow form counts only where the syntax annotation gives its word a listed part of speech. An item is weak only if each such form is weak. So the order of the forms in the lexicon changes nothing.
- A narrow trigger raises an obligation only where the syntax annotation in force gives its first word one of the parts of speech of the trigger: `that` as a pronoun or a determiner, `before` as a conjunction. Each other place of a narrow trigger is a silent place. The response gives the number of silent places of each trigger in the field `silent`, and its text has the line `Places where a narrow form raised no obligation: 3 (REF that 1, CONN before 2).`
- In a paragraph with a syntax annotation, a plural noun with no determiner that is the subject of a clause in the present tense raises a `QUANT` at its word: `dogs bark` does not say how many dogs. The noun has the feature `Number=Plur`. A subject with a numeral, with a possessor or with a quantifier such as `few` raises no second question.
- In a paragraph with a syntax annotation in force, the sentences are those of the annotation, and the head of each clause raises a `UNIT` at its word. A unit that has this word answers it: the unit of the clause, or the unit of a clause that the clause is a part of. A sentence whose first word is the head of a clause (`Recall that ...`) has one `UNIT` at this word, that of the clause.
- An annotation removes no question of a trigger that is not narrow. `syntax_put` gives the obligations that an accepted annotation adds.

The response has each obligation of the paragraphs and of the kinds of the request: a reader answers each one, so the list has no limit. The field `in_force` names the reader of the syntax annotation in force for each of these paragraphs.

Each report has the section "Obligations": the number of obligations of the document, in all and for each kind, and the number of places where a narrow form raised no obligation, in all and for each trigger. So a reader of the report sees how many questions the narrow forms did not ask. The JSON form has the same numbers in the field `obligations`.

For the paragraph of the worked example of the specification, appendix C, `obligations` gives the 15 obligations of the specification, and three silent places:

```
Obligations: 15 (UNIT 4, REF 1, CONN 3, SCOPE 4, QUANT 3).
O:p01:UNIT:0 [0, 6) What does this sentence say, with what force, and who says it?
O:p01:SCOPE:0 [0, 6) Which takes scope over which: "Every" (0), "a" (3)?
O:p01:QUANT:0 [0, 1) How many does "Every" say, and of which things?
O:p01:UNIT:6 [6, 15) What does this sentence say, with what force, and who says it?
O:p01:CONN:6 [6, 7) Which relation does "So" signal, and between which units?
O:p01:SCOPE:6 [6, 15) Which takes scope over which: "something" (9), "every" (12)?
O:p01:QUANT:12 [12, 13) How many does "every" say, and of which things?
O:p01:UNIT:15 [15, 27) What does this sentence say, with what force, and who says it?
O:p01:CONN:15 [15, 16) Which relation does "If" signal, and between which units?
O:p01:SCOPE:15 [15, 27) Which takes scope over which: "If" (15), "something" (16), "every" (18), "anything" (24)?
O:p01:QUANT:18 [18, 19) How many does "every" say, and of which things?
O:p01:REF:21 [21, 22) What does "it" refer to?
O:p01:UNIT:27 [27, 34) What does this sentence say, with what force, and who says it?
O:p01:CONN:27 [27, 28) Which relation does "Therefore" signal, and between which units?
O:p01:SCOPE:27 [27, 34) Which takes scope over which: "something" (28), "anything" (31)?
Places where a narrow form raised no obligation: 3 (REF that 1, CONN before 2).
```

`obligations` reads a draft of 5,000 words in less than 0.1 seconds.

## Readings

A reading is what one reader says about the text of a version: the chains of the things that the text refers to (layer L3), the units of the discourse and the answers to the obligations (layer L4), the argument map (layer L5), the forms of the propositions (layer L6), a gist, and the reviews of the forms of other readers (see "Validity checks"). `reading_put` takes sections of a reading, merges them into the stored reading of the reader, and validates the result.

```json
{"reader": {"id": "b1", "role": "blind", "independence": "fresh", "saw": ["text", "words"]},
 "chains": [{"id": "e1", "label": "the first cause", "kind": "abstract",
             "mentions": [{"para": "p01", "span": [16, 17]}, {"para": "p01", "span": [21, 22]}]}],
 "units": [{"id": "u1", "para": "p01", "span": [0, 5], "force": "assert", "holder": "author", "ctx": "root"},
           {"id": "u2", "para": "p01", "span": [7, 14], "force": "assert", "holder": "author", "ctx": "root"}],
 "answers": {"O:p01:CONN:6": {"type": "inference", "from": ["u1"], "to": "u2", "mode": "deductive"},
             "O:p01:REF:21": {"type": "bound", "ante": {"para": "p01", "span": [16, 17]}}},
 "gist": {"thesis": "u4", "supports": ["u1", "u3"], "unargued": ["u1", "u3"]}}
```

- The record of the reader has its name, its role (`syntax`, `blind`, `author`, `formaliser`, `parser`, `human`), its independence (`fresh`, `shared`, `tool`) and what it was shown (`text`, `words`, `syntax`, `intent`, `readings`, `findings`, `versions`, `files`). The caller declares these, and the server cannot check them. A reader with the independence `fresh` saw only what a blind packet holds: the text, the words and the syntax annotations.
- A chain is one thing and the places where the text mentions it. Its kind is `person`, `group`, `object`, `place`, `event`, `abstract`, `claim`, `text` or `other`. A place is a paragraph and a span of words.
- A unit is some words of one paragraph that do one thing. Its force is `assert`, `suppose`, `define`, `stipulate`, `question`, `direct`, `promise`, `recall`, `concede`, `deny`, `report`, `exemplify`, `quote`, `meta` or `aside`. Its holder is `author`, `reader`, `hypothetical`, `common`, or the id of an opponent or the citation key of a source. Its context is `root`, or the id of the unit with the force `suppose` that opened the context. A unit with the force `report` also has `endorse`: `yes`, `no`, `neutral` or `unclear`.
- An id of a chain or of a unit is a letter and then letters, digits, hyphens and underscores. The words `root` and `outside` are no ids. An id names one thing in a reading.
- The gist names the unit that states the thesis, or `null`, the units that support it, and the units that the text gives with no argument.

An answer has the form of the kind of its obligation, or it is a reason for no answer: `{"na": "other-sense"}` for a form with another sense here, and `{"na": "quoted"}` for a form in quoted words. `CONN` and `QUEST` have the reason `quoted` only: a connective with another sense has the relation `none`. A `SCOPE` has the reason `other-sense` if fewer than two of its items bear scope in the sentence. A `NEGC` has this reason if the words after the negation do not correct a denial, as in `not only ... but also`. A `TERM` has it if the word is not the technical term there. A `RANGE` has it if the words give no range, as in `from here it is easy to see`.

| Kind | Answer |
|---|---|
| `UNIT` | no answer in `answers`: a unit that has a word of the sentence, or the head of the clause, answers it |
| `REF` | `{"type": "chain", "chain": "e1"}`; `{"type": "bound", "ante": <place>}` for a word that a quantifier phrase binds; `{"type": "discourse", "range": <place>}` for a word that points at a part of the text; `{"type": "expletive"}`; `{"type": "generic"}`. The first three can have `"cataphoric": true` |
| `CONN` | `{"type": "inference", "from": [<unit ids>], "to": <unit id>, "mode": "deductive"}`, with the mode `deductive` or `defeasible`; `{"type": <relation>, "from": [<sides>], "to": <side>}` for each other relation, where a side is a unit id or a place; `{"type": "none"}` |
| `ATTR` | `{"holder": <holder>, "extent": <place>, "endorse": "yes"}`, with `yes`, `no`, `neutral` or `unclear` |
| `STANCE` | `{"support": [<unit ids>]}`; an empty list says that nothing in the text supports the claim |
| `QUEST` | `{"type": "open", "answer": <unit id or null>}`; `{"type": "rhetorical", "asserts": <unit id>}` |
| `PROM` | `{"gloss": "...", "delivered": <unit id, "outside" or null>}` |
| `BACK` | `{"target": <unit id, place or null>}` |
| `SCOPE` | `{"order": [0, 3]}`: two items or more of the obligation, each by the number of its first word, from the item with the widest scope to the item with the narrowest. An item that the order does not name takes no part in it |
| `MODAL` | `{"modality": "deontic"}`, with `epistemic` (what is so, for all that the speaker knows), `deontic` (what a rule or a duty requires or permits), `alethic` (what is necessary or possible in itself), `ability` (what somebody or something is able to do) or `other` |
| `QUANT` | `{"force": "all", "domain": "events"}`, with the force `all`, `most`, `typical` (the normal things of the domain, with exceptions), `some` (one thing at least) or `kind` (the kind as a whole, and not its members); the domain is the things that the word speaks of, in your words |
| `NEGC` | `{"claim": <unit id or null>}`: the unit that puts forward the claim that the text denies. The value `null` says that no unit of the text does: nobody puts the claim forward |
| `DEF` | `{"type": "unique"}` for a phrase that presupposes exactly one such thing, as `the sun`; `{"type": "bridging", "anchor": {"para": "p01", "span": [3, 5]}}` for a thing that some earlier words bring with them, as `a house` brings `the door`; `{"type": "familiar"}` for a thing that the reader knows before the text names it |
| `CMP` | `{"standard": {"para": "p01", "span": [3, 5]}}` for a standard that some words of the text name, or `{"standard": "the old tool"}`: the standard in your words, if no words of the text name it |
| `EX` | `{"general": <unit id or null>}`: the unit with the general claim that the example is an instance of. The value `null` says that no unit of the text has this claim |
| `QUOTE` | `{"source": "smith2020"}`: the citation key of the source of the quoted words. The value `null` says that the text names no source for the words |
| `CITE` | `{"claim": <unit id or null>}`: the unit with the claim that the citations of the sentence support. The value `null` says that they support no claim of the text |
| `RANGE` | `{"scale": "time"}`: the scale that joins the two ends of the range, in your words, as for `from 1990 to 2000`. The value `null` says that no scale joins them: the two ends are two things, and the words name them as if they were the ends of a range |
| `TERM` | `{"type": "defined", "unit": <unit id>}` for a term that a unit of the text defines; `{"type": "background"}` for a term that the text takes as known, with no definition; `{"type": "sense", "sense": <sense id>}` for one of the senses that the lexicon gives to the term |

The relations of a connective are `inference`, `explanation`, `condition`, `concession`, `contrast`, `temporal`, `purpose`, `elaboration`, `instance`, `restatement`, `alternative`, `addition` and `none`. A relation goes from its first side to its second side: an `inference` goes from the reasons to the conclusion, and an `instance` goes from the examples to the general claim. An answer can have alternatives in the field `alts`: other answers of the same kind that a careful reader could give, each with `"status": "live"` or `"remote"` and, if the reader wants, a reason in `why`. A field that can be `null` must be there, so a reader says that it found nothing.

The field `map` has the argument map of the reading: what the text argues, in the words of the reader.

```json
"map": {"props": {"P1": {"gloss": "Each event has some cause.", "kind": "claim"},
                  "C1": {"gloss": "One thing caused each event."}},
        "steps": [{"id": "s1", "prems": ["P1"], "concl": "C1", "mode": "deductive",
                   "marker": "O:p01:CONN:6", "ctx": "root"}],
        "attacks": [{"id": "a1", "src": "s2", "tgt": "s1", "how": "undercut"}],
        "thesis": "C1"}
```

- A proposition has an id, a gloss and a kind: `claim`, `definition`, `observation`, `value` or `other`. A proposition with no kind is a claim. A unit names the propositions that it expresses in its field `props`.
- A step offers its premises as reasons to accept its conclusion. Its mode is `deductive` or `defeasible`. Its marker is the obligation of the kind `CONN` that the reading answers with an inference: the connective signals the step. A step that the text does not signal has `"marker": null`, so the field is necessary. Two steps can have one marker. The context of a step is `root`, or the id of a unit with the force `suppose`.
- An attack says that the step `src` attacks the step `tgt`. It denies the conclusion of the target (`rebut`), it denies that the premises support the conclusion (`undercut`), or it denies a premise (`undermine`): the field `on` then names the premise. Only an attack that undermines has the field `on`. Its premise is a premise of the target that no step argues for: to deny a premise that a step argues for, give an attack on that step.
- The thesis is one proposition.
- In a reading with a map, each inference has a step: an obligation that the reading answers with an inference is the marker of one step at least. If not, the reading has the finding `READ-INFER-NOSTEP`. A reading with no map has no layer L5, and no such finding.
- The specification gives an attack no id. An attack has one here, so that a call can replace it and remove it as each other item.

The field `forms` has the forms of the propositions of the map (layer L6): what each proposition says, in a language of logic (`Baroco/Read/Forms.lean`, `Baroco/Logic/`).

```json
"forms": {"sig": {"preds": {"Event": {"arity": 1, "say": "{0} is an event"},
                            "Causes": {"arity": 2, "say": "{0} caused {1}"}},
                  "consts": {"socrates": {"say": "Socrates"}}},
          "props": {"P1": {"form": "all e. Event(e) -> ex c. Causes(c, e)",
                           "alts": [{"form": "ex c. all e. Event(e) -> Causes(c, e)",
                                     "status": "live", "why": "the next sentence needs this reading"}],
                           "liberties": ["tense-dropped"],
                           "lex": [{"sym": "Event", "para": "p01", "span": [1, 2]},
                                   {"sym": "Causes", "para": "p01", "span": [2, 5]}]},
                    "P9": {"form": null, "reason": "The sentence is about what a person believes."}},
          "bridges": {"s1": ["ex c. all e. (ex d. Causes(d, e)) -> Causes(c, e)"]}}
```

- The signature declares each symbol of the forms. A predicate has the number of its arguments and a template that says it in English, in which `{0}` is the place of the first argument. The template has a place for each argument, and no other place. A constant has the words that name its thing. A symbol is a letter of ASCII, and then letters of ASCII, digits and `_`, and it is no word of the language (`all`, `ex`, `box`, `dia`, `true`, `false`). A symbol is a predicate or a constant, and not the two. A modality is one sense of "necessary" and "possible", such as what a person knows or what a rule requires. It has a name, a frame condition (`frame`: `K`, `T`, `S4`, `S5` or `KD45`) and two templates: `box` says that a thing is necessary in this sense, and `dia` says that it is possible. Each of the two templates has the place `{0}` for the thing, and no other place: `{"modals": {"know": {"frame": "S5", "box": "the author knows that {0}", "dia": "for all that the author knows, {0}"}}}`. The name of a modality has the form of a symbol.
- A form is text in ASCII, with the grammar of the specification, section 11.3 (`Baroco/Logic/Parse.lean`):

  ```
  form  := imp ( "<->" imp )?
  imp   := or ( "->" imp )?
  or    := and ( "|" and )*
  and   := un ( "&" un )*
  un    := "~" un | ("all" | "ex") var ("," var)* "." form
         | ("box" | "dia") ("[" name "]")? un | atom
  atom  := name "(" term ("," term)* ")" | name | term "=" term | term "!=" term
         | "(" form ")" | "true" | "false"
  term  := name
  ```

  A name in the place of a term is a variable if a quantifier around it binds this name, and a constant of the signature if not. The part of a quantifier after its full stop goes as far to the right as it can. `box` and `dia` are the modal operators. A name in square brackets is the name of a modality of the signature: `box[know] Rain` says that it is necessary in the sense of `know` that it rains, and `dia[know] Rain` says that it is possible. An operator with no name has the first modality of the signature, in the order of the names. A signature with no modality has no modal form.
- A reading keeps a form as the text that the reader gave, without the spaces at its two ends. The checks read the form of this text for the signature of the reading.
- An alternative is another form that a careful reader could give to the words, with the status `live` or `remote`.
- A liberty is a simplification that the form makes. The list is that of the specification, section 11.4: `tense-dropped`, `domain-restricted`, `generic-as-universal`, `conditional-as-material`, `donkey-as-universal`, `definite-as-unique-existential`, `definite-as-constant`, `plural-as-distributive`, `event-reified`, `attitude-as-atom`, `vague-as-sharp`, `or-as-inclusive`, `or-as-exclusive` and `modal-dropped`. The liberty `other` has a note: `{"other": "<the note>"}`.
- The lexical map links a symbol of the form to the words that express it. A symbol with no words in the text is implicit: `{"sym": "Before", "implicit": true}`. Each symbol of a form of the proposition, and of an alternative, has an entry. The words of an entry are in a unit that expresses the proposition: a unit names the propositions that it expresses in its field `props`.
- A proposition that the reader cannot state in the language has `"form": null` and a reason, and no other field.
- A bridge premise is a premise that the text does not state, and that the reader proposes for the gap of a step: `bridges` has, for the id of a step, the forms of its bridge premises. The checks of tier T4 say what each of them does to the gap of a step that is not valid (see "Validity checks"). The text does not state a bridge premise, so its symbols need no entry of a lexical map.
- A symbol of a call takes the place of the stored symbol with its name, the form of a proposition takes the place of its stored form, and the bridge premises of a step take the place of the stored ones of this step: an empty list removes them. The stored form of a proposition goes with the proposition: with an id of `remove` that the call does not send as a proposition. The stored bridge premises of a step go with the step in the same way. A call has no other way to remove a form or a symbol: a symbol that no form uses changes nothing.
- A reading names the paragraphs of the words of its lexical maps. If such a paragraph is stale, the form goes, and so does a form whose words were in a unit that expresses its proposition and are in no such unit now. The bridge premises of a step go with the step. The signature stays.
- The specification gives a constant "a name". The field is `say` here, as for a predicate.

A step can have a scheme: the pattern of reasoning that it follows (`Baroco/Arg/Scheme.lean`). The field `scheme` has its name, and the field `slots` has the slot of the scheme that each premise fills: `"scheme": "expert", "slots": {"E": "expert", "S": "said"}`. The list of the schemes is that of Walton, Reed and Macagno (2008), abridged, with two schemes for the steps that the text presents as necessary. The tables are a port from StoryLangLib, with the critical questions of each scheme.

| Scheme | The step argues | Necessary slots | Other slots |
|---|---|---|---|
| `deduction` | the conclusion follows from the premises of necessity | none | `premise`, `general`, `instance`, `condition`, `definition` |
| `definition` | the conclusion follows from what a term means | `definition` | `premise` |
| `example` | from examples to a general claim | `case` | `result`, `cause`, `principle`, `general` |
| `practical` | from a goal and a means to an action | `goal`, `means` | `problem`, `feasible`, `who`, `limit`, `needs` |
| `abduction` | from what somebody observed to its best explanation | `observed`, `rival` | `explanation`, `principle`, `general` |
| `track-record` | from past work to the ability to do new work | `past-work` | `self-assessment`, `similarity` |
| `expert` | from what an expert said | `expert`, `said` | `access` |
| `cause` | from a cause to its effect | `cause` | `effect`, `condition`, `limit`, `general` |
| `analogy` | from a similar case | `source`, `target`, `similarity` | none |
| `requirement` | from what a task needs and what somebody provides | `needs`, `provides` | `limit`, `general` |
| `counterexample` | from a case against a general claim | `case`, `general` | none |
| `perception` | from what somebody perceived | `perceived` | `access`, `condition` |
| `testimony` | from what a witness said | `said` | `witness`, `access` |
| `sign` | from a sign of something | `sign` | `general` |
| `rule` | from a rule and its condition | `condition` | `general` |

A scheme has critical questions, and each question brings an attack: on a premise (`undermine`), on the inference (`undercut`) or on the conclusion (`rebut`). A reader raises a question about a step in the field `raised` of the step, by the number of the question: `"raised": [2, 5]`. The reader raises a question that the text leaves open and whose answer matters to the conclusion.

| Scheme | Number | Critical question | The attack that it brings |
|---|---|---|---|
| `example` | 1 | Is the example true? | `undermine` |
| `example` | 2 | Is the example typical of the things that the general claim is about? | `undercut` |
| `example` | 3 | Are there enough examples? | `undercut` |
| `example` | 4 | Are there counterexamples? | `rebut` |
| `example` | 5 | Did special circumstances make the example work? | `undercut` |
| `practical` | 1 | Is the action possible? | `undermine` |
| `practical` | 2 | Do other actions reach the goal? | `undercut` |
| `practical` | 3 | Is this action the best of them? | `undercut` |
| `practical` | 4 | Does the goal conflict with other goals? | `rebut` |
| `practical` | 5 | What are the side effects and the costs of the action? | `rebut` |
| `abduction` | 1 | Does the explanation account for what was observed? | `undercut` |
| `abduction` | 2 | Is another explanation better, or as good? | `rebut` |
| `abduction` | 3 | How thorough was the search for other explanations? | `undercut` |
| `abduction` | 4 | Is it better to wait for more evidence? | `undercut` |
| `track-record` | 1 | Is the past work relevant to the new task? | `undercut` |
| `track-record` | 2 | Can somebody else verify the record? | `undermine` |
| `track-record` | 3 | Does the new task need something that the record does not show? | `undercut` |
| `expert` | 1 | Is the source an expert? | `undermine` |
| `expert` | 2 | Is the source an expert in the field of the claim? | `undercut` |
| `expert` | 3 | What exactly did the source say? | `undermine` |
| `expert` | 4 | Is the source reliable and without bias? | `undercut` |
| `expert` | 5 | Do other experts agree? | `rebut` |
| `expert` | 6 | Does what the source said rest on evidence? | `undercut` |
| `cause` | 1 | How strong is the causal link? | `undercut` |
| `cause` | 2 | Is the evidence for the causal link good enough? | `undermine` |
| `cause` | 3 | Can other factors interfere? | `undercut` |
| `analogy` | 1 | Are the two cases alike in the respects that matter? | `undercut` |
| `analogy` | 2 | Is there a relevant difference between the two cases? | `undercut` |
| `analogy` | 3 | Is there another analogy with the opposite conclusion? | `rebut` |
| `requirement` | 1 | Is the list of the needs complete? | `undercut` |
| `requirement` | 2 | Is each thing that is provided shown? | `undermine` |
| `requirement` | 3 | Do others provide the same? | `rebut` |
| `counterexample` | 1 | Is the counterexample real? | `undermine` |
| `counterexample` | 2 | Is the counterexample in the scope of the general claim? | `undercut` |
| `counterexample` | 3 | Can a small change of the general claim leave the counterexample out? | `rebut` |
| `perception` | 1 | Was the perceiver in a position to perceive it? | `undermine` |
| `perception` | 2 | Can the perception be a mistake? | `undercut` |
| `testimony` | 1 | Was the witness in a position to know? | `undermine` |
| `testimony` | 2 | Is the witness honest, with no reason to deceive? | `undercut` |
| `testimony` | 3 | Does the testimony agree with the other evidence? | `rebut` |
| `sign` | 1 | Is the sign reliable for this conclusion? | `undercut` |
| `sign` | 2 | Does the sign have another cause? | `rebut` |

A slot for a proposition that is no premise of its step is an error of the form of the reading (`READ-WF-RESOLVE`), and so is a critical question that the scheme of its step does not have. The checks `ARG-SHAPE`, `ARG-SLOT-OPEN` and `ARG-CQ` of tier T3 read the schemes (see "Coherence checks").

A reader can send a reading in more than one call. An item of a call takes the place of the stored item with its id: a chain, a unit, the answer to an obligation, or a proposition, a step or an attack of the map. The gist and the thesis of a call take the place of the stored ones, and the record of the reader is that of the last call. The field `remove` names stored chains, units and items of the map to remove, by id, and obligations whose stored answers to remove. The stored reading has its chains in the order of their ids, its units in the order of their words, its answers in the order of the obligations, and the items of its map in the order of their ids, so the same call a second time changes nothing: the response has `changed: false`.

A reading with an error is rejected: the response has `accepted: false`, its findings say what to correct, and the workspace keeps the stored reading. These findings have no id, and the findings log gets no record.

| Check | The reading must be such that |
|---|---|
| `READ-WF-ID` | each id names one chain, one unit or one item of the map |
| `READ-WF-RESOLVE` | a context, an answer and the gist name units and chains that the reading has; a unit, a step, an attack and the thesis name propositions and steps that the map has; the marker of a step is an obligation that the reading answers with an inference; a slot of a step is for one of its premises; a critical question that a step raises is a question of its scheme; a form is the form of a proposition of the map; an entry of a lexical map names a symbol of the signature; the bridge premises of a step are those of a step of the map |
| `READ-WF-SPAN` | the words of a chain, of a unit, of an answer and of an entry of a lexical map have a word and are words of a paragraph of the document |
| `READ-WF-CTX` | the context of a unit is `root`, or a unit with the force `suppose` that starts before the unit; the context of a step is `root`, or a unit with the force `suppose` |
| `READ-WF-ATTACK` | an attack that undermines names the premise that it denies in `on`: a premise of its target that no step with a premise concludes. No other attack names a premise |
| `READ-WF-READER` | a reader with the independence `fresh` saw only `text`, `words` and `syntax` |
| `READ-WF-SIG` | a symbol of the signature is a predicate or a constant, and not the two; the template of a predicate has a place for each argument of the predicate, from `{0}`, and no other place; each template of a modality has the place `{0}`, and no other place |
| `READ-WF-FORM` | the text of each form, of each alternative and of each bridge premise is a form of the language for the signature of the reading: it has the grammar of the forms, each name of a term is a variable of a quantifier around it or a constant, and each predicate has its number of arguments. So each form is closed |
| `READ-WF-LEX` | each symbol of the forms of a proposition has an entry in the lexical map of the proposition; the words of an entry are in a unit that expresses the proposition |
| `READ-COVER` | two units share words only if one of them is inside the other |
| `OBL-ANTE` | the antecedent of a reference (`ante`, `range`) starts before the word, or the answer has the flag `cataphoric` |
| `OBL-ORDER` | each word of an order of scope, and of each alternative of it, is the first word of a scope-bearing item of the obligation |
| `OBL-SENSE` | each sense that an answer to a `TERM` names, and each sense of an alternative of it, is a sense that the lexicon gives to the term of the obligation |

The checks `READ-WF-*` come first. If they have a finding, the response has no finding of the four other checks. `READ-WF-ATTACK` has the rules of ASPIC+ for an attack on a premise: an attack on a premise with an argument is an attack on the step of the argument, so the reader gives it as an attack on that step.

The checks read the stored reading with the sections of the call. So a call that changes the signature can make a stored form wrong, and a call that changes a unit can leave the words of a stored lexical map in no unit of the proposition. A finding of `READ-WF-FORM` has the fault of the parser, and its evidence has the text (`form`) and the number of the character of the fault in this text, from 0 (`at`). For an alternative, the evidence has also its number, from 1 (`alt`), and for a bridge premise the evidence has the step and the number of the premise, from 1 (`bridge`). A finding about the forms of a proposition is at the first unit that expresses the proposition, and a finding about a bridge premise is at the first word of the marker of its step. A form of a proposition that the map does not have has the finding of its name, and its lexical map has no finding about the units: no unit expresses such a proposition. A place of a template has its number as the decimal digits with no zero before them: `{01}` is no place.

A reading with no error is accepted. The response then has:

- `reading`: the record for the workspace (`schema/reading.json`), which the MCP server writes to `readings/<reader>/reading.json` of the version and does not return;
- `changed`, and `counts`: the numbers of chains, units and answers, the numbers of propositions, steps and attacks of the map, the numbers of the forms, of the bridge premises and of the reviews, and the facts that the map has a thesis and that the reading has a gist;
- `scope`: the paragraphs that the reading reads, which are those in which it has a unit or the answer to an obligation. A reader can read a part of a document, so the numbers and the open obligations are those of these paragraphs. A mention of a chain, and the words that an answer names, can be in another paragraph;
- `obligations`: for each kind with an obligation in these paragraphs, the number of obligations, of reasons for no answer (`na`) and of open obligations;
- `open` and `open_total`: the first 30 obligations of these paragraphs that the reading does not answer, in the order of the text, and their number. A reader sends a reading in more than one call, so an open obligation is no finding here;
- `findings`: the warnings about the reading, each with its id from the findings log. `OBL-UNKNOWN` is an answer to no obligation of the document: the id can be wrong, or a later syntax annotation removed the obligation;
- `stale`: the paragraphs of the stored reading whose text is another text now.

The record of a stored reading has, in the field `paras`, the SHA-256 of the text of each paragraph that the reading names: a paragraph with a unit, a mention or an answer, or with words that an answer names. A paragraph with another stamp is stale. `reading_put` removes the items of a stale paragraph before the merge: its units, the mentions of chains in it, the answers to its obligations, and each answer that names words of it. An item that names a removed item goes too: a unit in the context of a removed supposition, an answer that names a removed unit or chain, a chain whose mentions are all removed, and a gist whose thesis is removed. A step of the map goes if the answer to its marker is removed, or the unit of its context, and an attack goes with each of its two steps. A proposition is in no paragraph, so it stays. The obligations of the removed answers are then open again.

`report` and `doc_status` read the readings of a version. The findings of a reading are findings of tier T2, and each has its id and its decision from the findings log, as the findings of the style rules have:

| Check | Finding |
|---|---|
| `READ-COVER` | a sentence with no unit, or the head of a clause that is in no unit, in a paragraph that the reading reads |
| `OBL-OPEN` | an obligation with no answer, in a paragraph that the reading reads |
| `READ-INFER-NOSTEP` | an inference with no step, in a reading with a map: no step has the obligation as its marker |
| `OBL-UNKNOWN` | an answer to no obligation of the document (a warning) |

A reading in a file that a person changed can also have the findings that reject a reading in `reading_put`. If such a reading is not well-formed, it has the findings of the checks `READ-WF-*` only. The item of a finding in the Markdown report names the readers on whose layers the finding rests: `Readers: b1, s1.` An open obligation that only a syntax annotation raises rests on the annotation too.

The report has a line for the readings in its section "Checks" (`Tier T2: the readings of a1, b1.`), and a line for the paragraphs that are stale for a reading. Its section "Obligations" has the numbers of each reading for the paragraphs that it reads: `Reading of b1: p02. Obligations: 12; open: 10 (UNIT 2, REF 2, ...); reasons for no answer: 1 (REF 1 of 2).` Its section "Readers" has the record of each reader with a reading, and the name of each reader with syntax annotations only. The JSON form has the same data in the fields `readers` and `readings`.

`doc_status` gives the state of the reading of each reader for each paragraph with a word: `current` (the reading reads the paragraph and answers each obligation), `open` (an obligation has no answer), `stale` (the stored reading read another text of the paragraph) and `absent` (the reading has no unit and no answer there, which is no fault). The field `open_obligations` has the number of open obligations of each reading. The response has tier T2 if the version has a reading. The next call is `reading_put` while a paragraph is stale or open for a reading.

`doc_revise` takes the readings to the next version. A paragraph with another text, and a paragraph that the next version does not have, is stale for a reading: the record for the next version does not have its items, or an item that names one of them. The response names each reader and paragraph in the field `stale_readings`, and its text has the line `Stale readings: b1 for p02. The items for these paragraphs are removed: send them again with reading_put.` The reading of the version before stays as it is.

`reading_put` takes the last version of a document only. It reads a draft of 5,000 words with a reading of 345 units in less than 0.1 seconds.

### The map in Argdown syntax

`report` with the format `argdown` gives the argument map of each well-formed reading of the version as an Argdown document (argdown.org), for a review in another tool (the specification, section 13). The response has the document in the field `text`, and no finding. `Baroco/Report/Argdown.lean` writes it:

- The document starts with the heading `# Argument maps of <handle>`, and has a section `## Reader <name>` for each reading with a map, in the order of the names of the readers. A version with no map has the comment `// No reading of this version has an argument map.`
- A proposition is a statement with a title and its gloss: `[b1 P1]: Each event has some cause.` The title has the name of the reader, because a title names one statement in the whole document.
- The thesis is the statement with the tag `#thesis`.
- A step is an argument with a premise-conclusion structure: the premises with their numbers, an inference with the mode of the step (`deductive` or `defeasible`), and the conclusion. A step with no premise is an argument that supports its conclusion (`+>`).
- An attack is a relation below the step that attacks: `->` to the conclusion of a step that it rebuts, `->` to the premise that it undermines, and `_>` to a step that it undercuts.
- A gloss is on one line, and two slashes that follow each other get a space between them: in Argdown, `//` starts a comment.

The verdicts and the labels of the steps are not in the document: they are findings of the checks, and the document is the map as the reader gave it.

## Profiles

A text is coherent for a reader. A profile describes the reader that a check assumes: `profiles/` has `specialist.json`, `layperson.json` and `sceptic.json` (`schema/profile.json`).

```json
{"schema": "baroco/0.1", "name": "sceptic", "background": [],
 "accepts": ["background", "defined", "argued", "sourced"]}
```

- `background`: the technical terms that the reader knows, each as the key of a form. A text can use such a term with no definition. The owner writes these lists, so they are empty in the repository.
- `accepts`: the sorts of ground that count as support for a proposition. The sorts are `background` (the reader knows it), `defined` (the text defines it), `argued` (a step of the map with a premise concludes it), `sourced` (the text gives a source), `exemplified` (the text gives an example), `bare` (the author asserts it, and the text gives nothing more) and `supposed` (the text supposes it for the sake of an argument).
- A bare claim of the author is acceptable for a reader if the list has the sort `bare`. The profiles `specialist` and `layperson` accept each sort but `supposed`. The profile `sceptic` accepts only `background`, `defined`, `argued` and `sourced`.

`check`, `report`, `doc_status` and `reader_state` read a profile. The checks of the technical terms read its background terms, and each commitment of a response of `reader_state` says whether the profile accepts the sort of its ground.

## Reader state

A reader takes a text in from its first unit to its last one. `reader_state` gives the state of a reader after one unit of a reading: what the reader has at this place of the text, if the reader takes the text as the reading says (`Baroco/State/`). The request names the reader of the reading in `reader` and the unit in `at`, and it has the document of a profile in `profile`. The MCP server takes the name of a profile and reads its file in `profiles/`.

| Field of the state | Content |
|---|---|
| `defined` | the technical terms that the text has defined, each by its key: a term is defined from the unit that the reader names in the answer to its obligation of the kind `TERM` |
| `chains` | the chains that the text has introduced: a chain is in the state from the first unit that has one of its mentions |
| `commits` | the commitments: a holder takes a proposition to be so, or to be not so, on a ground |
| `path` | the suppositions that are open, the innermost first, each by its unit |
| `questions` | the real questions that the text has asked and not answered, each by its obligation |
| `promises` | the promises that the text has made and not kept, each by its obligation |
| `objections` | the objections with no reply of the author: the proposition that an objection is against, and the unit that states it |

The units are in the order of the text: by the paragraph, then by the first word, and a unit before a unit that it contains. What a unit does to the state:

- A unit commits its holder to each proposition that it expresses (the field `props` of the unit). A unit with the force `deny` commits its holder to the denial. A unit with the force `report` commits the reported holder, and the author too if the author endorses the view (`endorse: yes`); with `endorse: no`, it commits the author to the denial. The forces `question`, `direct`, `promise`, `recall`, `meta` and `aside` commit nobody.
- The ground of a commitment is the first of these that is the case: `supposed` (the unit supposes, or it is in the context of a supposition), `defined` (the unit defines or stipulates), `argued` (a step of the map with a premise concludes the proposition; the commitment names the first such step), `sourced` (the author endorses a reported view), `background` (the holder is `common`), `exemplified` (a connective has the relation `instance` from a unit to a unit of the proposition), and `bare` (the word of the holder). A step with no premise is a position and no argument, so it is no ground. A denial has the ground `supposed` or `bare`.
- The open suppositions at a unit are the supposition of its context, the supposition of the context of that unit, and so on. A unit with the force `suppose` opens one more. So a supposition ends at the first unit of an outer context.
- The unit of an obligation is the innermost unit that has its first word or, if no unit has this word, the first unit that starts after the word in the same paragraph. A real question is open from this unit to the unit that the answer names, and a promise is open from this unit to the unit that delivers it. With no such unit, they stay open. A rhetorical question, a promise that the text keeps in another place (`outside`), and an obligation with no answer are not in the state.
- A step whose conclusion a unit of another holder than the author expresses is a position of an opponent. An attack of such a step on a step of the author is an objection: it is against the conclusion of that step, or against the premise that an attack with `how: undermine` names. The author replies with a step that attacks the step of the objection, or with a unit that concedes its conclusion.

The response has the unit with its words (`at`, `para`, `span`, `quote`), the state after the unit in `state`, and what the unit changed: `added` has the items of the state that the state before the unit does not have, and `removed` has the items that the unit took away: the suppositions that ended before it, the questions that it answers, the promises that it keeps, and the objections that it replies to. Each commitment says in `accepted` whether the profile accepts the sort of its ground. The text has the same data, with the last 30 items of each list at most:

```
State after the unit u11 of the reading of b1: p02 [36, 43) "So the mind is not a machine" (assert, author).
Profile: sceptic (accepts: background, defined, argued, sourced).
Added by the unit: 1.
- commitment u11 author: N "The mind is not a machine." (argued by s4)
Removed by the unit: 3.
- question O:p02:QUEST:0 p02 [0, 6) "Is the mind a machine?"
- promise O:p02:PROM:13 p02 [13, 16) "I will argue": an argument that the critics are wrong
- objection to N "The mind is not a machine." from u7
Defined terms: 1.
- machine
...
```

The state is that of the part of the reading that is current for the text. A reading with a fault of its form has no state (`bad-reading`), and a unit that this part of the reading does not have is the rejection `unknown-unit`, which names the last unit of the reading: this unit gives the state at the end of the text. The subcommand gives no finding and writes nothing: the checks of the coherence of a text read the same states.

## Coherence checks

Tier T3 checks the coherence of a text for a reader with a profile. `check` runs the tier on the reading of one reader: the request names the reader in `reader` and the tiers in `tiers` (this build has `T3` and `T4`; see "Validity checks" for tier T4), and it has the document of a profile in `profile`. The MCP server takes the name of a profile, and it takes the profile `specialist` if the caller names none. The checks go through the units of the reading as a reader does, and they read the state of this reader at each place (`Baroco/State/`): `reader_state` shows this state.

| Check | Severity | The finding | Its words |
|---|---|---|---|
| `READ-TERM-UNDEF` | error | the text uses a technical term, no unit defines it, and the profile does not have it in its background | the first use of the term |
| `READ-TERM-LATE` | warn | the text uses a technical term that the profile does not have in its background, and a unit defines the term after this use | the first use of the term |
| `READ-TERM-CIRC` | error | definitions form a circle: the definition of each term uses another term of the circle | the first of these definitions |
| `READ-TERM-REDEF` | warn | a unit defines a term again, and its definition is not that of the first unit that defines the term | the second definition |
| `READ-REF-NONE` | error | a word refers to a chain, and the chain has no mention before the word; a cataphoric reference needs a mention after the word | the word |
| `READ-PROM-UNPAID` | warn | the text makes a promise, and no unit delivers it; a promise that the text keeps in another place (`outside`) is no fault | the words of the promise |
| `READ-BACK-MISSING` | error | the text points back, and the reader found nothing that the words point at | the words of the back reference |
| `READ-QUEST-OPEN` | warn | the text asks a real question, and no unit answers it | the question |
| `READ-CLAIM-BARE` | warn for the thesis and for a premise of a step; note for each other claim | the author asserts a proposition and gives no ground for it, and the profile does not accept a claim on the word of the author | the first unit that asserts it |
| `READ-THESIS-NONE` | warn | the reader gave a gist or a map, and neither names a thesis | the document as a whole |
| `READ-ORPHAN` | note | a claim of the author with no ground is in no step of the map, and it is not the thesis | the first unit that asserts it |
| `READ-INFER-UNMARKED` | note | a step with a premise has no marker: no connective of the text signals the inference | the unit that draws the conclusion of the step |
| `READ-MARK-NOINFER` | warn | the reader takes a connective as the sign of an inference, and finds no premise of it | the connective |
| `READ-PREM-LATE` | note | the text states a premise of a step for the first time after the sentence that draws the conclusion of the step | the first unit of the premise |
| `READ-SUPP-OPEN` | warn | no step outside a supposition draws a conclusion from what the text has inside it, or the supposition is open at the end of the text | the unit of the supposition |
| `READ-SUPP-LEAK` | error | the author asserts outside a supposition, and after it, a proposition that the text has only inside the supposition | the first unit that asserts it |
| `READ-OBJ-OPEN` | warn | a step of an opponent attacks a step of the author, and the author gives no reply: no attack on the step of the objection, and no concession of its point | the unit that states the objection |
| `READ-ATTR-UNCLEAR` | warn | a unit gives the view of another holder, and the reader cannot tell if the author holds this view (`endorse: unclear`) | the unit |
| `READ-COMMIT-CLASH` | error | the author is committed to a proposition and to its denial, each outside a supposition; or the logic refutes the commitments of the author that have a form: no situation makes each of them true | the later one of the two units; for the forms, the last unit that makes one of the commitments |
| `READ-BACKGROUND` | note | no fault: the background terms of the profile that the text needs. Without such a term in the profile, the checks give a finding more | the document as a whole |
| `ARG-SHAPE` | warn | the form of a step is not correct: a premise has no slot of the scheme of the step, a premise has a slot that the scheme does not have, or the step has more than six premises | the unit that draws the conclusion of the step |
| `ARG-SLOT-OPEN` | warn | a step of the author has a scheme, and no premise fills a slot that the scheme needs: the argument needs a premise that the text does not state | the unit that draws the conclusion of the step |
| `ARG-CQ` | warn | the reader raises a critical question of the scheme of a step of the author, and the text leaves it open | the unit that draws the conclusion of the step |
| `ARG-THIN` | warn | a step of the author has thin support: it goes from one example or from two examples to a general claim, or the text only promises to show one of its premises | the unit that draws the conclusion of the step |
| `ARG-BARE` | note | an argument of the author rests on the word of the author only: no premise under its last step has a source, an example or a definition, and none is an example, common knowledge or a supposition | the unit that draws the conclusion of the last step of the argument |
| `ARG-STRICT-UNPROVED` | note | the text presents a step as necessary, the step has no certificate of its validity, and an attack on its conclusion or on its inference has an effect on it | the unit that draws the conclusion of the step |
| `ARG-THESIS-OUT` | error if the thesis is out; warn if it is undecided, or if only the critical questions of the reader take it out | the text does not establish its thesis for the reader of the profile | the first unit of the author that expresses the thesis |

- The checks of the references and of the pointers read the first answer to each obligation of the kinds `REF`, `PROM`, `BACK` and `QUEST`. A mention is before a word if it starts before the word in the order of the text: the word of a reference is a mention of its own chain, and this mention does not count. The specification also names a check `READ-REF-RIVAL` for a reference with a live rival. This build has no finding with this id: an answer with a live alternative has the finding `DIFF-REF` of tier T2, at the same word and for the same reader, and one fact has one finding.
- The checks of the claims read the commitments of the author at the end of the text (`reader_state` shows them). A claim is a proposition that a unit of the author with the force `assert` expresses in no supposition. It has no ground if each commitment of the author to it rests on the word of the author or on a supposition: a definition, an argument, a source, an example and what people in general hold are grounds. The thesis is the thesis of the map, and each proposition of the thesis unit of the gist. A reading with no gist and no map says nothing about the thesis, and it has no finding of `READ-THESIS-NONE`.
- The checks of the inferences read the steps of the map. A step draws its conclusion at one unit: the conclusion unit of the answer to its marker or, for a step with no marker, the last unit that expresses its conclusion. So a thesis at the start of a text that the last sentence gives again has its premises in time. A premise in the sentence of the conclusion is in time too: `C, because P` is one move of a text. A premise that no unit expresses is not in the text, and it is not late. A step with no premise is a position: it needs no marker.
- The checks of the suppositions read the contexts of the units and of the steps. A proposition is inside a supposition if the unit of the supposition expresses it, if a unit in its context expresses it, or if a step in its context concludes it; a context in the context of a supposition is inside the supposition too. The text uses a supposition when a step outside it has one of these propositions as a premise: the step draws the conditional that the supposition supports, or the denial of the supposition. A reading that gives no proposition to the units of a supposition says nothing of what the supposition supports, and such a supposition is open only at the end of the text. A proposition that a step with a premise concludes outside the supposition has a ground there, and so has a proposition with an example: the author can assert it outside.
- The checks of the dialectic read the state of the reader at the end of the text: the objections with no reply, and the commitments of the author. A commitment under a supposition is no commitment outright, so to suppose a proposition and then to deny it is no clash. The author denies a proposition with a unit of the force `deny`, and with a reported view that the author rejects (`endorse: no`). `READ-COMMIT-CLASH` reads the forms of the commitments too: tier T4 runs step 2 of the verdict procedure on the forms of the propositions that the author asserts or denies outside a supposition (`Baroco/Validity/Commit.lean`), and the check has one finding if no situation makes each of them true. A reading with a proposition and its denial has the finding of the two units only. The state of a reader after a unit is the same for each profile, so the frame of a trace (`Baroco.State.Frame`) has no profile: the walk of a reader has it. The specification gives `READ-ATTR-UNCLEAR` a second case, an extent that readers contest: this case is the finding `DIFF-ATTR` of tier T2.
- The background probe (`Baroco/State/Probe.lean`) takes one background term out of the profile, runs the checks again, and looks for a finding that was not there. It does this for each background term that the document uses. The finding lists the terms that the text needs, in the order of their first uses: an author reads it to see what the text asks of its reader, and the owner reads it to write the background list of a profile. `mcp/tests/test_acceptance_coherence.py` holds the condition of milestone M4 for the probe: it lists the technical terms of a fixture exactly.
- The checks of the schemes read the steps with a scheme (`Baroco/State/Schemes.lean`). `ARG-SLOT-OPEN` is for the steps of the author: a step whose conclusion only a unit of another holder expresses is a position of an opponent, and an open slot of it is no fault of the text. A step with no scheme has no check of its slots.
- The checks of the support of the steps (`Baroco/State/Labels.lean`) read the steps of the author with a premise that the text presents as defeasible. A step that the text presents as necessary is as good as its premises: the checks of the claims read its premises, and the logic reads its form. A leaf under a step is a proposition that the step rests on and that no step argues for. A leaf is the word of the author if only the author holds it, each time on the ground `bare`, or if no unit expresses it; a supposition, a view of another holder and a leaf that a unit gives as an example (the force `exemplify`) are no word of the author. `ARG-BARE` is for the last step of an argument: a step whose conclusion is no premise of another step that rests on this word only. `ARG-THIN` reads the premises with the slot `case` of a step with the scheme `example`, and the premises that only units with the force `promise` express. The source of the port also takes a step on the word of the author as a step with thin support: here such a step has the note `ARG-BARE` and no second finding.
- The labels of the steps (`Baroco/Arg/Attack.lean`, `Baroco/Arg/Label.lean`) are the grounded labelling of Dung (1995) in the form of Caminada (2006), a port from StoryLangLib after ASPIC+. A step is `in` if each step that attacks it is `out`, and if each of its premises that the map argues for has an argument that is `in`. It is `out` if a step that attacks it is `in`, or if each argument for one of its premises is `out`. Each other step is `undecided`: two steps that attack each other, and the steps of a circle. The source builds a step on the first step that concludes one of its premises; here a premise with two arguments stands while one of them stands. The first labelling has the attacks of the map. The second one has an attacker with no attacker for each critical question that the reader raises. The labels are in the response and are no findings.
- The check of the thesis (`Baroco/State/Status.lean`) reads the status of the propositions of the map (`Baroco/Arg/Status.lean`, the second change of the specification, section 11.2). A proposition with no argument is established if the profile accepts a ground of a commitment to it of the author or of people in general. A proposition with an argument is established only if a step that argues for it is `in` and each premise of that step is established; the established propositions are the smallest such set, so a circle establishes nothing. The specification does not say what a supposition does to the status. Here a proposition with no argument that the text has inside a supposition holds for the steps that use it: a step under the supposition draws from it, and a step outside it with a premise from inside it draws the conclusion of the supposition. A supposition is no ground for the thesis itself, and a step in the context of a supposition does not establish the thesis.
- `ARG-THESIS-OUT` has three results, in the field `status` of its evidence. `out`, an error: the thesis is not established, and it is not established if each undecided step is taken as `in`. `undecided`, a warning: it is established then, so the attacks of the map do not decide. `questioned`, a warning: the thesis is established under the attacks of the map, and not with the critical questions of the reader. The message has one reason. For the result `out`, it is a reason that no undecided step can change. The specification gives the finding one severity, the error of its worked example, where a step is out.
- `ARG-STRICT-UNPROVED` (`Baroco/State/Labels.lean`) is the first change of the specification, section 11.2: a step that the text presents as necessary is strict only with a certificate of its validity, and without one the labelling takes it as defeasible. The finding is for a step where this has an effect: an attack of the map rebuts or undercuts the step, or the reader raises a critical question that brings such an attack. A step with no such attack has the same label with a certificate and without one, so it has no finding; the worked example of the specification has none for its two steps. The verdicts of the logic are an input of the walk of a reader (`Baroco.State.Walk.verdicts`): they are those of tier T4 for the forms of the reading. A step with a verdict has no finding: a valid step is strict, and a step that is not valid has the findings of the logic.
- A step is strict if the text presents it as necessary and it has a certificate of its validity: an attack that rebuts or undercuts has no effect on such a step, and a step that the logic refutes is `out` from the start (the specification, section 11.2). The verdicts are those of tier T4 (`Baroco.Validity.Known.verdicts`): a step with the verdict `valid` has a certificate, and a step with a countermodel is refuted. A step with no verdict is defeasible for the attacks: a proposition of the step has no form, or the proof file of the step has no run. The subcommands `check`, `report` and `doc_status` compute the verdicts for the labelling with the runs of proof files in the field `proofs` of the request, also if the request does not ask for the findings of tier T4. So a finding of tier T3 is the same in each of them. A message of `ARG-THESIS-OUT` says if a step is `out` because it is not valid.
- The checks of the terms read the answers to the obligations of the kind `TERM`. The first two checks read the first use of each term that has an answer. A term is defined at a use if the state of the reader at the words of the use has the term: a unit that defines a term in the sentence of its first use is in time.
- A definition uses a term if the words of its unit have the term. The term that the unit defines does not count, and a term with no definition in the text does not count.
- The definition of a unit is its gloss: the glosses of the propositions that the unit expresses, or its words if it expresses no proposition of the map. Two units can define one term only if the lexicon gives senses to the term: each use of such a term has an obligation.
- An obligation with no answer blocks the tier for its paragraph (the specification, section 8.3). The response names each such paragraph in `blocked`, with the number of its open obligations, and it has no finding at the words of such a paragraph. The states of the reader are those of the whole reading.
- A finding rests on the reading. It rests on a syntax annotation too if the check read what only the annotation gives: an obligation that the document with no annotation does not raise, or the lemmas of the words of a definition.
- A finding has its repairs from one table (`Baroco/State/Repairs.lean`): each finding of a check has the same repairs. The record of a finding has them, an item of the report ends with them, and the text of `check` gives the repairs of each check that has a listed finding, after the lines of the findings. A finding also has an id of the findings log, and the flag for the independence of its readers: two fresh readers whose readings give one finding at the same words corroborate each other. The profile is not in the key of a finding, so a decision about a finding stays when the profile changes.

The response has the fields `reader`, `profile`, `tiers`, `checks` (the checks of the tiers, so that a response with no finding says what it covers), `scope` (the paragraphs that the reading reads), `blocked`, `steps` (each step of the map with its label under the attacks of the map in `label`, and its label with the critical questions of the reader in `with_questions`), the first 30 findings in `findings`, their number in `findings_total`, and the new records of the findings log in `append`.

```
Checks of tier T3 on the reading of b1, for the profile sceptic.
The reading has units or answers for each paragraph.
Not checked: p02 (1 open obligation). Give each answer with reading_put, and call check again.
Checks: READ-TERM-UNDEF, READ-TERM-LATE, READ-TERM-CIRC, READ-TERM-REDEF, ...
Found: 2 findings.
F-0001 READ-TERM-CIRC error p01 [0, 7) "A cause is what produces an effect": The definitions of the terms "cause" and "effect" form a circle: the definition of each term uses another term of the circle. Readers: b1.
F-0002 READ-TERM-LATE warn p01 [6, 7) "effect": The text uses the term "effect" here, and it defines the term later, in the unit d2: p01 [8, 15) "An effect is what a cause produces". Readers: b1.
Repairs:
- READ-TERM-LATE: Move the definition before the first use of the term. Say at the first use that the definition comes later.
- READ-TERM-CIRC: Define one of the terms with words that the reader knows before the definition.
```

The text of a response for a reading with a map has a line for the labels of the steps, which names each step that is not `in`. A step that the logic refutes is `out` from the start, in the two labellings, and the line names it: `A step that is not valid is out: s1.` The labelling reads the verdicts of tier T4 for the forms of the reading (see "Validity checks"), also in a response of tier T3 only.

```
Steps: 3. Under the attacks of the map: s1 out; each other step is in. With the critical questions that the reader raises: o1 out; each other step is in.
```

Each check has two golden cases with a finding at least, and two with none (`mcp/tests/test_coherence_fixtures.py`). Four golden cases read each line of the tables of the schemes: a step with a premise for each slot, and a step with no premise that raises each critical question, for each scheme.

A reading with a fault of its form has no part in the tier (`bad-reading`).

`report` and `doc_status` take the document of a profile in the optional field `profile`. With a profile, the report has the findings of the tier for each well-formed reading of the version, and the status counts them in the tier `T3`. The section "Checks" of the report names the profile and the readings, and the paragraphs that an open obligation blocks:

```
- Tier T3: the profile specialist; the readings of b1.
- Paragraphs that tier T3 does not read: b1 for p02 (1 open obligation). An obligation with no answer blocks the tier for its paragraph.
```

The JSON form has them in the field `coherence`. Without a profile, the report has the line `Tier T3: not run. The request has no profile.`, and the field `coherence` is `null`. The MCP server gives each of the two tools a profile: the profile that the caller names, or `specialist`. The checks of each call compute the findings again, so a report for another profile has the findings of that profile.

## Validity checks

Tier T4 checks the validity of the steps that the text presents as necessary: the steps of the argument map with the mode `deductive`. `check` runs the tier on the reading of one reader if the request names `T4` in `tiers` (`Baroco/Validity/`). The tier reads the forms of the propositions (see "Readings"): the premises of a step are the forms of its premises, and its conclusion is the form of its conclusion. A step that the text presents as probable (`defeasible`) has no verdict.

The verdict procedure is that of the specification, section 11.6, steps 2 and 3 (`Baroco/Logic/Verdict.lean`):

1. The consistency of the premises. A search looks for a finite model of the premises: with one thing, with two things, and so on to four things. A model shows that the premises are consistent. With no model, the truth table of propositional reasoning, and then a proof that Lean checks, can show that the premises are inconsistent. The step is then valid for a trivial reason.
2. The truth table. Each part of a form that is no connective is a letter. If no row of the table has true premises and a false conclusion, the step is valid.
3. The countermodel. The search looks for a finite model in which each premise is true and the conclusion is false. With such a model, the step is not valid.
4. The proof. The executable writes a Lean file that states the step with literals for its forms, and that proves it with the tactic set `baroco_fo`. If Lean accepts the file, with the axioms `propext`, `Classical.choice` and `Quot.sound` only, the step is valid.
5. If not, the step has no verdict.

The search has a budget of 20,000 values of ground atoms, and no limit of time: a run gives the same result on each machine.

For a valid step, the tier asks three more questions (step 4 of the specification):

- Does the conclusion repeat a premise? A premise is the conclusion, or it has the form of the conclusion. A form has no names of bound variables, so two texts that differ only in these names have one form. Such a step is valid, and it gives no new support (`LOG-CIRCULAR`).
- Does the conclusion need each premise? For each premise, the truth table says if the other premises entail the conclusion. If not, the search looks for a countermodel of the step with no such premise: with a countermodel, the conclusion needs the premise. With none, a proof file says if the other premises entail the conclusion (`LOG-IDLE`). The specification reads the truth table and the proof only, "with a short budget". The search comes between them here, so the server runs Lean only for a premise with no countermodel, and such a run has the budget of each other run. A step whose conclusion repeats a premise has no such answer, and a step with premises that are inconsistent has none.
- Do valid steps form a circle? Each step of a circle has a premise that another step of the circle concludes (`Baroco/Circle.lean`). A circle has one finding (`LOG-CIRCULAR`).

The field `steps` of a request names the steps whose proof files the response asks for: the server then runs only the proofs of these steps (the argument `steps` of the tool `check`). The verdicts and the findings of a response do not depend on this field: a step with a proof file that the response does not ask for stays `unknown` with the stage `pending`. A response for such a request has a line more: `Proof files of the step s3 with no run: 2. The response asks for these files only.` An id that is no id of a step that the text presents as necessary is the rejection `unknown-step`. A step thus waits for three rounds of proof files at most: the proof that its premises are inconsistent, its own proof, and the proofs about its premises.

The tier reads the live alternatives of the forms too (step 6 of the specification). For each live alternative of the form of a proposition of a step, it gives the step to the verdict procedure with this alternative, and with the first form of each other proposition. If the step is not valid with its first forms and valid with the alternative, or valid with its first forms and not valid with the alternative, the reading of one sentence decides the matter (`LOG-ALT`). A step with premises that are inconsistent, and a step with no verdict, give no such finding. An alternative that makes the step valid has the answers of step 4 for its forms: a finding of `LOG-IDLE` or of `LOG-CIRCULAR` then starts with `On the reading that makes the step s1 valid (the alternative 1 of P1)`. A remote alternative is not read.

For a step that is not valid, the tier looks for one word with two symbols (step 7 of the specification). It reads the lexical maps of the propositions of the step: the entries of the field `lex`, which link a symbol to the words that express it. Two symbols of the forms of the step are a pair if they have one lemma in two places of the text, and if the two are predicates with one number of arguments, or constants. One word with two symbols is no pair. The lemma of a word is from the syntax annotation in force for its paragraph, and only a word of an open class is read there: an adjective, an adverb, an interjection, a noun, a proper noun or a verb. In a paragraph with no annotation, the lemma is the form of the word in lower case, and each word with a letter or a digit is read: the words `cause` and `caused` are then two words. For each pair, the tier puts the first symbol in each place of the second one, and gives the step to the verdict procedure. If the step is then valid, with premises that are not inconsistent, it works only if the word means one thing in the two places, and the reading says that it does not (`LOG-EQUIVOC`). The finding rests on the reader of the syntax annotation too, if an annotation gave the lemma.

The executable starts no process. A response of the tier has the proof files that its verdicts wait for in the field `prove`: for each file, its id (the SHA-256 of its text) and its text. A request has the runs of proof files that the server has in the field `proofs`: for the id of a file, the record of its run, such as `{"elaborated": true, "axioms": ["propext"], "stopped": false}` (`Baroco/Wire/Proofs.lean`). A step that waits for a proof has the verdict `unknown` with the stage `pending`. The procedure asks for one file at a time for a step: first for the proof that the premises are inconsistent, if the search found no model of them, and then for the proof of the step.

The MCP server runs the proof files of a `check` with the tier T4 (`mcp/baroco_mcp/prover.py`). For each file of the field `prove`, it runs `lake env lean` on the file in this repository, one run at a time, and it stops a run that uses its time: 20 seconds, or the number of seconds of the argument `budget` of the tool (600 at most). It keeps the record of the run and the proof file with the document, and it asks the executable again with the runs, until no verdict waits for a file. A step waits for three rounds of files at most; the server stops after four. The result of the tool has no field `prove`.

- A later check reads the stored runs: the server runs Lean one time for a proof file. The id of a file is the SHA-256 of its text, so a run is good for each version of the document in which a step has the same forms.
- A run has the version of the server that made it. The tactic set can change from one version to the next, so a server reads only the runs of its own version.
- A run that used its time is no run for a check with a larger budget: this check runs the file again.
- If the command `lake` cannot start, the server runs no proof file. A step that needs a proof then has the verdict `unknown` with the stage `pending`, and each other step has its verdict.
- Only a check with the tier T4 runs proof files.

| Check | Severity | The finding | Its words |
|---|---|---|---|
| `LOG-INCONSISTENT` | error | the premises of a step are inconsistent: the truth table or a proof shows that no situation makes each of them true. The step is valid for a trivial reason, and it gives no support to its conclusion | the marker of the step |
| `LOG-IDLE` | note | the conclusion of a valid step does not need one of its premises: the other premises of the step entail the conclusion | the marker of the step |
| `LOG-CIRCULAR` | note | the conclusion of a valid step is one of its premises, or it has the form of one of its premises; or valid steps form a circle, in which each step has a premise that another step of the circle concludes | the last unit that expresses the conclusion of the step, or of the first step of the circle |
| `LOG-GAP` | error | a step is not valid: in one situation, each premise is true and the conclusion is false. The message has this situation in words: its things, and each atomic fact | the marker of the step |
| `LOG-ALT` | warn | a live alternative of the form of a proposition changes the verdict of a step: with it, a step that is not valid is valid, or a valid step is not valid | the first unit that expresses the proposition |
| `LOG-EQUIVOC` | warn | a step that is not valid is valid with one symbol for two symbols that the reading gives to one word in two places: the step works only if the word means one thing in the two places | the later of the two places of the word |
| `LOG-DRIFT` | warn | two units are held to say one thing, and with the forms of the reading the second unit says more, says less, or says another thing | the second unit |
| `LOG-ROUNDTRIP` | warn | a reader who did not write a form says that the form says more than its words, less, or another thing (the round-trip review) | the first unit that expresses the proposition |
| `LOG-UNKNOWN` | note | a step that the text presents as necessary has no verdict. The message and the field `stage` of the evidence say why: a proposition of the step has no form (`unformalised`), the step has a modal operator, and a form of the step has a term, an equality or a quantifier (`unsupported`), the proof file of the step has no run (`pending`), or the search found no countermodel and the run gave no proof (`budget`) | the marker of the step |

A finding of the tier is at the words of the marker of its step: the connective that signals the step. A step with no marker has its findings at the last unit that expresses its conclusion. A finding of `LOG-CIRCULAR` is about what the conclusion says: it is at the last unit that expresses the conclusion, and at the marker only if the conclusion has no unit. An obligation with no answer blocks the tier for its paragraph, as it blocks tier T3: the response has no finding at the words of such a paragraph, and it has the verdict of each step. Each check has its repairs in one table (`Baroco/Validity/Check.lean`).

The record of a step in the field `steps` has its verdict (`valid`, `invalid` or `unknown`), the certificate of the verdict (`table`, `script`, `trivial` for premises that are inconsistent, or `model` for a countermodel) or the stage at which the procedure stopped, the consistency of its premises (`consistent`, `inconsistent` or `unknown`), the premises that its conclusion does not need (`idle`, for a step with the certificate `table` or `script`), the verdict of the step with each live alternative of its forms (`alternatives`: the proposition, the number of the alternative from 1, and the verdict with its certificate or its stage), the frame conditions that the verdict of a modal step assumes (`frames`: the condition of each modality of its forms, for the name of the modality), and the liberties of the forms of its propositions: the simplifications that the verdict rests on. The line of the verdicts names each alternative that changes a verdict: `s1 invalid (countermodel with 2 things; valid with the alternative 1 of P1)`. The record of a step that is not valid has, for each pair of symbols with one word, the verdict of the step with one symbol for the two (`identified`: the two symbols, the lemma of the word, and the verdict with its certificate or its stage). The text has a line with the verdicts:

```
Checks of tier T4 on the reading of b1, for the profile sceptic.
The reading has units or answers for each paragraph.
Steps: 2. Under the attacks of the map: s1 out, s2 out. With the critical questions that the reader raises: the same labels. A step that is not valid is out: s1.
Verdicts: s1 invalid (countermodel with 2 things; valid with the alternative 1 of P1), s2 unknown (proof not run).
Commitments of the author: 4 with a form; consistent (model with 1 thing).
Proof files with no run: 1.
Forms in words: 4.
- P1, p01 [0, 5) "Every event has a cause": for each thing x: if x is an event, then (for some thing y: y caused x).
- C1, p01 [7, 14) "there is something that caused every event": for some thing x: for each thing y: if y is an event, then x caused y.
- P2, p01 [15, 26) "If something caused every event, it existed before anything else": for each thing x: if (for each thing y: if y is an event, then x caused y), then (for each thing y: if y is not x, then x existed before y).
- C2, p01 [28, 33) "something existed before anything else": for some thing x: for each thing y: if y is not x, then x existed before y.
Checks: LOG-INCONSISTENT, LOG-IDLE, LOG-CIRCULAR, LOG-GAP, LOG-ALT, LOG-EQUIVOC, LOG-DRIFT, LOG-ROUNDTRIP, LOG-UNKNOWN.
Found: 4 findings.
F-0001 LOG-ALT warn p01 [0, 5) "Every event has a cause": The step s1 is valid if P1 "Each event has some cause." is read as its alternative 1: "for some thing x: for each thing y: if y is an event, then x caused y". The reader gave this alternative as live. Readers: b1.
F-0002 LOG-GAP error p01 [6, 7) "So": The conclusion C1 "One thing caused each event." of the step s1 does not follow from its premise P1 "Each event has some cause.": in one situation, the premise is true and the conclusion is false. The situation has 2 things: a and b. a caused a. b caused b. a is an event. b is an event. Each other atomic statement is false. Readers: b1.
F-0003 LOG-CIRCULAR note p01 [7, 14) "there is something that caused every event": On the reading that makes the step s1 valid (the alternative 1 of P1), the conclusion C1 says what its premise P1 says: the two have one form. The step is then valid, and it gives no new support to its conclusion. Readers: b1.
F-0004 LOG-UNKNOWN note p01 [27, 28) "Therefore": The step s2 has no verdict: the truth table does not show that the step is valid, no model with 4 things or less is a countermodel, and Lean did not run the proof of the step. Readers: b1.
Repairs:
- LOG-CIRCULAR: Give a reason for the conclusion that does not rest on the conclusion. If the sentence only says a premise again, do not present it as a conclusion.
- LOG-GAP: State the premise that the step needs, and give a reason for it. Remove the sign of the inference, and give another reason for the conclusion. If a form does not say what its sentence says, correct the form with reading_put.
- LOG-ALT: Say in the text which of the two things the sentence means. If the sentence cannot have the other form, give the alternative the status remote with reading_put.
- LOG-UNKNOWN: If a proposition of the step has no form, give its form with reading_put. If the step is too large for the checks, state the steps between its premises and its conclusion. If the text does not present the conclusion as necessary, give the step the mode defeasible.
```

With the run of the proof file of the second step, this step is valid, and the line is `Verdicts: s1 invalid (countermodel with 2 things), s2 valid (proof that Lean checked).`

A finding of `LOG-GAP` has the countermodel of its step in words (`Baroco/Logic/Say.lean`; the specification, section 11.8). The text names the things of the situation (`a`, `b`, and so on), gives the thing of each constant, and gives each atomic fact with the template of its predicate, in the order of the predicates of the signature. The facts of a predicate are in the order of their things, so the text does not show the order in which the search found the model. The evidence of the finding has the premises of the step (`props`), the verdict (`verdict`), the same text (`countermodel`), and the liberties of the forms of the step (`liberties`): the simplifications that the verdict rests on. The specification gives a finding the ids of related findings (`related`): this build has no such field.

A step with a modal operator is a modal step. The tier reads it for Kripke models: a situation has possible worlds, a letter is true or false in each world, and each modality has a relation that says which worlds are possible from a world. `box` says that its part is true in each possible world, and `dia` says that its part is true in one possible world at least. The frame condition of a modality is an assumption of each verdict about a step with this modality:

| Condition | What it assumes |
|---|---|
| `K` | nothing |
| `T` | what is necessary is so |
| `S4` | `T`, and what is necessary is necessary of necessity |
| `S5` | `S4`, and what is possible is necessary to be possible |
| `KD45` | what is necessary is possible, what is necessary is necessary of necessity, and what is possible is necessary to be possible. What is necessary can be false |

The record of a modal step has the conditions of its modalities in the field `frames`, and the line of the verdicts has them: `s1 valid (proof that Lean checked; know as S5)`. The countermodel of a modal step is a Kripke model with four worlds at most. The message of `LOG-GAP` names its worlds (`w1`, `w2`, and so on), the world of the step, the letters that are true in each world, and the worlds that are possible from each world for each modality. The messages of `LOG-GAP` and of `LOG-INCONSISTENT` have the frame conditions too: `The verdict assumes the frame condition S5 for the modality know.` With another frame condition, the verdict can be another one: give the condition that the sense of the words has.

This build reads modal steps with letters only: a letter is a predicate with no argument. A step with a modal operator and with a term, an equality or a quantifier in one of its forms has the verdict `unknown`, with the stage `unsupported`. The tier reads the commitments of the author and the pairs of units that are held to say one thing in the same way. If their forms have a modal operator and letters only, the answer is about Kripke models, and it has the frame conditions that it assumes: in the field `frames` of the commitments and of a pair, in the line of the commitments, and in the messages of `LOG-DRIFT` and of `READ-COMMIT-CLASH`. With a modal operator and with a term, an equality or a quantifier in one of these forms, there is no answer. In a certificate, a modal step has a theorem for its frame conditions and a theorem for its verdict. The theorem of the verdict states the modal entailment for these conditions.

The tier gives a modal step to the verdict procedure as a step of first-order logic (`Baroco/Logic/Modal.lean`; the specification, section 11.9): a world is a thing, a letter is a predicate of a world, the relation of a modality is a predicate of two worlds, and the frame conditions of the modalities of the step are premises. Each form of the step is about the world of one constant, and a connective that is in no modal operator stays a connective of the first-order form. So the truth table shows a modal step that is valid by its connectives alone: a modal operator with its part is a letter of the table. So the truth table, the search for a finite model and the tactic set do the work, and the proof file of a modal step states this first-order step. Two theorems of the library say that the translation is correct: a proof of the first-order step is a proof of the modal step for its frame conditions (`modalEntails_of_entails`), and a finite countermodel of the first-order step refutes the modal step (`countermodel_refutes_modal`).

A finding of `LOG-GAP` says too what each bridge premise of the reading does to the gap (step 5 of the specification). The tier gives the step with the bridge premise as one more premise to the verdict procedure. The message has a sentence for each bridge premise, with the premise in controlled English (`Logic.say`): the premise closes the gap (the step is then valid, and its premises are not inconsistent), it closes the gap for a trivial reason, it is inconsistent with the premises of the step, it does not close the gap, or the checks do not know. A bridge premise closes each gap for a trivial reason if it is the conclusion of the step, or the conditional from the premises of the step to its conclusion: it is the step itself as a premise, and the tier asks nothing more about it. The evidence has the texts of the bridge premises that close the gap (`bridges`) and of those that close it for a trivial reason (`trivial`). A step with a bridge premise that needs a proof waits for the proof file of the step with this premise.

The labels of the steps read the verdicts (the first change of the specification, section 11.2): a valid step that the text presents as necessary is strict, and a step that is not valid is `out` before the labelling starts. The worked example then has the finding `ARG-THESIS-OUT` of appendix C: its thesis rests on the conclusion of the first step, and this step is not valid. The MCP server gives the runs of proof files of the document to `report` and to `doc_status` too. Only `check` with the tier T4 runs a proof file.

The line `Commitments of the author` and the field `commitments` say what the tier knows of the commitments of the author (the specification, section 11.7): the propositions with a form that the text asserts (`props`) or denies (`denied`) outside a supposition, and the consistency of their forms. The tier runs step 2 of the verdict procedure on these forms: a model shows that they are `consistent`, and the truth table or a proof that Lean checked shows that they are `inconsistent` (`by`). With no answer, the consistency is `unknown`, with the stage at which the procedure stopped. If the commitments are inconsistent, the check `READ-COMMIT-CLASH` of tier T3 has a finding at the last unit that makes one of them. The tier can ask for one proof file more: the file that says that the commitments are inconsistent.

The tier tests the units that are held to say one thing (`LOG-DRIFT`, the specification, section 11.7): a thesis in the introduction and in the conclusion, or a sentence that says an earlier sentence again. Two units of the reading are a pair if the reading joins them with the relation `restatement` (the answer to a connective), or if another reader gives one proposition to the units at the two places. The content of a unit is the forms of its propositions. The tier gives the two directions to the verdict procedure: the first unit entails the second one, and the second one entails the first one. If one direction fails, the second unit says more (`stronger`) or says less (`weaker`); if the two fail, the units say two things (`unrelated`). The finding is at the second unit, with a situation for each direction that fails, and it rests on the reading of each reader who gives the two units one proposition. The line `Restatements` and the field `restated` have each pair with its relation: `same` and `unknown` give no finding. A pair of units with the same propositions has no test, and a unit with a proposition that has no form has none.

`report` and `doc_status` have the findings of tier T4 for each well-formed reading with forms, with the runs of proof files of the document (the field `proofs` of a request). The two tools run no proof file: a step that waits for a proof has the finding `LOG-UNKNOWN` with the stage `pending`. The section of the checks of the report says what the tier knows of each such reading, in the lines of a response of `check`, and it names the paragraphs that an open obligation blocks:

```
- Tier T4: the readings of b1.
- Tier T4, the reading of b1. Verdicts: s1 invalid (countermodel with 2 things; valid with the alternative 1 of P1), s2 unknown (proof not run). Commitments of the author: 4 with a form; consistent (model with 1 thing). Proof files with no run: 1.
- Tier T4 waits for the run of a proof file. Call check with the tier T4 for the reader: the server then runs Lean.
```

The JSON form has the field `validity`: for each such reading, the record of each step, the commitments, the pairs of units that are held to say one thing, the blocked paragraphs, and the number of the proof files with no run (`awaited`). With no reading with forms, the report has the line `Tier T4: not run. No well-formed reading has forms.` `doc_status` counts the findings of the tier (`Tier T4: 3 findings, 3 open.`), and its next call is `check` if a proof file of a reading has no run.

A response of tier T4 has each form of the reading in words (the lines `Forms in words` and the field `renderings`): the proposition, its form in controlled English, and the units that express it with their text. The words come from the form and from the templates of the signature (`Baroco.Logic.say`), and the gloss of the proposition takes no part: a gloss cannot hide what the form says. This is the first part of the round-trip review of the specification, section 11.8: a reader who did not write the forms compares the words of each unit with the rendering of its proposition. The second part is the answers of this reader. The reader gives them in the section `reviews` of a reading of its own, with `reading_put`: for the name of the reader who wrote a form and the id of the proposition, the form in words as the response of `check` gave it (`say`), the answer (`same`, `more`, `less` or `different`), and a note. A review is current if its words are the words of the form that the proposition has: a review of an earlier form gives no finding, and the response names it (the line `Reviews of another form`, the field `stale_reviews`). Each current review with an answer other than `same` is a finding of `LOG-ROUNDTRIP`, at the first unit that expresses the proposition. It rests on the reading with the form and on the reading of the reviewer. The lines `Forms in words` and the field `renderings` have the answers of the current reviews of each form. A reader does not review its own forms (`READ-WF-RESOLVE`). The record of a reviewer says what the reviewer saw: a reviewer who saw the forms of another reader in words has `readings` in the field `saw`, and the independence `shared`.

## Certificate

A certificate is a Lean file that the executable writes for a version of a document and for the reading of one reader (the specification, section 16). Lean checks the file. Milestone M6 builds the file in steps, and this build has each part of the file: the literals, the lines that tie each literal to its file of the workspace, the theorems about the layers that the checks read, about the style rules, about the steps of the argument, and about the labels of the steps and the coherence of the text, and the lines that make Lean print the axioms of each proof. The run of Lean on the file is a job: the subcommand `job` gives its state and the certificate of the document. The tools `certify` and `job` of the server write the file, run Lean on it and keep the certificate. Milestone M6 is complete.

A literal is a definition whose value is data of the workspace. The file has nine literals, in this order, and then one literal for each profile of the request:

| Literal | Type | Value |
|---|---|---|
| `source` | `List Char` | the characters of the source |
| `parts` | `List Baroco.Source.Part` | the blocks of the source, with their paragraph ids |
| `lexicon` | `Baroco.Lexicon` | the lexicon: the documents `base`, `triggers`, `house` and `local` as one |
| `settings` | `Baroco.Style.Settings` | the settings of the owner for the style rules, from the field `rules` of the documents of the lexicon |
| `annotations` | `List Baroco.Cert.Annotated` | the syntax annotation in force for each paragraph that has one: the paragraph, the reader and the sentences of the file |
| `parses` | `List (Baroco.Source.ParaId × Baroco.Parse)` | the typed rows of each annotation |
| `paras` | `List Baroco.Para` | the paragraphs of the document, as each check reads them: each block of text with its words, its sentences, its quoted words and its typed rows |
| `obligations` | `Baroco.Oblig.Asked` | the obligations of the document |
| `reading` | `Baroco.Read.Reading` | the current part of the reading, with its argument map and its forms |
| `profile_<name>` | `Baroco.State.Profile` | the profile of an assumed reader, for each document in the field `profiles` of the request |

The subcommand `certify` gives the text of the file in the field `cert`, the names of the literals in the field `literals`, each theorem with the result that it states in the field `theorems`, and the reason for each step with no theorem in the field `omitted`. A request can have the runs of proof files in the field `proofs`, as a request of `check` has them. A reading with a fault of its form has no certificate: the subcommand rejects the request with the code `bad-reading`.

The file imports the library and the tactic set of the logic (`Baroco.Logic.Tactic`, which is no module of the executable), and its definitions are in the namespace `Certificate`. The value of a literal is the printed form of the data (the instance `Repr` of its type), on one line. A value has no line break, because Lean reads the columns of a structure that has more than one line, and the printed form of a structure in an argument of a constructor does not keep the rule of Lean about these columns.

A text of a client is in the file only as a string literal or as a character literal of a printed value. The comments of the file are fixed texts. So the file has no Lean code of a client (the specification, section 11.6).

After the literals, the file has seven `#guard` lines, and one more for each profile. Each line reads a file of the workspace with `include_str`, reads its text with the parser of the wire format, and compares the result with a literal. The functions of the tests are in `Baroco/Cert/Tie.lean`:

| Test | Files, from the directory `cert/` of the version | Literal |
|---|---|---|
| `isSource` | `../source.md` | `source`: the characters of the file |
| `areBlocks` | `../blocks.json` | `parts`: the blocks of the record, for the source |
| `areWords` | `../<para>.words.json`, for each block of text | `parts`: each file is the record of the words of its block. The record is a function of the block, so a file that is not this record is a fault of the workspace |
| `isLexicon` | `lexicon/<name>.json`, for each document of the lexicon | `lexicon`: the documents, merged in their order |
| `areSettings` | the same files as `isLexicon` | `settings`: the settings of the documents, merged in their order |
| `areAnnotations` | `../syntax/<reader>/<para>.conllu`, for each annotation in force | `annotations`: the sentences of each file |
| `isReading` | `../readings/<reader>/reading.json` | `reading`: the current part of the stored reading |
| `isProfile` | `profiles/<name>.json` | `profile_<name>`: the profile of the document |

The evaluator of Lean runs these lines: they are tests, and no theorems (the specification, section 4). The literals `parses`, `paras` and `obligations` have no file. They come from the other literals, and a theorem of the file states each of them.

After the `#guard` lines, the file defines the document as each check reads it (`doc`, from the literals `paras` and `lexicon`) and the document as the style rules read it (`styled`: `doc` with the waivers in the source), and it has the theorems. A theorem states the result of one check for the literals, and its proof is `decide +kernel`: the kernel of Lean evaluates the check. The statement has the exact result, which is a list with items when the check finds something. So a certificate describes the document as it is, and a certificate that Lean accepts is no sign of a text with no fault.

| Theorem | Statement | Result |
|---|---|---|
| `cover_ok` | `Baroco.Source.Cover.check source parts = []` | the blocks, the tokens and the words fit the source: no byte is left out or read twice |
| `syntax_wf` | `Baroco.Cert.typed (textBlocks parts) annotations = some parses` | each annotation in force is a correct annotation of the words of its paragraph, and `parses` has its typed rows |
| `doc_is` | `Baroco.Doc.of (textBlocks parts) lexicon parses = doc` | `paras` has the paragraphs of the document: the words, the sentences and the quoted words of each block of text |
| `obligations_are` | `Baroco.Oblig.asked doc = obligations` | `obligations` has the obligations that the document raises |
| `reading_wf` | `Baroco.Read.validate (textBlocks parts) reading = []` | the reading has no fault of its form |
| `reading_scope` | `Baroco.Oblig.readParas (textBlocks parts) reading = [...]` | the paragraphs that the reading reads |
| `open_obligations` | `Baroco.Oblig.openIds reading obligations.obligations = [...]` | the ids of the obligations with no answer, in the paragraphs that the reading reads |

The specification names four of these seven theorems. `doc_is` is there for the cost of the kernel: the kernel cuts the text into words one time, and each later theorem reads the literal `paras` (see "The cost of the kernel"). The other two, `reading_wf` and `reading_scope`, say what the theorem `open_obligations` is about: a reading with a correct form, and the paragraphs that it reads. A reading that reads one paragraph of three leaves no obligation of the other two open.

The next theorems are about the style rules (tiers T0 and T1). The rules read the document as the reader of the reading reads it: the list of readings in a statement has this one reading. `report` and `style_check` read the document as each reader with a well-formed reading reads it, so their findings can be more.

| Theorem | Statement | Result |
|---|---|---|
| `style_idle` | `Baroco.Style.idle settings styled [reading] = [...]` | the ids of the rules that do not run: a rule that is off, and a rule that needs a layer that the version does not have |
| `audit_clarity` | `Baroco.Style.clarityAudit styled = {...}` | the audit of the pack `clarity`: the verbs with no decision on the class `animate`, the nouns that look like nominalisations with no decision on the class `nominal`, the paragraphs with a word and with no syntax annotation in force, and whether a paragraph has one |
| `style_<pack>` | `Baroco.Style.failing settings styled [reading] "<pack>" = [...]` | the ids of the rules of the pack that fail: each rule that runs and has a finding. A hit in a block for which the source waives the rule is no finding, and a hit inside the budget of its rule is none |

The file has a theorem `style_<pack>` for each of the packs `tropes`, `format`, `estimative` and `scholarly`. It has the theorem `style_clarity` only if the audit certifies the pack: a pack is certified for a document only when the audit list that the pack needs is empty (the specification, section 12.2). The rule is that of the section "Lexicon audit" of a report: each paragraph with a word has a syntax annotation in force, and the two lists of the audit are empty. With no certification, the result of `audit_clarity` in the response says why.

A theorem `style_<pack>` with an empty list does not say that each rule of the pack ran. Read it with `style_idle`: a rule that needs the syntax layer does not run for a version with no annotation.

The last theorems are about the steps that the text presents as necessary (tier T4). The verdict of a step is that of `check` for the same runs of proof files. A step with a form of each proposition has two theorems:

| Theorem | Statement | Proof |
|---|---|---|
| `step_<id>_forms` | `Baroco.Validity.stepForms reading "<id>" = some ([...], ...)` | `decide +kernel`: the kernel reads the texts of the forms of the reading with the parser of the logic |
| `step_<id>_valid` | `Baroco.Logic.Entails [...] ...` | `propValid_sound (by decide +kernel)` for a step that is valid by its truth table; `by baroco_fo` for a step that is valid by a proof of the tactic set; `Entails.of_fls` and one of the two for a step with inconsistent premises |
| `step_<id>_invalid` | `¬ Baroco.Logic.Entails [...] ...` | `countermodel_refutes <model> (by decide +kernel)`: the file names the model, and the kernel evaluates the premises and the conclusion in it |

The forms of a statement are Lean terms, and the theorem `step_<id>_forms` says that they are the forms of the reading. A step that is not valid has a negated statement: the certificate states the failure (the specification, section 16).

A modal step has three theorems (the specification, section 11.9):

| Theorem | Statement | Proof |
|---|---|---|
| `step_<id>_frames` | `Baroco.Logic.Signature.framesFor reading.forms.sig [...] = [...]`: the frame condition of each modality of the signature for the forms of the step. A modality that these forms do not have has no condition (`Frame.k`) | the kernel evaluates the function |
| `step_<id>_valid` | `Baroco.Logic.ModalEntails [...] [...] ...`: for these frame conditions, the conclusion is true at each world of each Kripke model at which each premise is true | `modalEntails_of_entails (base := <b>) (here := <h>)` with a proof of the first-order step of the modal step: `propValid_sound (by decide +kernel)`, `by show Baroco.Logic.Entails [...] ...; baroco_fo` with the forms of the first-order step, or `Entails.of_fls` with one of the two |
| `step_<id>_invalid` | `¬ Baroco.Logic.ModalEntails [...] [...] ...` | `countermodel_refutes_modal (base := <b>) (here := <h>) <model> (by decide +kernel)`: the file names the finite model, and the kernel evaluates the frame conditions, the premises and the conclusion in it |

The numbers `<b>` and `<h>` are the number of the predicates and the number of the constants of the signature: the relation of the modality `m` is the predicate `<b> + m`, and the world of the step is the constant `<h>`. The statement of a modal theorem has no such number: it speaks of Kripke models only (`Baroco/Logic/Modal.lean`). So a reader of the certificate does not trust the translation of the modal step: the theorems `modalEntails_of_entails` and `countermodel_refutes_modal` of the library prove that it is correct, and Lean checks them with the library.

Each live alternative of the form of a proposition of the step has the same two theorems for the step with this alternative: `alt_<id>_<n>_forms` (`Baroco.Validity.alternativeForms reading "<id>" "<prop>" <number> = some (...)`) and `alt_<id>_<n>_valid` or `alt_<id>_<n>_invalid`. The number `<n>` counts the live alternatives of the step, from 1. For the worked example of the specification, appendix C, the file has `step_s1_invalid`, `alt_s1_1_valid` and `step_s2_valid`.

A name of a theorem with an id that has a hyphen is in the quotation marks of Lean, such as `«step_s-1_valid»`.

A step with no verdict has no theorem for it, and the field `omitted` of the response has a sentence that says why: a proposition has no form, the step has a modal operator that the checks do not read, the proof file of the step has no run, or the checks found no proof and no countermodel. A step that needs a proof has its verdict from a run of `check` with the tier T4. So call `check` before `certify`. The certificate file does not trust the run: it proves the step again with the tactic set.

After the theorems of the steps, the file has the definition `proved` (`Baroco.State.Proved`): the ids of the steps that are valid, the ids of the steps that are not valid, and the commitments of the author if the logic refutes them. This is what the checks of tier T3 read of tier T4. The definition is data of the generator. No theorem ties it to the theorems of the steps: each step of `valid` has the theorem `step_<id>_valid` of the file, and each step of `invalid` has `step_<id>_invalid`.

The last theorems read this definition:

| Theorem | Statement | Result |
|---|---|---|
| `commitments_forms` | `Baroco.Validity.commitmentForms doc obligations reading = [...]` | the forms of the commitments of the author. Only a file with inconsistent commitments has this theorem and the next one |
| `commitments_clash` | `Baroco.Logic.Entails [...] Baroco.Logic.Form.fls` | the commitments of the author are inconsistent, by the truth table or by the tactic set. For commitments with a modal form, the statement is `Baroco.Logic.ModalEntails [...] [...] Baroco.Logic.Form.fls`, the proof goes through `modalEntails_of_entails`, and a theorem `commitments_frames` before it states the frame conditions |
| `labels` | `Baroco.Arg.ArgMap.labels reading.map proved.verdicts = [...]` | the label of each step under the attacks of the map: `in`, `out` or `undecided` |
| `labels_questions` | `Baroco.Arg.ArgMap.labelsWithQuestions reading.map proved.verdicts = [...]` | the label of each step with the critical questions that the reader raises |
| `trace_<profile>` | `Baroco.State.findings doc obligations profile_<profile> reading proved = [...]` | the findings of the checks of tier T3 for the reader of the profile, in the order of the checks: the check, the severity and the place of each finding |

A request of `certify` has the profiles in the field `profiles`: a list of documents of profiles, each with a name of its own. A second profile with one name gives the rejection `repeated-profile`. A request with no profile gives a file with no theorem `trace_<profile>`.

The file ends with a line `#print axioms <theorem>` for each theorem. Lean then prints the axioms that the proof of the theorem uses, such as `'Certificate.cover_ok' depends on axioms: [propext, Classical.choice, Quot.sound]`. A proof can use these three axioms only (the specification, section 11.6). `prover.printed_axioms` reads the lines of a run, and `Baroco/Cert/Run.lean` decides what the run says:

- A theorem is `proved` if Lean printed its axioms and each one is permitted.
- A theorem is `forbidden` if its proof uses another axiom. A proof that Lean did not accept has the axiom `sorryAx`. A proof by `native_decide` has the axiom `Lean.ofReduceBool`: it would trust the compiler of Lean, and the certificate file has no such proof.
- A theorem is `unchecked` if Lean printed no axioms for it.

A run certifies a file if Lean accepted the whole file and each theorem is proved. A `#guard` line that fails is an error of the file, so the first condition is not a part of the second one.

### The cost of the kernel

The kernel of Lean evaluates each check of a certificate, and it is slower than compiled code by a large factor. The time of a certificate is the time of the kernel: about 40 seconds for a text of 440 words, and about 3 minutes for a text of 2,000 words, on the machine of the measures. The server gives Lean 10 minutes. A text with more than about 3,000 words, or a slower machine, can make a job `stopped`: certify a document of this size in parts.

The kernel compares numbers fast, and it must encode a string in UTF-8 before it can compare it. A comparison of two strings takes about 0.5 milliseconds in the kernel, and a style rule compares each word of the text with each member of a class of the lexicon. So the checks do not compare strings where they read each word (the specification, section 16):

- A word and a token hold their characters as a list (`Word.chars`). The form of a word as a string, `Word.form`, is a function of this list, for a message and for the wire format.
- The key of a word has a number, `Word.code`: its characters as the digits of a number (`Source.codeOf`). Two keys have one number only if they are one key. A check that reads each word gets the numbers of the members of a class one time, before it reads the words (`Lexicon.formCodes`, `Lexicon.phraseCodes`, `Lexicon.termCodes`, `Trigger.codes`), and then it compares numbers. The lexical rules, the sentence rules, the triggers of the obligations and the detector of duplicated text do this. The numbers are no field of the lexicon: a field could keep the numbers of other classes after a change of the lexicon. The kernel computes the number of a member one time for each theorem.
- The tests of the marks of a sentence read the characters of a word (`isEndMark`, `joinsEnd`, `Word.isMark`).
- The literal `paras` restates the paragraphs of the document, and the theorem `doc_is` states it one time. Without it, each theorem cuts the text into words again.

The compiled code gives the same findings as before: each golden case has the response that it had.

Measured for the first 28 paragraphs of the long draft of the tests, 2,044 words, with a reading that has no step: Lean checks the certificate file in 177 seconds. With strings in the place of the numbers, and with no literal `paras`, the run did not end in 19 minutes. Of this time, the theorem `cover_ok` takes about 65 seconds (it cuts the source into tokens and compares each token with the source), `style_tropes` about 55, `obligations_are` about 30, and Lean reads the literals of the file in about 16. The kernel keeps no value between two uses: a rule that reads the obligations of the document computes them, and each such rule cost 30 seconds more. So the rules that read the answers to one kind of obligation compute the obligations of this kind only (`Oblig.obligationsOf`, decision D162 in `TODO.md`): with each obligation for each of these rules, the file took 393 seconds. The cost of each part grows with the number of the words. `mcp/tests/test_acceptance_certificate.py` holds the second acceptance condition of milestone M6 with this text: the certificate builds in less than 10 minutes.

What is still slow: a rule that reads a row of a syntax annotation compares the form and the lemma of the row as strings, so a version with an annotation of each paragraph takes more time than these numbers.

### The job of a certificate

The run of Lean on a certificate file can take minutes, so it is a job (the specification, section 6.3). `certify` mints the handle of the job: the handle of the version, the character `#`, and the first 8 digits of the SHA-256 of the certificate file, such as `essay-3f9a@v001#1a2b3c4d`. A second certificate file for the version has another handle.

`certify` gives the record of the job too, in the field `job_record` (the schema `cert_job`): the version and the reader, the version of the executable and the version of Lean that built it, each theorem of the file with the result that it states, the reasons for the steps with no theorem, and the hashes of the data that the file restates. The hash of `source` is the SHA-256 of the source text, and the hash of `cert` is that of the certificate file. The hash of each other part (`blocks`, `lexicon`, `syntax`, `reading`, `profiles`) is the SHA-256 of its JSON text with no space, with the fields of each object in the order of their names.

The subcommand `job` takes the handle of a job, the record of the last job of the version, the end of the run of Lean if the run ended (the schema `cert_run`: if Lean accepted the file, if the run used its time, the axioms that Lean printed for each theorem, the time and the start of the output), and whether the server runs Lean for the job now. It gives the state of the job:

| State | Meaning |
|---|---|
| `running` | Lean runs on the file |
| `lost` | the job has no result and Lean does not run: the server that started the job stopped |
| `certified` | Lean accepted the file, and each theorem is proved with permitted axioms only |
| `failed` | the run ended, and it does not certify the file. The text has the state of each theorem and the start of the output of Lean |
| `stopped` | the run used its time, and the server stopped it |

When the run ended, the response has the certificate of the document in the field `certificate` (the schema `certificate`): the record of the job with the state of the job, the state and the axioms of each theorem, the axioms that the proofs use, and the time of the run. The text has the sentence of a certificate (the specification, section 4), such as `For source bd0d29d3719a, reading b1@95a79eb6ec9e, lexicon c092f0223806 and baroco 0.144.0 on Lean 4.36.0: the file states these results.`, and then each theorem with its result.

A version with no record has no job (the rejection `unknown-job`), and a handle that is not the handle of the record names a job that a later call of `certify` replaced (the rejection `replaced-job`).

The tool `certify` of the server sends the files of the version, the documents of the lexicon, the runs of the proof files of the document and each profile of the directory `profiles/`. It writes the certificate file and the record of the job (`cert/job.json`), starts the job, and returns at once with the handle of the job. The job is a task of the server: it runs Lean on the file (`prover.check_certificate`) and writes the end of the run to `cert/run.json`, and then the certificate to `cert/certificate.json`. The tool `job` reads the record and the end of the run, asks the subcommand, and writes the certificate if the response has one. So each call of `job` is a function of the workspace and of one fact of the server: whether it runs Lean for the job now.

After Lean accepted the file, the server replays it with the kernel checker of the toolchain, `leanchecker --fresh` (the specification, section 16, names it `lean4checker`: Lean 4.36 has it in the toolchain under this name). Lean writes the object file of the certificate file to a directory outside the workspace, and the checker replays each declaration of the file, and of each module that it imports, through the kernel. This is a second check, which does not read the elaborator of Lean. The end of the run has the result in the field `replay`, and the certificate has its status:

| Replay | Meaning | State of the job |
|---|---|---|
| `passed` | the checker accepted the replay | not changed |
| `failed` | the checker did not accept the replay. The text has the start of its output | `failed` |
| `stopped` | the checker used its time, 10 minutes | not changed: the file has no replay |
| `absent` | the command of the checker cannot start: the toolchain has no kernel checker | not changed: the file has no replay |
| `null` | the server started no replay: Lean did not accept the file | not changed |

The replay is optional in the specification, so only a replay that failed changes the state of a job. For the worked example, the run of Lean takes about 9 seconds and the replay about 54 seconds: most of this time is the replay of the library and of the modules of Lean that the file imports. The checker does not look at axioms: a proof with `sorryAx` passes the replay, and the check of the axioms rejects it.

A version has one certificate. A second call of `certify` for the version removes the files of the first one and stops its job if it still runs. A job of a server that stopped is `lost`: its record has no end of a run, and no server runs Lean for it.

`mcp/tests/test_certificate.py` runs the two tools with a stand-in for Lean: a job that ends at once, one that waits, and one with an error. It holds the rule of one Lean job at a time: the proof file of a step starts after the end of the run on a certificate file. It has a stand-in for the kernel checker too: a replay that passes, one that fails, one that does not end, and a toolchain with no checker. The acceptance test of the milestone runs the kernel checker itself.

The documentation comment of a theorem is a fixed text. The result of a theorem as a sentence, such as `The reading leaves 2 obligations open: O:p01:UNIT:3, O:p01:CONN:3.`, is in the response and not in the file.

The documents of the lexicon and of the profiles are not files of a version. `store.save_certificate` writes the certificate file to `cert/Cert.lean`, each document of the lexicon that the server sent to `cert/lexicon/<name>.json`, and each profile to `cert/profiles/<name>.json`. So the directory `cert/` holds the lexicon and the profiles that the certificate is for, and a later change of them does not change it. `store.load_profiles` gives the document of each profile of the directory `profiles/`. After a change of a file that a literal restates, Lean does not accept the certificate: write it again with `certify`.

`mcp/tests/test_acceptance_certificate.py` is the check of the text of the file, and it holds the first acceptance condition of milestone M6: with the tools of the server and with Lean, the certificate of appendix C builds, and it lists permitted axioms only. For the text of the file, the test makes a version in a workspace with the tools of the server, writes the certificate file, and runs Lean on it: for the worked example, for a version with a syntax annotation, and for a text with the marks that end a comment and a string of Lean in its source and in its reading. Then it changes each file that a `#guard` line reads, one at a time, and Lean rejects the certificate each time. It also changes the result in the statement of a theorem, and Lean rejects the file: the theorem then has the axiom `sorryAx`. For each file that Lean accepts, the test reads the axioms that Lean prints: one line for each theorem, with permitted axioms only. One version has an annotation of each paragraph and a setting of the owner in the local lexicon: its certificate has the theorem `style_clarity`. The certificate of the worked example, after the checks of tier T4, has the three theorems of the sketch of appendix C, the labels of its two steps and the findings of tier T3 for the three profiles of the repository. One version has commitments of the author that the logic refutes, and a profile whose name has a hyphen.

## Blind packet

A blind reader is a new context that has the text of a document and nothing else. It does not know what the author wants to say, so its reading shows what the words say. `blind_packet` gives such a reader what it may see: the protocol text, the text of the paragraphs, the word tables and the obligations. At the level `syntax`, the packet also has the rows of the syntax annotation in force for each paragraph.

```
Blind packet for the reader b1, at the level words.
Paragraphs to read: p01, p02.
Later paragraphs: p03, p04.
The next packet: call blind_packet with the reader "b1" and the paragraphs p03, p04.
The record of the reader, for the argument reader of reading_put: {"id":"b1","independence":"fresh","role":"blind","saw":["text","words"]}

# Protocol: read as a blind reader
...

# Paragraphs

## p01 (para)

Every event has a cause. So there is something that caused every event.

Words:
0	Every
1	event
...

Obligations: 3 (UNIT 2, CONN 1).
O:p01:UNIT:0 [0, 6) What does this sentence say, with what force, and who says it?
...
```

- A request with no field `reader` is the request of a new reader. The response gives it a name that no reader of the version has (`b1`, `b2`, ...), and the record of a new context that saw only the packet. The workspace gets an empty reading of the reader, so the name is the name of a reader of the version from then on, in each later version too. The reader gives the record to `reading_put`.
- A request with the name of a reader in the field `reader` gets one more packet for this reader. The workspace does not change. The record of the reader says that it also saw what this packet shows.
- The field `paras` names the paragraphs that the reader reads. Without it, the reader reads the first paragraphs of the document: the first block, and each block after it while the blocks have 500 words or fewer together. So the packet of a long document is a part of the document. Each packet names the later paragraphs, and the call for the next packet.
- The packet of a new reader has the text from the start of the document to the last paragraph that the reader reads. A paragraph before it that the reader does not read is context: the packet has its text only. One more packet for a reader starts at the first paragraph that the request names, because the reader has the text before it from its earlier packets.
- The obligations are those that `obligations` gives: the syntax annotations of the version raise them at each level.

The packet never holds the intent sheet, another reading, a finding, an earlier version or the path of a file:

- The request has no field for one of them, and the subcommand rejects a request with a field that it does not know. The MCP server sends the records of the readers of the version, because a new name must be new, and it does not send their readings.
- The text of a paragraph has no HTML comment, and the quoted words of an obligation or of a finding have none: an author writes a comment for the author. A comment has no words, so it is in no word table.
- The rows of an annotation are written again from what the checks read: the id, the form, the lemma, the part of speech, the features, the head, the relation and the alternatives. A comment of the reader of the annotation, and a column that the checks do not read, are not in the packet.
- A code block, a table and each other block that the checks do not read are not in the packet.

`mcp/tests/test_blind_packet.py` shows this with a workspace that has a word of its own in each of these places: no packet has one of the words. `blind_packet` takes the last version of a document only.

## Intent sheet

The intent sheet is the statement of the author of what the text is to say. The drafting session gives it with `intent_put`, before a blind reader reads the text. The comparison of the sheet with a reading then shows where the text does not say to a reader what the author wants it to say. A blind reader never sees the sheet.

```json
{"thesis": {"gloss": "Something existed before each other thing.", "at": {"para": "p01", "span": [28, 33]}},
 "claims": [{"id": "c1", "gloss": "Each event has a cause.", "at": {"para": "p01", "span": [0, 5]}},
            {"id": "c2", "gloss": "One thing caused each event.", "supported_by": ["c1"], "at": null}],
 "referents": {"O:p01:REF:21": {"para": "p01", "span": [16, 17]}},
 "opponents": [{"id": "humean", "paras": ["p04", "p05"]}],
 "terms": {"first cause": "the thing that caused each event"}}
```

- Each part is optional: the author gives the sheet at any level of detail.
- The thesis has a gloss, and the words of the text that state it in the field `at`, or `null`.
- A claim has a gloss, and it can have an id, a place and the ids of the claims of the sheet that support it. An id is a letter and then letters, digits, hyphens and underscores.
- A referent says what a word refers to: the id of an obligation of the kind `REF`, and the words of the antecedent.
- An opponent is somebody whose view the text gives and does not hold: an id, and the paragraphs that give the view. The words `author`, `reader`, `hypothetical` and `common` are no ids of opponents.
- A term has a note of the author about its sense. A term is one word or more in lower case, with one space between two words.

The sheet of a request is the whole sheet: it takes the place of the stored sheet, and the same sheet again changes nothing. A fault of the form of a part rejects the request. A sheet with an error is a result with `accepted: false`, and the workspace does not store it:

| Check | Error |
|---|---|
| `READ-INTENT-ID` | an id that names two claims, or two opponents |
| `READ-INTENT-RESOLVE` | a support that is no claim of the sheet, or that is the claim itself; a paragraph of an opponent that the document does not have; a referent for an obligation that the document does not have |
| `READ-INTENT-SPAN` | words of the thesis, of a claim or of a referent that the document does not have |

A finding of a sheet rests on the layer of no reader: the sheet is the word of the author. The record of an accepted sheet is the file `intent.json` of the version. It has the stamp of each paragraph whose words the sheet names. `intent_put` takes the last version of a document only.

`doc_revise` takes the sheet to the next version. A paragraph with another text, and a paragraph that the next version does not have, is stale for the sheet. A thesis or a claim keeps its gloss and loses its place in a stale paragraph: the author still means it. A referent with its word or its antecedent in a stale paragraph is no more. An opponent keeps a paragraph with another text, because the sheet names no word of it, and loses a paragraph that the next version does not have. The response names the stale paragraphs in the field `stale_intent`, and its text has the line `Stale paragraphs of the intent sheet: p02. The sheet has no place in this paragraph now: send the sheet again with intent_put.`

`doc_status` and `report` say if a version has a sheet. The text of `doc_status` has the line `Intent sheet: none.` or `Intent sheet: a thesis, 2 claims, 1 referent, 1 opponent, 0 terms.`, and the report has the same line in its section "Checks". The field `intent_sheet` has the state: `absent`, `current`, or `stale` with the stale paragraphs. A sheet is stale only if a person changed a file of the workspace. The sheet is the word of the author and no layer of a reader, so `doc_status` asks for no call if a version has none.

## Comparison

`diff` compares two sides of a version: the readings of two readers, or the intent sheet of the author and the reading of a reader. The fields `a` and `b` name the sides: the name of a reader with a reading, or the word `intent`. No reader has the name `intent`. With one reader as the two sides, the comparison gives the live alternatives of its reading.

| Kind | The two sides agree if |
|---|---|
| `REF` | the two answers give the same type that names no words (`expletive`, `generic`), or the words that the two answers depend on share a word. For a chain, these words are its nearest mention before the word of the obligation, or after it for a cataphoric reference |
| `CONN` | the two answers give the same relation |
| `ATTR` | the two answers give the same holder and the same endorsement, and their extents share 0.8 of the longer one |
| `QUEST` | the two answers give the same type: `open` or `rhetorical` |
| `SCOPE` | the two answers give the same order of the same items |
| `MODAL` | the two answers give the same kind of modality |
| `UNIT` | two units that share one half of the longer one have the same force and the same holder |
| `STEP` | the conclusions of the two steps are at aligned units, and the two sets of premises are equal in the same way: each premise of a step is at a unit that aligns with a unit of a premise of the other step |
| `THESIS` | the two thesis units share one half of the longer one, or the two readers name no thesis |

- A reason for no answer agrees with the same reason, and not with an answer. The kinds `STANCE`, `PROM`, `BACK`, `QUANT`, `NEGC`, `TERM`, `DEF`, `CMP`, `EX`, `QUOTE`, `CITE` and `RANGE` have no rule: their answers are not compared. The domain of a quantifier is in the words of each reader.
- An item in which the two sides do not agree is a finding of the check `DIFF-<KIND>`: a warning with what each side says. It rests on the readings of the two sides, and it has its id and its decision from the findings log.
- An answer with a live alternative is a finding of the check `DIFF-<KIND>` too: the reader says that a careful reader could take the words in a second way. This finding rests on the reading of its reader alone, so it does not change when another reader reads the text. `diff` gives the findings of the live alternatives of its two readers with the findings of the comparison, in text order.
- Two readers can cut a sentence into units in different ways. A unit with no aligned unit is counted, and it is no finding.
- A unit names the propositions that it expresses, so a step of a map has its conclusion and its premises at the words of units. Two steps of two readers are a pair if their conclusions are at aligned units. The partner of a step is the first such step of the other reader with the same premises, or the first such step. A premise that no unit expresses is not in the text, so it aligns with nothing: a reader who adds such a premise does not agree with a reader who does not. A step with no partner is no item of the comparison.
- The intent sheet and a reading: the words of the thesis of the sheet and the thesis unit of the reader; the words of a referent of the sheet and the answer of the reader; a claim with a place and the aligned unit of the reader; and the paragraphs of an opponent. The author holds each claim of the sheet, so the unit is no supposition, no question and no quotation, a reported view has the endorsement `yes`, and another unit has the holder `author`. In a paragraph of an opponent, one unit of the reader at least has another holder than the author. The terms of a sheet are not compared.
- The support of a claim of the sheet: the author says that some claims support a claim (`supported_by`). If the claim and each of these claims have a place in a paragraph that the reader reads, the author states a step, and the comparison has an item of the kind `STEP` for a reader with a map. The reader agrees with a step whose conclusion is at a unit that aligns with the place of the claim, and whose premises are at units that align with the places of the supports. A step with other premises does not agree (`premises`), and a reader with no step to these words does not see the support (`step`). A reader with no map has no layer L5, and no such item.
- A finding of the comparison with the sheet rests on the reading of the reader only: the sheet is the word of the author.

```
Comparison of the intent sheet and the reading of b1.
Agreement: REF 1 of 2, UNIT 2 of 2, THESIS 0 of 1.
Contested: 2 findings.
F-0001 DIFF-REF warn p02 [3, 4) "this": The intent sheet and the reader b1 do not agree about the answer to O:p02:REF:3. The intent sheet: p01 [3, 8) "the mind is a machine". The reader b1: the part of the text p01 [9, 20) "On Smith's account, it follows that thought is computation". Differences: referent. Readers: b1.
```

A finding of a reading or of a comparison has a flag for the independence of the readers on whose readings it rests:

| Flag | The finding |
|---|---|
| `not-independent` | rests only on readings with the independence `shared`: the drafting session read its own text, so the finding is no sign of what the text says to another reader |
| `corroborated` | rests only on readings with the independence `fresh`, and another finding with the same check at the same words rests on fresh readings of other readers only: two fresh readers found the same thing, and no reader of the one finding is a reader of the other |

The flags are in the field `flags` of a finding, and in its item in the Markdown report: `Readers: b1. Flags: corroborated.` A flag is no part of the key of a finding: a finding keeps its id and its decision when a second reader corroborates it. The caller declares the independence of a reader, and the server cannot check it.

`diff` compares two readers in the order of their names, so each order of the request gives the same findings. A reading with a fault of its form, which is the case of a file that a person changed, takes no part in a comparison: `diff` rejects the request with the code `bad-reading`.

The comparisons of a version are the intent sheet with each reading, and each two readings, in the order of the names of the readers. `report` and `doc_status` give the findings of each of them, and the findings of the live alternatives of each reading, as findings of tier T2. A reading that is not well-formed takes no part in a comparison. The report has the section "Comparisons" with the agreement of each comparison: `Comparison of the readings of a1 and b1: REF 2 of 3, CONN 2 of 2, UNIT 4 of 5, THESIS 0 of 1.` The JSON form has the same data in the field `comparisons`.

## Evaluation

`eval/` has the evaluation sets of the specification, section 17.2. This build has the sets E2, E3 and E4.

Set E2 has 62 short arguments with a known status, in three classes: propositional forms, forms with predicates of one argument, and forms with a relation or with identity. 32 arguments are valid, and 30 are not. `eval/e2.py` gives each argument to the tools of the server as a document with a reading, and runs the checks of tier T4 with Lean. In this build, 61 of the 62 arguments have a verdict (0.98; the threshold of milestone M5 is 0.7), no verdict is wrong, and the tactic set has a proof for each of the 22 valid arguments that the truth table does not show (the specification asks for a tableau prover under 0.7, so this build has none). The argument with no verdict is not valid, and only a situation with no last thing refutes it. `mcp/tests/test_eval_e2.py` runs the measure with the checks of the project. `eval/README.md` describes the set.

```sh
uv run --project mcp python eval/e2.py check
uv run --project mcp python eval/e2.py measure /path/to/workspace
```

Set E3 has 30 clean passages of argumentative prose, and for each passage nine variants with one defect each. Two defect types are those of milestone M3: an ambiguous pronoun, and an attribution whose extent is not clear. Four types are those of milestone M4: a definition that the text does not have, a definition after the first use of its term, a supposition from which the text draws no conclusion, and a promise that the text does not keep. Three types are those of milestone M5, the defects of an inference: a premise that the text does not have any more, a quantifier that changed, and a word in a second sense. The checks of tier T4 find them in a reading with forms. `eval/e3.py` gives the terms of the passages to the lexicon of a workspace and opens each text as a document of it. After two blind readers read each document, the script gives the share of the variants in which a check finds the defect at its place, and the number of findings in the clean passages: those of the uptake, those of the coherence, and those of the validity. `eval/README.md` describes the set, the procedure and the measures. The readers are model sessions, so the measures are no part of the checks of this repository: the tests make sure of the set and of the script.

```sh
uv run --project mcp python eval/e3.py check
uv run --project mcp python eval/e3.py prepare /path/to/workspace
uv run --project mcp python eval/e3.py measure /path/to/workspace
```

Set E4 has 40 passages of philosophy prose: the 30 clean passages of the set E3, and 10 more. Two fresh readers read each passage, the parser of the server gives its rows for each paragraph, and a person answers a sample of 100 obligations. `eval/e4.py` measures the agreement of the two fresh readers by kind of obligation (the rates of `diff`), the agreement of their chains (the F1 measures of the mentions and of the coreference links), the agreement of the parser with a syntax reader (part of speech, head, head and relation), and the agreement of the person with each of the two readers. It then says if the falsification condition F5 of the specification occurs: the two readers of one model agree with each other more than with the person, by 10 points or more. The readers are no part of the script, and nobody has measured the set yet. `eval/README.md` has the steps. `mcp/tests/test_eval_e4.py` holds the size of the set, and the measures for readings that a test writes.

```sh
uv run --project mcp python eval/e4.py check
uv run --project mcp python eval/e4.py prepare /path/to/workspace
uv run --project mcp python eval/e4.py parse /path/to/workspace
uv run --project mcp python eval/e4.py sample /path/to/workspace
uv run --project mcp python eval/e4.py measure /path/to/workspace
```

## Golden tests

`fixtures/golden/<subcommand>/` holds pairs of files: `<case>.in.json` is a request and `<case>.out.json` is the expected response. A response with the field `error` means that the executable must reject the request. `pytest` sends each request to the built executable and compares the response. The test also checks each request and each response against `schema/`: a request that the executable rejects for its form must also break its schema.

Each subcommand must have a case with a result and a case with a rejection. In a fixture file, the text `{{version}}` stands for the version of the executable. A result of `certify` has one field that no fixture file has: `cert`, the text of the certificate file. Lean is the check of this text (see "Certificate"). The handle of the job and one hash of its record come from this text: in the fixture file, the text `{{cert}}` stands for the SHA-256 of the certificate file, and the text `{{job}}` stands for its first 8 digits. The test puts the values of the response of the executable in these places, and then compares the whole response.

`mcp/tests/oracle.py` describes the expected responses of most cases in plain Python, without the executable: a regular expression finds the tokens of a simple text, and the oracle builds the records, the keys of the findings and the texts from them. A test checks that the fixture files are the responses of the oracle. To write the files again after a change of a format, run `uv run python -m tests.oracle` in `mcp/`. `mcp/tests/oracle_syntax.py` is the model of the syntax layer for the oracle: it reads CoNLL-U text and validates an annotation in plain Python. `mcp/tests/oracle_oblig.py` is the model of the obligations: it reads the keys of the words, the sentences and the typed rows of a paragraph, and it gives the obligations and the silent places. `mcp/tests/oracle_reading.py` is the model of a reading: the merge of the sections of a call, the checks of its form, the discharge of the obligations, and the part of a stored reading that is current for a text. `mcp/tests/oracle_logic.py` is the model of the logic of the forms: a parser of its own, written from the grammar of the specification, which gives the form of a text or the fault of the text with its place; the truth table; the search for a finite model, which gives the same model as the library for the same forms; the text of a proof file; and the verdict procedure. `mcp/tests/oracle_valid.py` is the model of tier T4: the verdict of each step of a reading, and the findings of the tier. The tests of these models and the Lean tests of the library state the same cases.

## Rule fixtures

`fixtures/rules/<rule-id>.json` holds the cases of one style rule: a name, a text, and the expected hits with paragraph, span and quote. A case can also hold a syntax annotation, in the field `syntax`: for a paragraph id, the sentences, each as a list of rows. A row is the form, the lemma, the part of speech, the id of the head and the relation of a word, with a space between each two of them, and then the features if the word has them. Such a case runs through `style_check` with the annotation by the reader `s1`, and the test fails if the annotation is not in force. A hit with none of the three is a finding about the document as a whole. Each rule of the executable must have a fixture file with three cases or more that give a hit and three cases or more that give no hit. The cases run with the base lexicon and with the triggers of the repository. A case can hold a reading too, in the field `reading`: the sections of a reading of the text by the blind reader `b1`, such as `units` and `answers`. Such a case runs through `reading_put`, which must accept the reading, and then through `style_check` with the stored reading. A hit of such a case names the severity of its finding. A file can hold settings of the owner in the field `settings`: the file of a rule that is off by default turns the rule on there. A file can also hold registers of words in the field `register`, for a rule that reads the declared terms.

## Syntax fixtures

`fixtures/proofs/` holds the proof files of two steps of the worked example of the specification, as the executable writes them: a Lean file that states that the premises of a step entail its conclusion, proves the statement with the tactic set `baroco_fo`, and prints the axioms of the proof. A Lean test makes sure that `Logic.proofFile` gives these texts, and the tests of the proof runner run Lean on them: Lean accepts the file of the second step, which is valid, and gives an error for the file of the first step, which is not.

`fixtures/syntax/malformed/` holds annotations with a fault: one CoNLL-U file for each, for a document of one paragraph. A comment `# text = ...` before each sentence gives the text of the sentence, as in a treebank; the paragraph is the sentences with a space between each two of them. A comment `# expect = SYN-ECHO 2 3` gives a finding that the validation must give: the check, the number of the first word, and the number of the word after the last word. `pytest` sends each file to `syntax_put` of the built executable, and the response must reject the annotation with these findings, in this order. The directory has ten files or more, and each check that rejects an annotation has a file.

## Workspace

The server keeps its files in the workspace: the directory `.baroco/` under the directory where the server starts, or the directory in the environment variable `BAROCO_HOME`. A relative `BAROCO_HOME` is relative to the start directory.

```
.baroco/
  docs/<doc-id>/
    meta.json                  the id and the title of the document
    v001/
      source.md                the source, byte for byte
      blocks.json              layer L0
      p01.words.json ...       layer L1, one file for each paragraph
      syntax/<reader>/p01.conllu ...
                               layer L2: the annotation of a paragraph by a reader
      readings/<reader>/reading.json
                               layers L3 and L4: the reading of the version by a reader
      intent.json              the intent sheet of the author
      findings.jsonl           the findings log: findings and decisions; it only grows
      cert/Cert.lean           the certificate file of the version
      cert/lexicon/<name>.json the documents of the lexicon that the certificate is for
      cert/profiles/<name>.json
                               the profiles that the certificate is for
      cert/job.json            the record of the job that runs Lean on the certificate file
      cert/run.json            the end of the run of Lean: what the server read of it
      cert/certificate.json    the certificate of the document
    v002/ ...                  the next version, with the same files
    proofs/<proof-id>.json     the record of a run of Lean on a proof file of a step
    proofs/<proof-id>.lean     the proof file
  lexicon/local.json           the local lexicon: the decisions for this workspace
  sources/<key>.txt            the registered text of a source, by its citation key
  log/calls.jsonl              one record for each tool call
```

The executable makes each record, with its SHA-256 stamp, and the text of each annotation. The server writes them, reads them and compares them. A record file is indented JSON and an annotation is CoNLL-U text, so the workspace suits version control.

A document has one line of versions. `doc_revise` takes the last version only, and the server writes the files of a new version in one step: they go to a directory with another name, which then gets the name of the version. No later call changes the source, the blocks or the records of the words of a version. The findings log of a new version starts with the records of the log of the version before it.

A new version gets the annotations of the paragraphs that it keeps, with its other files. `syntax_put` writes the annotation of a paragraph by a reader to its file, if the validation accepts the annotation. The file replaces an earlier annotation of the same paragraph by the same reader, and the same annotation again changes nothing. The tool takes the last version of a document only: a later version does not get an annotation that an earlier version gets after it. The file has no stamp. An annotation repeats each word of its paragraph, so each call that reads an annotation can compare it with the words (decision D36 in `TODO.md`).

`source_put` writes the text of a source to the file `sources/<key>.txt` of the workspace, in the place of an earlier text of the same source. The name of the file is the citation key of the source. The documents of the workspace share the source texts: the server gives each of them, in the field `sources`, to the subcommands that run the style rules (`doc_open`, `doc_revise`, `doc_status`, `style_check` and `report`). The specification names the registered source text, and it has no tool and no file for it.

`intent_put` writes the record of an accepted intent sheet to the file `intent.json`, in the place of the earlier sheet. `blind_packet` writes the record of an empty reading for a new reader, so that the name of the reader is in the workspace before its first reading. `reading_put` writes the record of an accepted reading to the file of its reader, in the place of the earlier record. The record has the stamp of each paragraph that the reading names. A new version gets the reading of each reader of the version before: `doc_revise` makes the record for the new version, without the items of the stale paragraphs. A new version gets the intent sheet of the version before in the same way.

A handle such as `essay-3f9a@v001` names one version of a document. The server accepts only text that has the form of a handle, so no other text reaches the file system.

`log/calls.jsonl` gets one record for each tool call: the time, the tool, the duration, the outcome and, for an error, the text of the error.

`check` with the tier T4 writes the record of each run of Lean on a proof file to `proofs/<proof-id>.json`, with the proof file next to it (see "Validity checks"). The runs are those of the document, and not of one version: the id of a proof file is the SHA-256 of its text. The record has the id, the version of the server, the budget and the duration of the run, what Lean said (`elaborated`, `axioms`, `stopped`), and the start of the output of Lean. A later run of the same file replaces the record.

## Wire formats

`schema/` holds one JSON Schema file for each wire format.

The formats of the subcommands have their examples in the golden cases. A golden request must have the form of its schema, unless the executable rejects the request for its form: then it must break the schema. A golden response must have the form of its schema. A test also changes golden responses in one place, and the schema must reject each changed response. Thus a schema and the executable cannot disagree on a recorded case.

Each other format has example files in `fixtures/schema/<format>/valid` and `fixtures/schema/<format>/invalid`; a test checks that the schema accepts the first set and rejects the second. A second test sends each example of a reading to `reading_put` as a stored reading, each example of an intent sheet to `intent_put` as a stored sheet, and each example of a profile to `reader_state` as the profile of the request: the executable must reject each invalid example for its form, and no valid example.

| Schema | Format |
|---|---|
| `common` | definitions that the other files use |
| `error` | the response to a rejected request |
| `guide.request`, `guide.response` | the subcommand `guide` |
| `blocks` | layer L0: the blocks of a source and their typed spans |
| `words` | layer L1: the tokens and words of one paragraph |
| `doc_open.request`, `doc_open.response` | the subcommand `doc_open` |
| `doc_revise.request`, `doc_revise.response` | the subcommand `doc_revise` |
| `doc_status.request`, `doc_status.response` | the subcommand `doc_status` |
| `words.request`, `words.response` | the subcommand `words` |
| `style_check.request`, `style_check.response` | the subcommand `style_check` |
| `finding_set.request`, `finding_set.response` | the subcommand `finding_set` |
| `report.request`, `report.response` | the subcommand `report` |
| `lexicon.request`, `lexicon.response` | the subcommand `lexicon` |
| `syntax_put.request`, `syntax_put.response` | the subcommand `syntax_put` |
| `syntax_parse.request`, `syntax_parse.response` | the subcommand `syntax_parse` |
| `obligations.request`, `obligations.response` | the subcommand `obligations` |
| `blind_packet.request`, `blind_packet.response` | the subcommand `blind_packet` |
| `reading_put.request`, `reading_put.response` | the subcommand `reading_put` |
| `intent_put.request`, `intent_put.response` | the subcommand `intent_put` |
| `source_put.request`, `source_put.response` | the subcommand `source_put` |
| `diff.request`, `diff.response` | the subcommand `diff` |
| `check.request`, `check.response` | the subcommand `check` |
| `reader_state.request`, `reader_state.response` | the subcommand `reader_state` |
| `obligation` | one obligation: its id, its kind, its words, its question and the form of its answer |
| `reading` | the record of the reading of a version by one reader: the record of the reader, chains, units, answers, an argument map, the forms of its propositions, a gist and the reviews of the forms of other readers, and the stamp of each paragraph that the reading names |
| `intent` | the record of the intent sheet of a version: the thesis, claims, referents, opponents and terms, and the stamp of each paragraph whose words the sheet names |
| `disposition` | one decision about a finding |
| `lexicon` | one lexicon document: word classes |
| `profile` | one profile: the background terms of a reader, and the sorts of ground that count as support for this reader |
| `finding` | one finding: its check, its place, its quote, its evidence; a finding of the findings log has an id |
| `proof` | the record of a run of Lean on a proof file, in the workspace |
| `cert_job` | the record of the job of a certificate, in the workspace |
| `cert_run` | the end of a run of Lean on a certificate file, in the workspace |
| `certificate` | the certificate of a document, in the workspace |
| `call` | one record of the call log |
| `meta` | the file `meta.json` of a document |

## Checks

```sh
scripts/ci.sh               # run every check; CI runs the same script
scripts/forbidden.sh        # search the sources for forbidden constructs
scripts/forbidden.test.sh   # test that search against fixtures/forbidden
```

`.github/workflows/ci.yml` runs `scripts/ci.sh` on Linux and macOS, with Python 3.11 (the oldest supported version) and Python 3.14.

The checking path is every Lean file under `Baroco/` outside `Baroco/Wire/`. It must not contain `partial` definitions, `unsafe`, `implemented_by` or `extern`. No file can contain `sorry`, `native_decide` or an `axiom` declaration. Do not write these words in comments: the search reads text, not syntax.

`BarocoTest/Audit.lean` checks the same rules in the compiled environment, as part of `lake test`. It also rejects each axiom outside `propext`, `Classical.choice` and `Quot.sound`, and each definition on the checking path that uses well-founded recursion, because the kernel cannot evaluate such a definition quickly.

## Versions

`lakefile.toml` holds the version, and `mcp/pyproject.toml` repeats it. To change both, run `scripts/bump.sh <major.minor.patch>`. A test fails when the two differ. Each version has a Git tag `v<version>`.

## Licence

MIT. See `LICENSE`.

The approach of this project comes from [StoryLangLib](https://github.com/kiranandcode/StoryLangLib) (MIT licence, commit `47f8343`). Material that is ported from it keeps its notice, which is in `LICENSES/StoryLangLib.txt`. Each ported file names its source.
