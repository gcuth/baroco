# SPEC: baroco

A local checker for argumentative prose/text, with a Lean 4 core and an MCP surface.

- Status: proposal, version 0.1, 2 December 2026.
- Readers: the Claude Code instance that builds the system, and the owner who reviews it.

<!-- note: numbered headings are deliberate. Sections refer to each other by number. -->

## 1. Purpose

### 1.1 What the system does

The system helps a writer and a language model check a draft of argumentative prose. Philosophy is the first target. Humanities scholarship in general is the second.

The system answers four questions about a draft. Each answer points at exact words.

1. Style. Which house-style rules does the text break, and where?
2. Uptake. What does a reader who has only the text take each sentence to say, to refer to, and to support? Where do independent readers differ? Where does the uptake differ from what the author intended?
3. Coherence. Read in order, does the text define its terms before it uses them, pay its promises, answer its questions and objections, support its claims, and keep its commitments consistent?
4. Validity. For each step that the text presents as following, does the conclusion follow from the stated premises under a given reading? If it does not, which situation shows the gap, and which premise closes it?

### 1.2 Division of labour

| Party | Work |
|---|---|
| language models | write syntax annotations, answer the server's questions about the text, map arguments, write logical forms |
| the server | fixes the words, derives the questions, validates every submission, evaluates rules, simulates a reader's state, searches for proofs and countermodels, writes reports |
| the owner | states intent, sets house style, gives each finding a disposition |

The server is deterministic and calls no model.

### 1.3 What the system claims

The system proves properties of declared data. Example: "under reading `b1`, step `s3` is valid".

The system never claims that a reading is the right reading of the text, and never claims that a premise is true.

A reading is a model's judgement. Sections 8 and 9 describe the constraints that make a bad reading visible. Section 4 lists what is proved and what is taken on trust.

### 1.4 Non-goals for version 1

- An authoring interface or viewer. Reports are Markdown and JSON.
- World models for fiction.
- Fact checking.
- Automatic rewriting. The system reports; a model or the owner rewrites.
- Languages other than English.
- A theory of generics, counterfactuals, vagueness or tense. These receive a declared reading (section 11.4), and the report says which reading was taken.
- Detection of machine-written text.

### 1.5 Relation to StoryLangLib

StoryLangLib (github.com/kiranandcode/StoryLangLib, MIT licence, commit `47f8343`) is the source of the approach. This project is a new repository and does not depend on it. Appendix D lists what to port and what to leave.

Four of its ideas are kept with the same intent: anchoring of every claim to exact tokens (P1, P3); completeness as the discipline (section 8); the rule that a failed check may fault the reading or the text (P10, section 9.5); and the blind check by a fresh agent (section 9), which becomes the default way to read.

Four differences are deliberate:

1. The server makes the words. A model annotates them and never transcribes them.
2. Questions come from the words and a lexicon. In StoryLangLib they come from the model's own tree.
3. A reading can record alternatives. StoryLangLib records one reading per sentence.
4. A step that claims to be deductive needs a certificate. In StoryLangLib a rule declared `strict` is believed.

## 2. Terms

| Term | Meaning |
|---|---|
| source | the draft as bytes, usually Markdown |
| block | a paragraph, heading, list item, block quotation, footnote or code block of the source |
| paragraph | a block that holds text; the unit of annotation; ids `p01`, `p02`, ... |
| token | a maximal run of source bytes that the tokenizer returns; it has byte offsets |
| word | a syntactic word; a token is one word, or two for a listed contraction (`don't` is `do` + `n't`) |
| span | a half-open range `[a, b)` of word ids inside one paragraph |
| layer | one kind of data about a paragraph or document (section 7) |
| reader | a named producer of layers: a model session, a parser, or a person |
| reading | the layers that one reader gives for one version of a document |
| obligation | a question that the server derives and that a reading must answer (section 8) |
| unit | a span with a force (assert, suppose, define, ...) and a holder (author, opponent, source) |
| proposition | a declared claim with an id and a one-sentence gloss; several units can express one proposition |
| step | an inference from premise propositions to a conclusion proposition |
| form | a formula that states a proposition in the system's logic |
| liberty | a named simplification that a form makes (section 11.4) |
| alternative | a second answer or form that a reader judges a careful reader could take |
| certificate | data that lets a small function confirm a verdict: a proof, a countermodel, a model |
| finding | one reported problem, with a check id, a span, evidence and repairs |
| disposition | what the owner decided about a finding: fixed, reading error, waived |
| profile | a description of an assumed reader: background terms and what counts as support |
| lexicon | declared word classes and triggers, as data files |
| rule, pack | a style check; a named set of style checks |
| intent sheet | the author's own statement of thesis, structure and intended referents |

## 3. Principles

Each principle is a constraint that a test can check.

- P1. The server fixes the words. Annotations refer to word ids and repeat each form. A mismatch is an error.
- P2. An annotation can answer a question. It can remove a question only for forms that the lexicon marks `narrow`, and the report counts those removals.
- P3. Every finding points at words. The server produces the quoted words in a finding from the source bytes.
- P4. Every verdict names its reading.
- P5. Verdicts have three values: yes, no, unknown. The system never reports unknown as a pass.
- P6. Search is untrusted and checking is small. A proof search, a model search, a parser and a Markdown segmenter can all be wrong. A short decidable function accepts or rejects what they return.
- P7. The server calls no model.
- P8. No partial function is on the checking path. Every function that contributes to a verdict is total, so the Lean kernel can evaluate it.
- P9. Ambiguity is data. A reader records live alternatives, and the server reports which verdicts change under them.
- P10. A finding faults the reading, the text, the lexicon or the tool. The reader protocol requires a second look at the reading before the text is blamed. The system records the decision.
- P11. Overrides are recorded. Every report lists waivers and lexicon overrides.
- P12. Cheap checks run first. A report states which checks did not run and why.
- P13. The server makes no network connection at run time.

## 4. Trust model

| Link | Produced by | Checked in the fast path by | Checked at certification by | Remains on trust |
|---|---|---|---|---|
| source bytes to tokens and words | server (`tokenize`, total) | compiled code | kernel evaluation of the coverage check, or `#guard` if that is too slow | the tokenizer rules define "word" |
| syntax rows to the same words | a reader | echo and well-formedness checks | kernel, on restated literals | the parse may be wrong |
| obligations | server, from words, lexicon, optional syntax | compiled code | kernel re-evaluates the same function | the trigger list is complete enough |
| answers discharge obligations | a reader | compiled code | kernel | the answers may be wrong |
| style verdicts | server | compiled code | kernel proves the exact list of failing rules | lexicon classes and thresholds |
| reader-state findings | server | compiled code | kernel | the reading |
| propositional validity | server (`propValid`) | compiled code | kernel, with a soundness theorem | nothing beyond the kernel |
| countermodel | server search, untrusted | evaluation by `evalFin` | kernel, with `countermodel_refutes` | nothing beyond the kernel |
| first-order proof | server tactic set, untrusted search | Lean elaboration and an axiom check | kernel; optional `lean4checker` | the Lean kernel |
| JSON files to Lean literals | generator | content hashes | `#guard`, run by Lean's evaluator | Lean's JSON parser and evaluator |
| a reading matches the prose text | readers | agreement between readers; round-trip review | not certified | model judgement |
| a reader was independent | the caller's declaration | recorded | recorded | the caller |

A certificate for a document is one sentence with its parts filled in:

> For source `<sha>`, reading `<reader>@<sha>`, lexicon `<sha>` and `baroco <version>` on Lean `<version>`: the listed checks give exactly the listed verdicts, and each verdict marked "kernel" is a theorem in `Cert.lean` that uses no axiom outside the permitted set.

## 5. How a session uses the system

Three typical uses. Tool names are from section 14.

1. A style pass on a draft. Needs no model work beyond the call.
    1. `doc_open` with the text. The result includes tier T0 style findings.
    2. Revise, then `doc_revise`. Unchanged paragraphs keep their layers.
2. An uptake check on a section.
    1. The drafting session calls `intent_put` with thesis, intended structure and any referents it knows to be delicate.
    2. The drafting session starts a fresh agent and gives it only the document handle and the instruction to act as blind reader.
    3. The fresh agent calls `blind_packet`, answers every obligation, writes units and an argument map, and calls `reading_put`.
    4. The drafting session calls `check` and `diff` (intent against uptake; or reader against reader).
    5. The drafting session triages each finding with `finding_set`, then revises the text or asks for a corrected reading.
3. A validity check on one argument.
    1. As in use 2, plus the reader (or a separate formaliser agent) adds forms for the propositions of the chosen steps.
    2. `check` with tier T4 returns, for each step, valid, invalid with a countermodel in words, or unknown; and the sensitivity of each verdict to live alternatives.

## 6. Architecture

### 6.1 Components

```
 client model (Claude Code, Claude app)
        |  MCP, stdio, revision 2026-07-28
        v
 baroco-mcp        Python, thin: tool schemas, storage, process control
        |  spawns per call; JSON on stdin and stdout
        v
 baroco            Lean executable: every check
        |  for first-order proofs and for certification only
        v
 lake env lean    elaborates server-written files against the Prose library
```

1. `Baroco`, a Lean library. All data types, validators, rule evaluators, the reader-state machine, the logic, the report builder and the certificate generator.
2. `baroco`, a Lean executable. One subcommand per tool. It reads JSON and writes JSON. It is complete without the MCP layer.
3. `baroco-mcp`, a Python package. It exposes the subcommands as MCP tools, keeps the workspace on disk, and controls child processes. It contains no checking logic.
4. The agent kit. Protocol texts, subagent definitions and a skill (section 15).
5. Fixtures and the evaluation scripts (section 17).

### 6.2 Toolchain

- Lean 4, the latest stable release at project start, pinned in `lean-toolchain`. On 2 December 2026 that is 4.36.0, released on 16 November 2026; confirm at build time. Do not pin below 4.34.0: that release fixed three soundness issues in the kernel and runtime. Core and `Std` only. No Mathlib. StoryLangLib pins 4.35.0 and requires no packages, which is evidence that core Lean is enough for this kind of code.
- Lake, with a test driver so that `lake test` runs the Lean tests.
- Python 3.11 or later, `uv`, and the official MCP SDK 2.x (`from mcp.server import MCPServer`). The 2.x line implements revision 2026-07-28. Read the SDK's current documentation before writing server code; the 1.x API differs.
- No other run-time dependency. The optional parser reader (section 9.6) is a separate extra.

### 6.3 MCP constraints

Revision 2026-07-28 removed the initialise handshake and protocol sessions, and deprecated Sampling. The design follows from that:

- Every tool call is self-contained. State lives on disk and is named by handles that the server mints and the client passes back as ordinary arguments.
- The server never asks the client for a completion.
- A long job returns a job handle. The client polls with the `job` tool. Support for the tasks extension can be added later; the Python SDK did not ship it in August 2026.
- Transport is stdio. The server implements `server/discover`.
- `tools/list` returns tools in a fixed order.
- The revision requires `resultType` on every result, and `ttlMs` and `cacheScope` on list results. The SDK is expected to set them; a test confirms it.
- Diagnostics go to stderr and to the call log. The server does not use the deprecated Logging feature.
- An invalid input returns a tool execution error whose text says how to correct it.

### 6.4 Repository layout

```
baroco/
  lakefile.toml   lean-toolchain   Baroco.lean   Main.lean
  Baroco/
    Source/    Bytes.lean  Block.lean  Token.lean  Cover.lean
    Syntax/    UD.lean  Row.lean  Wf.lean  View.lean
    Lexicon/   Lex.lean  Trigger.lean
    Oblig/     Kind.lean  Gen.lean  Discharge.lean
    Read/      Reading.lean  Chain.lean  Unit.lean  Diff.lean  Intent.lean
    State/     RState.lean  Step.lean  Probe.lean
    Arg/       Map.lean  Scheme.lean  Attack.lean  Label.lean
    Logic/     Form.lean  Parse.lean  Den.lean  Prop.lean  FinModel.lean
               Search.lean  Tactic.lean  Say.lean  Verdict.lean
    Style/     Rule.lean  Lexical.lean  Structural.lean  Discourse.lean  Pack/*.lean
    Report/    Finding.lean  Render.lean
    Cert/      Gen.lean
    Wire/      one file per JSON or text format
  BarocoTest/   Lean tests, mirroring Baroco/
  mcp/         pyproject.toml   baroco_mcp/{server,store,procs}.py   tests/
  kit/         protocols/*.md   agents/*.md   skill/SKILL.md
  lexicon/     base.json   triggers.json   common-words.txt   house.json
  profiles/    specialist.json   layperson.json   sceptic.json
  schema/      JSON Schema files for every wire format
  fixtures/    rule fixtures, argument fixtures, the worked example
  eval/        corpora and scripts for section 17
  docs/
```

### 6.5 Workspace layout

The workspace is `.baroco/` under the directory where the server starts, or the path in `BAROCO_HOME`.

```
.baroco/
  docs/<doc-id>/
    meta.json
    v001/
      source.md   blocks.json   p01.words.json ...
      syntax/<reader>/p01.conllu ...
      readings/<reader>/reading.json
      intent.json
      findings.jsonl                 append-only; dispositions are appended records
      cert/Cert.lean   cert/certificate.json
  lexicon/local.json
  log/calls.jsonl
```

- A document handle is `<doc-id>@v<nnn>`.
- Every layer file records the SHA-256 of the paragraph text and of each layer that it depends on. A layer whose dependency changed is stale. Stale layers take no part in checks, and `doc_status` lists them.
- Files are plain text and suit version control.

### 6.6 Process rules

- `baroco-mcp` spawns `baroco` once per call. Start-up cost of a Lean binary is small, so there is no daemon.
- Each child runs in its own process group with a timeout. Cancellation kills the group.
- At most one `lake env lean` job runs at a time.

### 6.7 Engineering rules

- Tests first. No check is implemented before its fixtures exist (section 17.1).
- Functions over objects. Data is plain structures. Python code is functions and dataclasses.
- No abstraction without two uses. No configuration option without a named need.
- Every Lean definition has a docstring. Every Python function has type hints and a docstring. Comments only where the code is hard.
- Documentation uses short sentences, active voice and one term per concept (approximately ASD-STE100). Documentation is updated in the same commit as the code.
- Semantic versioning in `lakefile.toml` and `pyproject.toml`, with a tag per release. Every wire format carries `"schema": "baroco/<major>.<minor>"`.
- Zero `sorry`, zero `axiom`, zero `native_decide`, zero `partial def` under `Prose/` outside `Wire/` and `Main.lean`. CI checks this with a search.

## 7. Layers

Each layer refers only to ids of the layers before it.

| Layer | Content | Made by | Tier that needs it |
|---|---|---|---|
| L0 source | bytes, blocks, inline spans, citations | server | all |
| L1 words | tokens with offsets; words | server | all |
| L2 syntax | part of speech, lemma, features, head, relation | a reader | T1; narrows some obligations |
| L3 reference | coreference chains over spans | a reader | T2 |
| L4 discourse | units, relations, answers to obligations | a reader | T2, T3 |
| L5 argument | propositions, steps, attacks, thesis | a reader | T3 |
| L6 forms | signature, formulas, liberties, alternatives | a reader | T4 |
| L7 certificates | proofs, models, countermodels | server | T4, T5 |

Tiers: T0 lexical style; T1 structural style; T2 uptake; T3 coherence; T4 validity; T5 certification.

### 7.1 L0 source

- Input is UTF-8. The server does not normalise or rewrite any character. If the text is not in Unicode NFC the server reports `SRC-NFC` as a note.
- Blocks: paragraph, heading, list item, block quotation, footnote definition, code block, HTML comment. Any other construct is reported as `SRC-UNSUPPORTED` with its byte range. Nothing is dropped without a report.
- Inline spans inside a text block: emphasis, strong emphasis, code, link, citation in pandoc form (`[@key, p. 12]`), footnote reference, inline mathematics, HTML comment. An HTML comment of the form `<!-- baroco: allow <rule-id> because <reason> -->` is a waiver for the next block (section 12.5).
- The segmenter may be written in Lean or may wrap an existing Markdown parser in Python. Either way `Cover.check` in Lean validates its output: every byte of a text block lies in exactly one token, one whitespace run or one typed inline span, and each typed span has the shape that its type allows. A segmenter error then shows as a failed check.

### 7.2 L1 words

Tokenizer rules. They follow StoryLangLib's `Token.lean` with offsets and words added.

1. Whitespace separates tokens.
2. A word token is a run of letters and digits. An apostrophe or hyphen between two word characters joins. A full stop or comma between two digits joins.
3. Any other character is a token by itself, except that a run of `-` or of `.` is one token.
4. A token splits into two words when it ends in a listed clitic: `n't`, `'s`, `'re`, `'ve`, `'ll`, `'d`, `'m` (with either apostrophe character), and `cannot` splits into `can` + `not`. The list is closed and lives in `Token.lean`.
5. Hyphenated compounds stay whole. This departs from the UD English treebanks and is deliberate: it matches what a writer counts as a word.

Records:

```json
{"schema": "baroco/0.1", "para": "p01", "sha": "<sha-256 of the block text>",
 "tokens": [{"i": 0, "form": "Every", "start": 0, "end": 5}],
 "words":  [{"w": 0, "tok": 0, "form": "Every"}]}
```

Requirements:

- `tokenize` is total. Use fuel equal to the input length.
- Prove once, for a block with no inline spans: joining each token with the whitespace before it reproduces the block text. `Cover.check` extends the guarantee to blocks with inline spans.
- The server also gives a provisional sentence split from terminal punctuation and an abbreviation list. Rules that run without syntax use it and say so. Sentences from L2 replace it when L2 exists.

### 7.3 L2 syntax

The wire format is CoNLL-U, one file per paragraph: ten tab-separated columns, sentences separated by blank lines, word ids that restart at 1 in each sentence, head 0 for the root, range lines for contractions. Models and parsers both know the format.

```
# text = Every event has a cause.
1	Every	every	DET	_	_	2	det	_	_
2	event	event	NOUN	_	Number=Sing	3	nsubj	_	_
3	has	have	VERB	_	Mood=Ind|Tense=Pres|VerbForm=Fin	0	root	_	_
4	a	a	DET	_	_	5	det	_	_
5	cause	cause	NOUN	_	Number=Sing	3	obj	_	_
6	.	.	PUNCT	_	_	3	punct	_	_
```

- Parts of speech: the 17 UPOS tags. Relations: the 37 universal relations, plus the English subtypes in `UD.lean` (`nsubj:pass`, `aux:pass`, `obl:agent`, `acl:relcl`, `nmod:poss`, `compound:prt`, and the rest of the closed list). An unknown subtype maps to its base relation with a note.
- The reader may add alternatives in the MISC column: `Alt=<head>:<relation>:<live|remote>`. Use this for attachment that a careful reader could take either way.

Validation, in order. Each failure is a finding with the word id.

| Check | Condition |
|---|---|
| `SYN-ECHO` | every FORM equals the server's word at that position |
| `SYN-COVER` | the rows cover all words of the paragraph, in order, once |
| `SYN-ROOT` | each sentence has exactly one root |
| `SYN-CYCLE` | heads form a tree |
| `SYN-LABEL` | tags and relations are in the closed lists |
| `SYN-FEAT` | every verb has `VerbForm`; every finite verb has `Tense` (warning) |
| `SYN-PUNCT` | punctuation has no dependents (warning) |
| `SYN-ESCAPE` | more than 2% of words tagged `X` or attached by `dep` (warning) |
| `SYN-NONPROJ` | a crossing arc (note) |
| `SYN-LONG` | a sentence of more than 60 words (note: parse reliability falls; consider splitting) |

Derived views, all total functions in `Syntax/View.lean`: children of a word; yield of a subtree; clause heads (a verb or copular predicate that is a root, or is attached by `ccomp`, `xcomp`, `advcl`, `acl`, `csubj`, `parataxis`, or `conj` to a clause head); subject of a clause; noun-phrase spans; passive clauses (`nsubj:pass` or `aux:pass`).

### 7.4 L3 to L6: the reading

One JSON file per reader and version. Sections may be sent in separate calls; the server merges by id. The example is an excerpt of the reading in appendix C. It omits units `u2` to `u4`, three propositions and one step.

```json
{"schema": "baroco/0.1", "doc": "essay-3f9a@v002",
 "reader": {"id": "b1", "role": "blind", "independence": "fresh", "saw": ["text", "words"]},
 "chains":  [{"id": "e1", "label": "the first cause", "kind": "abstract",
              "mentions": [{"para": "p01", "span": [16, 17]}, {"para": "p01", "span": [21, 22]}]}],
 "units":   [{"id": "u1", "para": "p01", "span": [0, 5], "force": "assert", "holder": "author",
              "ctx": "root", "props": ["P1"]}],
 "answers": {"O:p01:CONN:6":  {"type": "inference", "from": ["u1"], "to": "u2", "mode": "deductive"},
             "O:p01:REF:21":  {"type": "bound", "ante": {"para": "p01", "span": [16, 17]}},
             "O:p01:SCOPE:0": {"order": [0, 3], "alts": [{"order": [3, 0], "status": "live",
                               "why": "the next sentence needs this reading"}]}},
 "map":     {"props": {"P1": {"gloss": "Each event has some cause."}},
             "steps": [{"id": "s1", "prems": ["P1"], "concl": "C1", "mode": "deductive",
                        "marker": "O:p01:CONN:6", "ctx": "root"}],
             "attacks": [], "thesis": "C2"},
 "forms":   {"sig": {"preds": {"Event":  {"arity": 1, "say": "{0} is an event"},
                               "Causes": {"arity": 2, "say": "{0} caused {1}"}}, "consts": {}},
             "props": {"P1": {"form": "all e. Event(e) -> ex c. Causes(c, e)",
                              "alts": [{"form": "ex c. all e. Event(e) -> Causes(c, e)", "status": "live"}],
                              "liberties": ["tense-dropped"],
                              "lex": [{"sym": "Event",  "para": "p01", "span": [1, 2]},
                                      {"sym": "Causes", "para": "p01", "span": [2, 5]}]}}},
 "gist":    {"thesis": "u4", "supports": ["u1", "u3"], "unargued": ["u1", "u3"]}}
```

Closed lists:

- `force`: `assert`, `suppose`, `define`, `stipulate`, `question`, `direct`, `promise`, `recall`, `concede`, `deny`, `report`, `exemplify`, `quote`, `meta`, `aside`.
- `holder`: `author`, `reader`, an opponent id, a source id (citation key), `hypothetical`, `common`. A `report` unit also has `endorse`: `yes`, `no`, `neutral`, `unclear`.
- `ctx`: `root`, or the id of the `suppose` unit that opened the context. Contexts form a tree.
- relation `type` for a connective: `inference`, `explanation`, `condition`, `concession`, `contrast`, `temporal`, `purpose`, `elaboration`, `instance`, `restatement`, `alternative`, `addition`, `none`. `inference` means the text offers the first as a reason to accept the second. `explanation` means the text says why the second is so and takes it as given.
- step `mode`: `deductive` (the text presents the conclusion as following of necessity), `defeasible` (the text presents support).
- alternative `status`: `live`, `remote`. Each reading has one primary answer; alternatives are extra.

Validation of a reading (`READ-WF-*`): ids resolve; spans lie inside their paragraph; a unit's context exists and was opened before the unit; every proposition in a step is declared; forms parse and are closed; arities match the signature; every symbol in a form has a `lex` entry in some unit that expresses the proposition, or is marked `implicit`.

Unit coverage (`READ-COVER`): every sentence has at least one unit; when L2 exists, every clause head lies in a unit of its own or in the unit of the clause that embeds it; no two units of one reader overlap unless one contains the other.

## 8. Obligations

### 8.1 Definition

An obligation is a record `{id, kind, para, at, question, answer_type, source}`. `Oblig.gen` computes the list as a pure function of words, lexicon and, where a kind needs it, syntax. The id is `O:<para>:<KIND>:<word>` and does not change when other paragraphs change.

A reading discharges an obligation with an answer of the right type, or with `{"na": "<reason>"}` where the reason is from the closed list for that kind. The report gives the count and share of `na` answers per kind.

The lexicon marks some forms `narrow`: they raise an obligation only when L2 exists and tags them in a listed way. `that` is the main case, because most of its uses are not referential. The report counts every occurrence of a `narrow` form that raised nothing.

### 8.2 Kinds

| Kind | Trigger | Question | Answer | First in |
|---|---|---|---|---|
| `UNIT` | each sentence; each clause head when L2 exists | what is said here, with what force, by whom? | one or more units | M3 |
| `REF` | third-person pronoun forms; `this`, `these`, `those`, `such`, `the former`, `the latter`; `that` and `one` when L2 tags them pronoun or demonstrative | what does it refer to? | a chain; or `bound` with antecedent; `expletive`; `discourse` with a span range; `generic`; plus `rivals`: other candidates the reader considered | M3 |
| `CONN` | connective forms (appendix B) | which relation, between which units? | a relation with `from` and `to`; for `inference`, the premise units and the mode | M3 |
| `ATTR` | reporting verbs and frames: `according to`, `argues`, `claims`, `on this view`, `one might think`, `it is often said` | whose view is this, how far does it extend, and does the author endorse it? | holder, span range, `endorse` | M3 |
| `STANCE` | assurance and hedge words: `surely`, `clearly`, `obviously`, `of course`, `perhaps`, `seems`, `presumably` | what in the text supports the marked claim? | unit or step ids, or `none` | M3 |
| `QUEST` | a sentence that ends in `?` | is it a real question, and where is it answered? | `open` with the answering unit, or `rhetorical` with the unit it asserts | M3 |
| `PROM` | forward references: `I will argue`, `below`, `in section`, `as we shall see` | what is promised, and where is it delivered? | a gloss; the delivering unit or `outside` | M3 |
| `BACK` | back references: `as argued above`, `recall`, `as noted` | what does it point at? | a unit or span | M3 |
| `SCOPE` | two or more scope-bearing items in one sentence: universal and negative determiners, quantifier pronouns (`something`, `everyone`, `nothing`), `most`, `only`, negation, modals, `if`, attitude verbs; `a`, `an` and `some` count when a stronger item is present | which takes scope over which? | an order of word ids; alternatives | M4 |
| `MODAL` | `must`, `may`, `might`, `can`, `could`, `should`, `ought`, `necessarily`, `possibly`, `have to` | which kind of modality? | `epistemic`, `deontic`, `alethic`, `ability`, `other` | M4 |
| `QUANT` | `every`, `all`, `each`, `any`, `no`, `most`, `many`, `few`, `several`; bare plural subjects of present-tense clauses when L2 exists | how many, of what domain? | force (`all`, `most`, `typical`, `some`, `kind`) and a domain gloss | M4 |
| `NEGC` | a negation followed by `but`, `rather`, `instead`, or by a dash and a clause | was the denied claim put forward, and where? | a unit, or `nobody` | M4 |
| `TERM` | a word that the local lexicon marks `technical`, at its first use and at each use after the text distinguishes senses | which sense? | a definition unit, a sense id, or `background` | M4 |
| `DEF` | a singular definite noun phrase with no earlier mention (needs L2) | what makes it definite? | `unique` (presupposes exactly one), `bridging` with an anchor, `familiar` | M7 |
| `CMP` | a comparative with no `than` phrase | compared with what? | a span or gloss | M7 |
| `EX` | `for example`, `such as`, `consider` | which general claim does it instance? | a unit | M7 |
| `QUOTE`, `CITE` | quotation marks, block quotations, citations | who is quoted; which claim does the citation support? | source id; unit | M7 |

### 8.3 Rules of discharge

- An antecedent lies before its anaphor unless the answer says `cataphoric`.
- A `CONN` answer of type `inference` creates or names a step in the map. A step that has no marker must say `"marker": null`; the check `READ-INFER-UNMARKED` then reports it as an inference that the text does not signal.
- Two-way grounding. Every `inference` answer corresponds to a step, and every step with a marker corresponds to an `inference` answer. Every `suppose` unit has a context, and every context has a `suppose` unit.
- Undischarged obligations are findings (`OBL-OPEN`) and block tiers T3 and T4 for that paragraph.

## 9. Readers

### 9.1 Reader records

A reader has `id`, `role` (`syntax`, `blind`, `author`, `formaliser`, `parser`, `human`), `independence` (`fresh`: a new context that saw only the packet; `shared`: the drafting session; `tool`) and `saw` (what it was shown). The caller declares these. The server records them and prints them in every report.

A reading with `independence: shared` is accepted. Every finding that rests only on such a reading carries the flag `not-independent`.

### 9.2 The blind packet

`blind_packet` returns what a blind reader may see, and nothing else:

- the protocol text (section 15.1);
- the text of the requested paragraphs and the text before them;
- the word tables;
- the obligations for the requested paragraphs, with their questions;
- at level `syntax`, also the L2 rows.

The packet never contains the intent sheet, another reading, a finding, an earlier version or a file path.

### 9.3 Intent sheet

The author's side may submit, at any level of detail:

```json
{"thesis": {"gloss": "...", "at": {"para": "p07", "span": [0, 14]}},
 "claims": [{"gloss": "...", "supported_by": ["..."], "at": null}],
 "referents": {"O:p03:REF:21": {"para": "p03", "span": [4, 6]}},
 "opponents": [{"id": "humean", "paras": ["p04", "p05"]}],
 "terms": {"supervenience": "defined in p02"}}
```

### 9.4 Diff

`diff` compares two readings, or the intent sheet with a reading.

| Compared | Agreement means |
|---|---|
| `REF` answers | both give the same non-referential type; or the nearest earlier nominal mention of each answer's chain overlaps the other's in at least one word |
| `CONN`, `MODAL`, `ATTR` holder and endorsement, `QUEST` type | the same value |
| `SCOPE` | the same order of the same word ids |
| `ATTR` extent | span ranges whose overlap is at least 0.8 of the longer |
| units | spans whose overlap is at least half of the longer, with the same force and holder |
| steps | conclusions map to aligned units, and the premise sets, mapped the same way, are equal |
| thesis | the two thesis units align |

Output: an agreement rate per kind (agreed over both-answered), the list of disagreements with both answers, and findings `DIFF-<KIND>`. An obligation where any reader gave a `live` alternative also counts as contested.

### 9.5 Triage

For each finding, in this order:

1. Read the words that the finding quotes.
2. Decide whether the reading is wrong. If it is, set `reading-error` and correct the reading or ask the reader to.
3. Otherwise the text is at fault. Revise it, or set `waived` with a reason.

Only the owner or the drafting session sets dispositions. A blind reader never sees them.

When two readers with `independence: fresh` produce the same finding, the server marks it `corroborated`.

### 9.6 Limits of independence

Two instances of one model share habits of interpretation. Their agreement overstates how clear the text is to a human. The system therefore:

- labels every agreement rate with the readers that produced it;
- supports a `parser` reader: an optional extra that runs a statistical UD parser on the server's words and submits L2 rows. Disagreement between a model's rows and the parser's rows on a head is reported as `DIFF-ATTACH`, a candidate structural ambiguity;
- supports a `human` reader who answers a sample of obligations through the same `reading_put` format.

## 10. Coherence checks: the reader state

### 10.1 State

```lean
structure RState where
  defined    : List TermId                       -- terms the text has defined so far
  chains     : List ChainId                      -- referents introduced so far
  commits    : List (Holder × PropId × Bool × Ground)
  path       : List UnitId                       -- open suppositions, innermost first
  questions  : List UnitId
  promises   : List UnitId
  objections : List (PropId × UnitId)

inductive Ground | background | defined | argued (s : StepId) | sourced | exemplified | bare | supposed

def stepUnit (pr : Profile) (m : ArgMap) (s : RState) (u : Unit) : RState × List Finding
def trace    (pr : Profile) (r : Reading) : List (UnitId × RState × List Finding)
```

`trace` folds `stepUnit` over the units in text order. Both functions are total.

A profile lists background terms, the grounds that count as support, and whether a bare claim by the author is acceptable. Three profiles ship: `specialist`, `layperson` (short background list), `sceptic` (accepts only `background`, `defined`, `argued`, `sourced`).

Technical terms. `lexicon/common-words.txt` is a list of common English lemmas under an open licence. A content lemma outside it needs a decision in the local lexicon: `technical`, `proper`, `rare` or `plain`. `lexicon` with operation `audit` lists the undecided lemmas. Any reader may propose decisions with operation `put`, and the report names who decided each one. Term checks use the `technical` ones.

### 10.2 Findings

| Check | Condition | Default |
|---|---|---|
| `READ-TERM-UNDEF` | a technical term is used, is not in the profile's background, and no earlier unit defines it | error |
| `READ-TERM-LATE` | the definition comes after the first use | warn |
| `READ-TERM-CIRC` | definitions form a cycle | error |
| `READ-TERM-REDEF` | two definitions of one term whose forms are not equivalent, or whose glosses differ when there are no forms | warn |
| `READ-REF-NONE` | a `REF` answer names a chain with no earlier mention | error |
| `READ-REF-RIVAL` | a `REF` answer lists a `live` rival | warn |
| `READ-PROM-UNPAID` | a promise with no delivering unit, not marked `outside` | warn |
| `READ-BACK-MISSING` | a back reference with no target | error |
| `READ-QUEST-OPEN` | a real question with no answering unit | warn |
| `READ-CLAIM-BARE` | the author asserts a proposition whose only ground is `bare`, under this profile | note, or warn for the thesis and for premises of a step |
| `READ-INFER-UNMARKED` | a step with no marker | note |
| `READ-MARK-NOINFER` | an inference connective whose answer has no premises | warn |
| `READ-PREM-LATE` | a premise is first stated after the conclusion drawn from it | note |
| `READ-SUPP-OPEN` | a supposition that no unit discharges | warn |
| `READ-SUPP-LEAK` | a proposition established inside a supposition is used outside it as asserted | error |
| `READ-OBJ-OPEN` | an objection with no reply | warn |
| `READ-ATTR-UNCLEAR` | a `report` unit with `endorse: unclear`, or contested extent | warn |
| `READ-COMMIT-CLASH` | the author is committed to a proposition and to its denial; with forms, to a set that the logic refutes | error |
| `READ-THESIS-NONE` | the reader could name no thesis | warn |
| `READ-ORPHAN` | an asserted proposition that supports nothing, is supported by nothing, and is neither thesis nor background | note |
| `READ-BACKGROUND` | not a fault: the list of background terms that the text needs, found by removing each from the profile and re-running the trace | note |

Each finding message ends with repairs, drawn from a fixed table per check. Example for `READ-SUPP-LEAK`: "state the conditional that the supposition supports, or mark where the supposition ends".

## 11. Argument map and logic

### 11.1 Map

- Propositions: `{id, gloss, kind}` with kind `claim`, `definition`, `observation`, `value`, `other`.
- Steps: `{id, prems, concl, mode, marker, ctx, scheme?, slots?}`.
- Attacks: `{src, tgt, how, on?}` with `how` one of `rebut`, `undercut`, `undermine`, in the ASPIC+ sense. Opponent positions are steps with a holder other than the author.
- Thesis: one proposition id.

### 11.2 Schemes and labels

Port `World/Rules.lean` from StoryLangLib: the scheme list after Walton, Reed and Macagno, typed premise slots, critical questions with the attack that each brings, well-formedness of attacks, the grounded labelling of steps (`in`, `out`, `undecided`), the second labelling with one attacker for each critical question that the reader raises, thin support, bare support, shape faults, and unfilled required slots.

Two changes.

1. A step with `mode: deductive` is immune to rebuttal and undercutting only if it has a validity certificate. Without one the labelling treats it as defeasible and the server reports `ARG-STRICT-UNPROVED`. A deductive step with the verdict invalid is labelled `out` before the labelling runs.
2. Propositions have a status, computed from the step labels. A proposition that no step concludes is established under a profile when the profile accepts its ground. A proposition that at least one step concludes is established only when one of those steps is `in` and all premises of that step are established. A text that offers an argument for a claim does not get the claim for free when the argument fails.

Findings: `ARG-SHAPE` (a premise fills no slot of its scheme; more than six premises), `ARG-SLOT-OPEN` (a required slot that no premise fills), `ARG-CQ` (a critical question that the reader raises and the text leaves open), `ARG-THIN`, `ARG-BARE`, `ARG-THESIS-OUT` (the thesis is not established, under the text's own attacks or under the second labelling).

### 11.3 Formula language

Surface syntax, in ASCII so that a model can type it:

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

A name in term position is a variable if a quantifier binds it, and otherwise must be a declared constant. `box` and `dia` are accepted by the parser from the start and rejected by the checker until milestone M7.

### 11.4 Signature, lexical map, liberties

- The signature declares each predicate with its arity and a template for saying it in English (`"{0} caused {1}"`), and each constant with a name.
- The lexical map links each symbol to the words that express it. The server uses it for three things: to quote the words in findings, to detect one lemma mapped to two symbols, and to detect two readers who formalise one word differently.
- A liberty is a simplification that the form makes. The list is closed: `tense-dropped`, `domain-restricted`, `generic-as-universal`, `conditional-as-material`, `donkey-as-universal`, `definite-as-unique-existential`, `definite-as-constant`, `plural-as-distributive`, `event-reified`, `attitude-as-atom`, `vague-as-sharp`, `or-as-inclusive`, `or-as-exclusive`, `modal-dropped`, `other` (with a note; counted). Every verdict lists the liberties of the forms that it used.
- A proposition that the reader cannot state in the language has `"form": null` and a reason. Steps that use it get the verdict `unknown: unformalised`.

### 11.5 Semantics in Lean

Names are binding. Bodies are sketches.

```lean
namespace Prose.Logic

inductive Term | var (i : Nat) | const (c : Nat)            -- de Bruijn index; signature index
inductive Form
  | atom (p : Nat) (args : List Term) | eq (a b : Term) | fls
  | imp (a b : Form) | and (a b : Form) | or (a b : Form) | not (a : Form) | iff (a b : Form)
  | all (body : Form) | ex (body : Form)
  | box (m : Nat) (a : Form) | dia (m : Nat) (a : Form)

structure Model (D : Type) where
  pred  : Nat → List D → Prop
  const : Nat → D

def Form.den {D : Type} [Inhabited D] (M : Model D) : List D → Form → Prop
def Entails (Γ : List Form) (φ : Form) : Prop :=
  ∀ (D : Type) [Inhabited D] (M : Model D), (∀ γ ∈ Γ, γ.den M []) → φ.den M []

-- propositional reasoning, with every non-propositional subformula treated as a letter
def propValid (Γ : List Form) (φ : Form) : Bool
theorem propValid_sound : propValid Γ φ = true → Entails Γ φ

-- finite models: domain Fin (n+1), predicates as tables
structure FinModel where
  n : Nat
  pred  : List (Nat × List (List Nat))
  const : List Nat
def Form.evalFin (M : FinModel) : List (Fin (M.n + 1)) → Form → Bool
theorem evalFin_iff (M : FinModel) (env) (φ : Form) : φ.evalFin M env = true ↔ φ.den M.toModel env
theorem countermodel_refutes (M : FinModel) :
    (Γ.all (·.evalFin M []) && !φ.evalFin M []) = true → ¬ Entails Γ φ
theorem model_satisfies (M : FinModel) : Γ.all (·.evalFin M []) = true → ¬ Entails Γ .fls

end Prose.Logic
```

### 11.6 The verdict procedure

For a step with premises $\Gamma$ and conclusion $\varphi$, all with forms:

1. Well-formedness, as in section 7.4.
2. Consistency of $\Gamma$. Search for a finite model of $\Gamma$ (sizes 1 to `max_domain`, default 4). A model is a certificate of consistency. Otherwise try to prove `Entails Γ fls` by steps 3a and 3c. Result: consistent, inconsistent (`LOG-INCONSISTENT`: the step is valid for a trivial reason), or unknown.
3. Validity.
    - a. `propValid`. If true: valid, certificate `prop`.
    - b. Search for a finite countermodel within the same sizes and a time budget (default 2 seconds). If found: invalid, certificate the model.
    - c. Write a Lean file that states `Entails Γ φ` with literals for $\Gamma$ and $\varphi$, and try each script of a fixed, server-written tactic set in turn (default budget 20 seconds for the step). The first script that elaborates gives: valid, certificate that script. The server then runs `#print axioms` on the theorem and rejects any axiom outside `propext`, `Classical.choice`, `Quot.sound`.
    - d. Otherwise: unknown.
4. If valid. For each premise, repeat 3a and 3c without it, with a short budget. A premise that the conclusion does not need is `LOG-IDLE`. Report `LOG-CIRCULAR` when the conclusion is one of the premises, when its form equals a premise's form up to renaming of bound variables, or when the steps form a cycle.
5. If invalid. Report `LOG-GAP` at the step's marker (or at the conclusion unit when there is no marker), with the countermodel in words. For each bridge premise that the reading proposes for this step (`"bridges": [...]`), test whether $\Gamma$ plus the bridge is consistent and entails $\varphi$, and list the bridges that close the gap. A bridge that is the conditional "if all of $\Gamma$ then $\varphi$" is marked `trivial`.
6. Alternatives. For each `live` alternative form of a proposition in $\Gamma$ or of $\varphi$, substitute it alone and repeat steps 3 and 4. If the verdict changes, report `LOG-ALT` at the unit whose reading decides the matter.
7. Equivocation. For each pair of symbols in the step whose lexical maps share a lemma, identify the two symbols and repeat step 3. If the step is invalid as given and valid after the identification, report `LOG-EQUIVOC`: the step works only if the word means the same thing in both places, and the reading says that it does not.

The client supplies no Lean code. A client supplies data, and the server parses that data into literals of fixed types. The rule keeps the server simple and narrows what a hostile or careless client can reach: the kernel and runtime issues fixed in Lean 4.34.0 each needed deliberately constructed input. The tactic set lives in `Logic/Tactic.lean` behind one macro, `baroco_fo`, which tries the scripts in order. It starts as: unfold the denotation, then `grind`; unfold, then `simp_all`; unfold, introduce, and `grind` with case splitting raised. Milestone M5 measures its coverage. If coverage on the valid first-order fixtures is under 70%, add a tableau prover to `Logic/Search.lean` that emits a proof term for Lean to check. An option `--allow-client-proofs` may be added later; it must run Lean in a sandbox and compare the proved statement against a server-written restatement in a separate file.

### 11.7 Other logic checks

- `LOG-DRIFT`. When two units are mapped to one proposition by different readers, or the reading marks a unit as a restatement of another (thesis in the introduction, thesis in the conclusion), and both have forms: test entailment in both directions. Report the direction that fails: the restatement is stronger, weaker or unrelated.
- `READ-COMMIT-CLASH` with forms: run step 2 on the set of all propositions that the author asserts outside suppositions.
- `LOG-UNKNOWN`: a deductive step with no verdict. The message says which stage ended it: unformalised, search budget, or outside the supported logic.

### 11.8 Saying formulas and models in words

`Logic/Say.lean` is a total function from a form and a signature to controlled English, built from the templates. It has two uses.

- Round-trip review. `check` at T4 returns the rendering of every form. A fresh agent sees the original span and the rendering, and answers: same content, form says more, form says less, different. The agent submits the answers in a `reviews` section of `reading_put`. An answer other than "same" is reported as `LOG-ROUNDTRIP`. The rendering comes from the formula, so a formaliser's own gloss cannot hide a gap.
- Countermodels. The server names the elements, lists the atomic facts with the templates, and states which premises hold and that the conclusion fails.

### 11.9 Modal steps (M7)

Add Kripke models to `Model` and `FinModel`: a set of worlds, one accessibility relation per modality index, and predicates indexed by world. Start with propositional letters. Add quantification over a constant domain only if steps in real drafts need it. A step declares its frame conditions per index (`K`, `T`, `S4`, `S5`, `KD45`). They are assumptions of the verdict and are printed with it. Countermodel search covers finite frames. This follows the shallow-embedding method of Benzmüller and co-authors, which has been carried to Lean 4 (arXiv 2609.26806).

## 12. Style

### 12.1 Rule model

```lean
inductive Needs | words | syntax | reading | markdown
inductive Severity | ban | warn | note
structure Hit where
  para : ParaId
  span : Span
  why  : String            -- which class or pattern matched
structure Rule where
  id       : String
  needs    : List Needs
  detect   : Doc → List Hit            -- total
  budget   : Option Budget             -- for example at most 2 per document, or at most 1 per 10 clauses
  severity : Severity
```

- A rule is a Lean function plus a line of configuration. Lexical rules share one detector that takes a class name, so adding a banned phrase is a data change.
- Structural rules are one small Lean function each, with fixtures. There is no pattern language in version 1.
- A rule whose needs are not met is listed in the report as "not run", with the missing layer.
- A hit that depends on an `Alt` analysis in L2 is marked `analysis-dependent`.

### 12.2 Lexicon

```json
{"schema": "baroco/0.1",
 "cls": {"stock": ["delve", "utilize", "leverage/VERB", "robust"],
         "throat": [["it", "is", "worth", "noting"], ["importantly", ","]]},
 "trigger": {"CONN": {"therefore": {"types": ["inference"]},
                      "since": {"types": ["inference", "explanation", "temporal"]}},
             "REF":  {"that": {"narrow": "syntax"}}},
 "register": {"supervenience": "technical"}}
```

- Keys are lower-cased forms, lemmas, or `lemma/UPOS`. A list of strings is a multiword entry.
- `lexicon/base.json` holds closed classes for every text. `lexicon/house.json` holds the owner's additions. `.baroco/lexicon/local.json` holds decisions for one workspace.
- A local entry may add a class. Removing a base class from a word needs `"drop": [...]`, and every report prints the drops.
- StoryLangLib's `tools/house/base-lexicon.json` (22 classes, MIT) is the seed for the base file.

### 12.3 Audit

A rule cannot flag a word that nobody classified. `lexicon` with operation `audit` lists, for a document: content lemmas outside the common list with no register; verbs with no decision on `animate`; nouns that look like nominalisations with no decision on `nominal`. A style pack is certified for a document only when the audit list that the pack needs is empty.

### 12.4 Exemptions

Rules skip code spans, code blocks, mathematics, and the inside of quotations and block quotations, unless a rule says otherwise. Citations count as attribution for the vague-attribution rule.

### 12.5 Waivers

- In the source: `<!-- baroco: allow STY-F01 because the dashes are in a quoted title -->` before a block.
- By tool: `finding_set` with status `waived` and a reason.
- Every report lists all waivers.

### 12.6 Packs

`tropes`, `clarity`, `format`, `estimative`, `scholarly`. Appendix A has the starting catalogue with a layer and a default severity for each rule. The owner edits severities and budgets in `house.json`.

## 13. Findings and reports

```json
{"id": "F-0012", "check": "LOG-GAP", "severity": "error",
 "para": "p01", "span": [6, 7], "quote": "So",
 "message": "Sentence 2 does not follow from sentence 1 on the primary reading.",
 "evidence": {"step": "s1", "verdict": "invalid",
              "countermodel": "Two events, a and b. a caused b. b caused a. Every event has a cause. Nothing caused every event.",
              "liberties": ["tense-dropped"], "related": ["F-0013"]},
 "repairs": ["State the stronger premise and defend it.", "Drop \"So\" and argue for the second sentence separately."],
 "readers": ["b1"], "flags": [], "blame": "open", "status": "open"}
```

- `quote` is cut from the source by the server.
- `blame`: `open`, `text`, `reading`, `lexicon`, `tool`. `status`: `open`, `fixed`, `reading-error`, `waived`, `stale`.
- `findings.jsonl` is append-only. A disposition is a new record that names the finding.
- `report` renders Markdown in text order: for each paragraph, its findings with quotes; then document-level findings; then a section that lists what did not run, stale layers, `na` rates per obligation kind, readers and their independence, liberties used, waivers and lexicon drops.
- `report` with `format: argdown` exports the argument map in Argdown syntax for review in other tools (M7).

Check id prefixes: `SRC`, `SYN`, `OBL`, `DIFF`, `READ`, `ARG`, `LOG`, `STY`.

## 14. Tools

Each tool is also a `baroco` subcommand with the same JSON.

| Tool | Input | Output | From |
|---|---|---|---|
| `guide` | `topic?` | protocol and usage text; with no topic, the list of topics and the recommended first call | M1 |
| `doc_open` | `text` or `path`, `title?`, `packs?` | handle, paragraph list with word counts, T0 findings | M1 |
| `doc_revise` | handle, `text` or `path` | new handle; per paragraph: unchanged, changed, new, removed; stale layers | M1 |
| `doc_status` | handle | layers present per paragraph and reader, stale layers, open findings by tier, suggested next call | M1 |
| `words` | handle, `paras` | word tables as compact text (`id<TAB>form` per line) | M1 |
| `style_check` | handle, `packs?`, `paras?` | findings; rules not run and why | M1 |
| `lexicon` | `op`: `get`, `audit`, `put`; entries | classes; undecided lemmas; confirmation | M1 |
| `finding_set` | handle, finding id, status, reason | the appended record | M1 |
| `report` | handle, `format`, `min_severity?`, `reader?` | the report | M1 |
| `syntax_put` | handle, para, reader, CoNLL-U text | validation result; obligations that L2 added | M2 |
| `obligations` | handle, `paras?`, `kinds?` | the list | M3 |
| `blind_packet` | handle, `paras`, `level` | the packet of section 9.2 and a new reader id | M3 |
| `reading_put` | handle, reader record, any sections of a reading | validation result, undischarged obligations | M3 |
| `intent_put` | handle, intent sheet | validation result | M3 |
| `diff` | handle, `a`, `b`, `kinds?` | agreement rates, disagreements, findings | M3 |
| `check` | handle, `reader`, `tiers`, `profile?`, `steps?`, `budget?` | findings for T3 and T4; per step, verdict and certificate summary | M4, M5 |
| `reader_state` | handle, `reader`, `profile`, `at` | the state after the named unit, and what that unit changed | M4 |
| `certify` | handle, `reader` | a job handle | M6 |
| `job` | job handle | status; when done, the certificate summary | M6 |

Rules for all tools:

- Results carry structured content and a short text summary.
- A result lists at most 30 findings and gives the count of the rest. `report` gives all of them.
- A `*_put` call with the same content is idempotent.
- Every call is appended to `log/calls.jsonl` with its duration.

Performance targets on a current laptop: `doc_open` with T0 on 5,000 words in under 2 seconds; validation of a 300-word paragraph in under 1 second; `check` at T3 on 5,000 words in under 3 seconds; a propositional step in under 0.2 seconds.

## 15. Agent kit

### 15.1 Protocol texts

Served by `guide` and stored in `kit/protocols/`.

- `read-blind.md`. You have only the text. Answer every obligation. Report what a careful reader would take the words to say; do not repair the text and do not guess what the author meant. Where two readings are open to a careful reader, give both and mark the second `live`. Use `na` only with a listed reason. Open no file and call no tool outside the allowed list.
- `annotate-syntax.md`. Annotate the server's words as a UD treebank would. Repeat each form exactly. Where attachment is open, record the alternative.
- `formalise.md`. State what each unit says and no more. Declare every liberty. Never strengthen a premise to make a step valid; propose a bridge premise for the step. Give a form for the reading you marked primary and one for each live alternative.
- `triage.md`. Section 9.5.
- `revise.md`. After a change, call `doc_revise`. Only changed paragraphs need new layers. A different agent from the one that revised must produce the next blind reading.

### 15.2 Subagent definitions

`kit/agents/` holds Claude Code subagent files with YAML frontmatter (`.claude/agents/<name>.md` format). The blind reader's `tools` field lists only `mcp__baroco__guide`, `mcp__baroco__blind_packet`, `mcp__baroco__words`, `mcp__baroco__obligations` and `mcp__baroco__reading_put`, and the file sets `omitClaudeMd: true` so that project instructions do not reach it. Check the field names against the current Claude Code documentation when writing these files.

For the Claude app, the same protocol applies: the drafting session starts a fresh agent and passes it the handle and the protocol name only.

### 15.3 Skill

`kit/skill/SKILL.md` tells a session when to use each tier, the order of calls in section 5, the independence rule, and the triage order.

## 16. Certification

`certify` writes `cert/Cert.lean` and builds it with `lake env lean`.

Contents:

1. Literals for words, syntax rows, lexicon classes used, obligations, the reading, the map and the forms.
2. `#guard` lines that tie each literal to its workspace file (`include_str` and the wire parser).
3. One theorem per verdict, proved by `decide +kernel`, or by the soundness theorems of section 11.5, or by the recorded tactic script:
    - `cover_ok`, `syntax_wf`;
    - `obligations_are : Oblig.gen ... = ...` and `open_obligations : ... = []`;
    - `style_<pack> : Style.failing ... = [ ... ]`, the exact list;
    - `trace_<profile> : State.findings ... = [ ... ]`;
    - `step_<id>_valid : Entails Γ φ`, or `step_<id>_invalid : ¬ Entails Γ φ`;
    - `labels : Arg.labels ... = [ ... ]`.
4. `#print axioms` for every theorem. The generator parses the output and fails on any axiom outside the permitted three.

Then, if installed, `lean4checker --fresh` replays the module through the kernel. On Linux, `comparator` gives a stronger check against a server-written challenge file; treat that as optional and confirm its platform support before relying on it. External checkers are a second line of defence and have gaps of their own: the Lean 4.34.0 release notes record a bogus proof that an independent kernel also accepted. The first line is the rule in section 11.6 that the client supplies no Lean code.

`certificate.json` records the hashes of source, layers and lexicon, the versions of Lean and `baroco`, the theorem names with status, the axioms, and the wall time.

Notes for the builder:

- Kernel evaluation of string comparison is slow. If a paragraph's checks take more than 2 seconds in the kernel, give each lexicon class and each form a number in the generator, and compare numbers.
- Prove a theorem that states failure when a check fails (a negated statement, or an exact non-empty list). A certificate describes the document as it is.

## 17. Tests and evaluation

### 17.1 Tests

- Each style rule: at least three fixtures that fire and three that do not, written before the rule. Each check in sections 7 to 11: at least two of each.
- Lean tests are `example ... := by decide` and `#guard` on small literals, run by `lake test`.
- Each subcommand has golden tests: input JSON, expected output JSON.
- `propValid` and the countermodel search are compared with brute-force enumeration on random formulas over at most three letters and domains of at most two elements.
- The soundness theorems of section 11.5 are proofs. A release with `sorry` does not ship.
- Python tests cover storage, staleness and process control with a stub binary.
- CI runs the build, both test suites, the search for forbidden constructs (section 6.7), and the worked example of appendix C end to end.

### 17.2 Evaluation sets

| Set | Content | Measures |
|---|---|---|
| E1 | the fixtures | correctness of each check |
| E2 | at least 60 short arguments with known status, half valid, across propositional, monadic and relational forms | share with a verdict; wrong verdicts |
| E3 | 30 clean passages of 150 to 300 words; for each, one variant per applicable defect type, from eight types: a dropped premise, a quantifier shift, a sense shift, a deleted definition, a definition moved after first use, a pronoun with two candidates, a supposition never discharged, an attribution with unclear extent | detection rate per defect type; findings per 1,000 words on the clean versions |
| E4 | 40 passages of philosophy prose, read by two fresh readers and the parser; a person answers 100 sampled obligations | agreement per kind; model agreement against human agreement |
| E5 | the call log | seconds and model tokens per 1,000 words, per tier |

Write the passages for E2 and E3 or take them from sources whose licence permits it. Check each licence before committing text.

### 17.3 Thresholds

These are proposals. The owner sets them before M1.

| When | Requirement |
|---|---|
| every release | E1 passes; zero wrong verdicts on E2 |
| M2 | on 10 documents of the owner, at most 1 style hit in 10 is marked wrong |
| M3 | on E3, reference and attribution defects detected at a rate of at least 0.6; at most 4 uptake findings per 1,000 words on clean passages |
| M4 | on E3, definition, promise and supposition defects detected at a rate of at least 0.8 |
| M5 | on E2, a verdict other than unknown for at least 0.7 of items |

Pause rule: if more than half of the findings on the owner's first ten real documents receive the disposition `reading-error`, stop work on later milestones and repair the reader protocol.

## 18. Milestones

Each milestone ends with a tagged release.

- M0, skeleton. Repository, toolchain pin, CI, `baroco --version`, an MCP server that serves `guide`, the JSON Schema files for L0 and L1. Accept: `lake build` and `lake test` pass; a client lists the tools.
- M1, words and lexical style (T0). L0, L1, `Cover.check`, the lexicon, lexical rules of appendix A, findings, reports, waivers, `doc_open`, `doc_revise`, `doc_status`, `words`, `style_check`, `lexicon`, `finding_set`, `report`. Accept: the round-trip theorem for the tokenizer is proved; the worked example and three of the owner's drafts produce reports; the threshold for M2 style precision is measured for lexical rules.
- M2, syntax and structural style (T1). L2 validation, derived views, structural rules of appendix A, `syntax_put`. Accept: fixtures pass; `SYN-*` checks reject ten malformed files with the right word id.
- M3, uptake (T2). Obligation kinds marked M3, L3 and L4, reader records, `blind_packet`, `reading_put`, `intent_put`, `diff`, triage records, the agent kit. Accept: the M3 threshold; a blind reader started from the kit completes a 1,000-word document without seeing any file.
- M4, coherence (T3). Remaining obligation kinds marked M4, L5, the reader state and its findings, schemes and labels, profiles, `check` for T3, `reader_state`. Accept: the M4 threshold; the background probe lists the technical terms of a fixture exactly.
- M5, validity (T4). L6, parser for forms, `Den`, `propValid` with its proof, `FinModel` with its proofs, searches, the tactic set, the verdict procedure, `Say`, `check` for T4. Accept: the M5 threshold; appendix C gives the stated findings; coverage of the tactic set is reported.
- M6, certification (T5). `Cert/Gen.lean`, `certify`, `job`. Accept: the certificate for appendix C builds and lists only permitted axioms; a certificate for a 2,000-word document builds in under 10 minutes.
- M7, extensions, each separate: modal steps; quotation and citation checks against registered source texts; the parser reader; Argdown export; obligation kinds `DEF`, `CMP`, `EX`, `QUOTE`, `CITE`.

M1 and M3 together are the smallest version that tests the central idea. M3 does not depend on M2: obligations of the kinds marked M3 come from words and the lexicon alone. The owner can therefore ask for M3 before M2.

## 19. Risks and forecasts

Each forecast names an event, a threshold, a source that settles it and a deadline. Likelihood words follow the ICD 203 scale.

| # | Event | Likelihood | Confidence and basis |
|---|---|---|---|
| F1 | Within 30 days of M2's release, `calls.jsonl` shows `style_check` on at least 10 distinct documents | very likely (80-95%) | moderate. The checks need no model work, and the owner already keeps style rules |
| F2 | At M3's release, tier T2 detects at least 60% of the seeded reference and attribution defects in E3 | likely (55-80%) | low. Nothing has been measured on such data |
| F3 | At M5's release, at least 70% of E2 items receive a verdict other than unknown | likely (55-80%) | low. The coverage of `grind` on these problems is unmeasured |
| F4 | Within 90 days of M5's release, at least 25% of T4 findings on the owner's own drafts have the disposition `fixed` | roughly even chance (45-55%) | low. It depends on how often real paragraphs contain steps that first-order logic can state |
| F5 | When E4 is first run, the agreement rate between the two fresh readers of one model exceeds the mean agreement rate between the human sample and each of them by at least 10 percentage points | likely (55-80%) | low. If it occurs, agreement between such readers is weak evidence of clarity, and section 9.6 becomes more important |

Risks and counters:

1. Cost. In StoryLangLib's evaluation a syntax annotation of a 70-word passage took 36 to 121 seconds per call. Counter: tiers, paragraph caching by hash, T2 without L2.
2. Reading errors dominate. Counter: dispositions, corroboration, the pause rule.
3. A form flatters the text. Counter: liberties, alternatives, round-trip review from the server's rendering, bridge premises kept out of forms.
4. The drafting model learns the checker. Counter: fresh readers, the lexicon audit, counted `na` answers, the rule that a reviser does not read.
5. Growth. Counter: milestones with acceptance tests, the non-goals of section 1.4, the engineering rules of section 6.7.
6. Toolchain change. Counter: the CLI is complete without MCP; versions are pinned; the adapter is thin.

## 20. Open decisions

Defaults are chosen so that work can start. The owner may reverse any of them.

| # | Decision | Default | Alternative |
|---|---|---|---|
| 1 | New repository or fork of StoryLangLib | new repository, with ports under the MIT notice | fork and prune |
| 2 | Language of the MCP layer | Python with the official SDK | a stdio JSON-RPC loop written in Lean |
| 3 | Syntax format | UD rows over server-made words | phrase trees as in StoryLangLib |
| 4 | Client-written proof scripts | not accepted | accepted behind a flag, sandboxed |
| 5 | Logics after first-order | propositional modal logic with declared frame conditions | first-order modal; conditional logics |
| 6 | Contents and severities of the house pack | appendix A | the owner's edit |
| 7 | Background lists of the three profiles | to be written by the owner | derive from a sample of the owner's published work |
| 8 | The statistical parser reader | optional extra, off | required at T1 |
| 9 | Sources of fixtures and of the common-word list | written for the project; a list under an open licence | licensed corpora |
| 10 | Names | `Baroco`, `baroco` | check Reservoir and PyPI for clashes before publishing |

## 21. Sources

- StoryLangLib: github.com/kiranandcode/StoryLangLib. See appendix D.
- MCP revision 2026-07-28, changelog: modelcontextprotocol.io/specification/2026-07-28/changelog
- MCP Python SDK 2.x: py.sdk.modelcontextprotocol.io/whats-new/
- Lean reference, "Validating a Lean Proof": lean-lang.org/doc/reference/4.36.0/ValidatingProofs/
- Lean 4.34.0 release notes, "Kernel Soundness and Hardening": lean-lang.org/doc/reference/4.36.0-rc2/releases/v4.34.0/
- Lean 4.36.0 release notes: lean-lang.org/doc/reference/4.36.0/releases/v4.36.0/
- Comparator: reservoir.lean-lang.org/@leanprover/Comparator
- Universal Dependencies: universaldependencies.org
- Claude Code subagents: code.claude.com/docs/en/sub-agents
- Argunauts (G. Betz): huggingface.co/blog/ggbetz/argunauts-intro
- D. Fuenmayor and C. Benzmüller, "A Computational-Hermeneutic Approach for Conceptual Explicitation", arXiv 1906.06582
- Higher-order modal logic in Lean 4: arXiv 2609.26806
- FormalizedFormalLogic/Foundation: reservoir.lean-lang.org/@FormalizedFormalLogic/Foundation
- A. Kocurek and C. Pavese, "The Dynamics of Argumentative Discourse", Journal of Philosophical Logic 51(2), 413-456, published online 2021: philarchive.org/rec/PAVTDO-4
- C. Dutilh Novaes, *The Dialogical Roots of Deduction*, Cambridge University Press, 2020
- D. Walton, C. Reed and F. Macagno, *Argumentation Schemes*, Cambridge University Press, 2008; S. Modgil and H. Prakken on ASPIC+ (as cited in StoryLangLib's `docs/argument-rules.md`)
- tropes.fyi; Wikipedia, "Signs of AI writing"
- Argdown: argdown.org

## Appendix A. Starting rule catalogue

Layer codes: W words only; X needs syntax; R needs a reading; M needs Markdown structure. Budgets and severities are starting values.

The list draws on the owner's standing style rules, on tropes.fyi, on StoryLangLib's `House.lean` and `Academic.lean`, and, for the `E` rules, on the ICD 203 scale. Packs: `tropes` holds W, T, C, S01 to S09 and P01 to P03; `clarity` holds S10 to S18 and P04 to P06; `format` holds F; `estimative` holds E; `scholarly` holds Q.

| Id | Rule | Needs | Detection | Default |
|---|---|---|---|---|
| `STY-W01` | emphasis adverbs | W | class `emphasis-adverb`: quietly, deeply, fundamentally, remarkably, arguably | ban |
| `STY-W02` | stock vocabulary | W | class `stock`: delve, certainly, utilize, leverage as a verb, robust, streamline, harness | ban |
| `STY-W03` | grand nouns | W | class `grand-noun`: tapestry, landscape, paradigm, synergy, ecosystem, framework; a local entry may exempt a technical use | ban |
| `STY-W04` | "doing work" | W, X | a form of `do`, at most three words, `work`; with X, only when the subject is not a person | ban |
| `STY-W05` | force words | W | class `force-word`: press, pressure, strain; a local entry may exempt a technical use | ban |
| `STY-W06` | copula substitutes | X; W fallback | `serve as`, `stand as`; `mark` or `represent` with a predicate noun phrase | ban |
| `STY-W07` | sincerity markers | W | honestly, genuinely, frankly, "to be frank", "to be honest" | ban |
| `STY-W08` | intensifiers | W | class `intensifier`; more than 1 per 200 words | warn |
| `STY-W09` | adverb load | X | adverbs in `-ly`; more than 2 per 100 words | warn |
| `STY-S01` | denial then correction | X, R | a negation, then `but`, `rather`, `instead`, or a dash or semicolon and a clause; the `NEGC` answer says whether the denied claim was put forward | ban when nobody put it forward; warn otherwise |
| `STY-S02` | countdown of denials | W | two or more consecutive sentences that open with `Not` or `No`, then a short positive sentence | ban |
| `STY-S03` | question answered at once | W, R | a sentence ending in `?` followed by a sentence of at most 8 words; or a `QUEST` answer `rhetorical` | ban |
| `STY-S04` | repeated openings | W | three or more consecutive sentences with the same first two words | ban |
| `STY-S05` | triads and semicolon chains | X; W | coordinations of exactly three like conjuncts, more than 1 per 300 words; two or more semicolons in a sentence | warn |
| `STY-S06` | filler transitions | W | class `throat`: "it is worth noting", "it bears mentioning", importantly, interestingly, notably | ban |
| `STY-S07` | trailing participle | X | a sentence-final `advcl` headed by an `-ing` verb after a comma, where the verb is in class `significance-verb` or its object is in `vague` or `significance` | ban |
| `STY-S08` | range without a scale | X, R | "from X to Y" where the reader's answer says no scale joins X and Y | warn |
| `STY-S09` | gerund fragment | X | a sentence whose root is an `-ing` form with no finite verb, after a full sentence | ban |
| `STY-S10` | agentless passives | X | passive clauses with no `obl:agent`; more than 1 clause in 10 | warn |
| `STY-S11` | action hidden in a noun | X | subject headed by a `nominal` noun, with a `light` verb or a copula | warn |
| `STY-S12` | inanimate actor | X, R | a chain of kind object, abstract or place as subject of an `animate` verb | warn |
| `STY-S13` | late subject | X | the main subject starts 12 or more words in | warn |
| `STY-S14` | stacked asides | X | 35 or more words with a parenthetical and a relative clause | warn |
| `STY-S15` | noun stack | X | three or more nouns in a row that are not a declared term | warn |
| `STY-S16` | dramatic dash or colon | X | a complete clause, then a dash or colon, then a clause with its own subject | ban for a dash; warn for a colon |
| `STY-S17` | cleft for emphasis | X | "it is X that"; "what ... is" with a copula | warn |
| `STY-S18` | bare relative clause | X | a restrictive relative clause whose verb has nothing after its subject and the gap | warn |
| `STY-P01` | short sentences for effect | W | sentences of at most 4 words, more than 1 per 300 words; any one-sentence paragraph of at most 8 words | warn; ban |
| `STY-P02` | short abstract claim | X | a sentence of at most 6 words with a `significance` word or an abstract subject | ban |
| `STY-P03` | list written as prose | W | three or more consecutive sentences or paragraphs that open with ordinals | warn |
| `STY-P04` | closing sentence adds nothing | R | the last sentence of a paragraph of three or more introduces no chain and no proposition | warn |
| `STY-P05` | unconnected neighbours | X, R | neighbouring sentences that share no chain and no connective | warn |
| `STY-P06` | contrast with nothing | X, R | a contrast connective where the previous sentence shares no chain | warn |
| `STY-T01` | false suspense | W | "here's the kicker", "here's the thing", "here's where it gets interesting" | ban |
| `STY-T02` | classroom frame | W | "let's break this down", "let's unpack", "let's explore", "let's dive in" | ban |
| `STY-T03` | analogy frame | W | "think of it as", "it's like a" | warn |
| `STY-T04` | invitation to imagine | W | "imagine a world where" | ban |
| `STY-T05` | asserted obviousness | W, R | class `obvious`: obviously, clearly, simply, "of course", "it is clear that" | warn; ban when the `STANCE` answer is `none` |
| `STY-T06` | inflated stakes | W, X | a `significance` modifier on a `vague` noun; a `scope` modifier on a `trend` noun | ban |
| `STY-T07` | vague attribution | X, M | a `weasel` phrase, or an agentless passive of an `attribution` verb, in a sentence with no citation | ban |
| `STY-T08` | coined label | X, R | a noun phrase headed by a `problem-noun` (paradox, trap, creep, divide, vacuum, inversion) that is not a declared term; ban when it recurs with no `define` unit | warn; ban |
| `STY-T09` | hype and filler | W | classes `hype`, `filler` | ban |
| `STY-T10` | staged candour | W | "I'll be honest", "full disclosure", "I have to admit" | warn |
| `STY-F01` | em dashes | W | more than 2 per document | ban over budget |
| `STY-F02` | bold opening of a list item | M | a list item that starts with strong emphasis | ban |
| `STY-F03` | decorative characters | W | arrows, curly quotation marks, bullet characters and the rest of class `decor`, outside code and mathematics | ban |
| `STY-F04` | emphasis as structure | M | emphasis or strong emphasis at the start of a paragraph | ban |
| `STY-F05` | headings | M | any heading; off by default | warn |
| `STY-C01` | announced conclusion | W | "in conclusion", "to sum up", "in summary" | ban |
| `STY-C02` | duplicated text | W | two paragraphs that share at least half of their word 5-grams; a repeated run of 12 or more words | ban |
| `STY-C03` | point restated | R | one proposition asserted by more than 3 units outside the first and last paragraphs | warn |
| `STY-C04` | signposting at every level | R | `meta` units at more than 1 per 250 words; a paragraph that both previews and recaps | warn |
| `STY-C05` | concession dismissed | R | a `concede` unit followed by an assertion with no reply step | warn |
| `STY-C06` | stacked analogies | R | three or more consecutive `exemplify` units under the analogy scheme | warn |
| `STY-C07` | flat rhythm | W | coefficient of variation of sentence length under 0.35 over 12 or more sentences | note |
| `STY-E01` | vague likelihood word | W, R | could, may, might, possible, possibly, in an asserted unit | warn |
| `STY-E02` | mixed scale terms | W | terms from both columns of the estimative scale in one document | warn |
| `STY-E03` | likelihood and confidence together | W | a scale term and a confidence level in one sentence | warn |
| `STY-E04` | certainty word | W, R | certain, impossible, definitely, undoubtedly, in an asserted unit | warn |
| `STY-Q01` | quotation with no source | M, R | a quotation whose `QUOTE` answer names no source | ban |
| `STY-Q02` | quotation not found in its source | M | the quoted words do not occur in the registered source text (M7) | ban |
| `STY-Q03` | quotation with no locator | M | a citation for a direct quotation with no page or section | warn |

Not covered in version 1, with the reason: one metaphor carried through a whole piece (needs figurative uses to be tagged); tone; what a piece should leave out.

## Appendix B. Starting triggers

| Kind | Forms |
|---|---|
| `CONN`, inference | therefore, thus, hence, so, consequently, accordingly, "it follows that", "which shows that", "this means that" |
| `CONN`, reason | because, since, for (`narrow`), as (`narrow`), "given that", "in view of" |
| `CONN`, condition | if, unless, "only if", "provided that", whether, otherwise |
| `CONN`, contrast and concession | but, however, yet, although, though, whereas, while, nevertheless, still, "even if", "on the other hand" |
| `CONN`, other | then, moreover, furthermore, also, "that is", "in other words", "for example", before, after, until (the last three `narrow`) |
| `REF` | he, him, his, she, her, hers, it, its, they, them, their, theirs, the reflexives; this, these, those, such; "the former", "the latter"; that, one (`narrow`) |
| `ATTR` | "according to", argues, claims, holds, maintains, thinks, believes, suggests, objects, replies, "on this view", "on X's account", "one might think", "it is often said", "the thought is" |
| `STANCE` | surely, clearly, obviously, evidently, plainly, certainly, "of course", "no doubt", perhaps, presumably, seems, appears, apparently, arguably |
| `PROM` | "I will argue", "I shall argue", "I will show", below, "in what follows", "as we shall see", "in section", later |
| `BACK` | above, "as argued", "as noted", "as we saw", recall, earlier, "to repeat" |
| `MODAL` | must, may, might, can, could, should, ought, "have to", "has to", necessarily, possibly |
| `QUANT` | every, all, each, any, no, most, many, few, several, "a few", "almost all" |
| scope-bearing, for `SCOPE` | the `QUANT` list; something, someone, anything, anyone, everything, everyone, nothing, no one; not, never; only; the `MODAL` list; if; a, an, some (weak) |

## Appendix C. Worked example

Source, one paragraph:

> Every event has a cause. So there is something that caused every event. If something caused every event, it existed before anything else. Therefore something existed before anything else.

Words, by id:

```
0 Every  1 event  2 has  3 a  4 cause  5 .
6 So  7 there  8 is  9 something  10 that  11 caused  12 every  13 event  14 .
15 If  16 something  17 caused  18 every  19 event  20 ,  21 it  22 existed  23 before  24 anything  25 else  26 .
27 Therefore  28 something  29 existed  30 before  31 anything  32 else  33 .
```

Obligations from words alone (15 in all; the three `QUANT` obligations at words 0, 12 and 18 are left out below). `that` (10) and `before` (23, 30) are `narrow` forms and raise nothing without syntax; the report counts three such occurrences.

| Obligation | Answer by reader `b1` |
|---|---|
| `UNIT` sentence 1 | `u1` = [0, 5), assert, author, proposition `P1` |
| `UNIT` sentence 2 | `u2` = [7, 14), assert, author, `C1` |
| `UNIT` sentence 3 | `u3` = [15, 26), assert, author, `P2` |
| `UNIT` sentence 4 | `u4` = [28, 33), assert, author, `C2` |
| `CONN` 6 "So" | inference from `u1` to `u2`, deductive: step `s1` |
| `CONN` 15 "If" | condition inside `u3`: antecedent [16, 20), consequent [21, 26) |
| `CONN` 27 "Therefore" | inference from `u2`, `u3` to `u4`, deductive: step `s2` |
| `REF` 21 "it" | bound by "something" [16, 17) |
| `SCOPE` sentence 1 (0, 3) | "Every" over "a"; alternative "a" over "Every", live: the next sentence reads it so |
| `SCOPE` sentence 2 (9, 12) | "something" over "every"; alternative remote |
| `SCOPE` sentence 3 | "If" over the rest; in the antecedent, "something" over "every" |
| `SCOPE` sentence 4 (28, 31) | "something" over "anything" |

Forms:

```
P1  primary   all e. Event(e) -> ex c. Causes(c, e)
P1  alt       ex c. all e. Event(e) -> Causes(c, e)                      (live)
C1            ex c. all e. Event(e) -> Causes(c, e)
P2            all c. (all e. Event(e) -> Causes(c, e)) -> all y. y != c -> Before(c, y)
C2            ex x. all y. y != x -> Before(x, y)
```

Liberties: `tense-dropped` on all four; `donkey-as-universal` and `conditional-as-material` on `P2`.

Verdicts:

- `s1`, primary reading of `P1`: invalid. Countermodel with two elements a and b: both are events; a caused b; b caused a. Each event has a cause, and nothing caused every event. No one-element countermodel exists.
- `s1`, alternative reading of `P1`: valid, and the premise is then the conclusion (`LOG-CIRCULAR`).
- `s2`: valid. From `C1` take the thing that caused every event; `P2` applied to it gives `C2`.
- Consistency: `P1`, `P2` have a model.

Findings in the report:

1. `LOG-GAP`, error, at [6, 7) "So". Sentence 2 does not follow from sentence 1 on the primary reading. The report prints the two-event situation. Repairs: state and defend the stronger premise; or drop "So" and argue for sentence 2 separately.
2. `LOG-ALT`, warn, at [0, 5) "Every event has a cause". The step becomes valid if this sentence is read as: one thing caused every event. The reader marked that reading live.
3. `LOG-CIRCULAR`, note, at [7, 14). On the reading that makes the step valid, sentence 2 repeats sentence 1.
4. `ARG-THESIS-OUT`, error, at [28, 33). The thesis rests on `C1`, and the only step that concludes `C1` is out.
5. `READ-CLAIM-BARE`, warn under profile `sceptic`, at [0, 5) and [15, 26). The two premises rest on the author's word.

Certificate theorems for this paragraph (sketch):

```lean
theorem p01_s1_invalid   : ¬ Entails [P1] C1      := countermodel_refutes m1 (by decide +kernel)
theorem p01_s1_alt_valid : Entails [P1alt] C1     := propValid_sound (by decide +kernel)
theorem p01_s2_valid     : Entails [C1, P2] C2    := by baroco_fo
```

This example is a fixture. CI runs it from source text to report.

## Appendix D. What to port from StoryLangLib

Paths are in that repository. Keep the MIT notice with any ported code.

| Source | Take | Leave |
|---|---|---|
| `LangLib/Token.lean` | the tokenizer rules | the `partial` implementation |
| `LangLib/Diff.lean`, `Check.lean` | the edit report for a failed echo; the shape of a check result | |
| `LangLib/Refs.lean` | the pronoun series table; the anaphoric and cataphoric classification | the single-series entity table |
| `LangLib/Json.lean` | the lesson that a flat format suits models better than nesting | the nested tree format |
| `LangLib/World/Domain.lean` | `Valid` with a Boolean mirror and an `iff` theorem; `Tri`; `firstFailure`; `Plausible` with listed assumptions | events and clocks |
| `LangLib/World/Argument.lean` | the move set as unit forces; use before definition; promises; denial of what nobody put forward; the background probes | numeric credence |
| `LangLib/World/Rules.lean` | all of it, with the two changes in section 11.2 | |
| `LangLib/World/Mystery.lean` | the fair-play condition: a conclusion must follow from what the reader has been shown | |
| `LangLib/World/Cause.lean` | remove a part and re-run: the idle-premise test | |
| `LangLib/Story/DL.lean` | the certificate checker with a soundness theorem, as a model for section 11.5 | the logic itself, unless value-ranked defeat is wanted later |
| `LangLib/Studio/Complete.lean` | completeness of clauses, connectives and modifiers; derivations as trees for explanation | clause detection that depends on the tree alone |
| `LangLib/Studio/Load.lean` | the layout of generated proof files: literals, guards, bundled theorems | |
| `LangLib/Style/Core.lean`, `Academic.lean`, `House.lean` | the rule definitions; the declared lexicon; rules stated as bounds and ratios by cross-multiplication | sentence-level locations; fiction rules; the partial tree readers |
| `tools/house/base-lexicon.json`, `certify.py` | the closed classes; the audit of undecided words; printed overrides | |
| `studio/freshness.py`, `procs.py` | hash stamps; process groups, timeouts, one Lean job at a time | |
| `studio/studio_mcp.py` | refusal of "done" while checks fail, with a recorded override | the request queue |
| `eval/analyze.py` | agreement measures between annotators | |
| `docs/lit-linguistic-encoding.md` | the recommended encoding, which section 7 follows | |
