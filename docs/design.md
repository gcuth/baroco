# Design

This document explains what baroco is for, what it does and does not claim, and how it is put together. For how to use the tools, read the [manual](../kit/usage.md).

## Purpose

baroco helps a writer and a language model check a draft of argumentative prose. Philosophy is the first target; scholarly writing in the humanities is the second.

It answers four questions about a draft, and every answer points at exact words.

1. Style: which house-style rules does the text break, and where?
2. Uptake: what does a reader who has only the text take each sentence to say, to refer to and to support? Where do independent readers differ, and where does their reading differ from what the author intended?
3. Coherence: read in order, does the text define its terms before it uses them, keep its promises, answer its questions and objections, support its claims, and keep its commitments consistent?
4. Validity: where the text presents a conclusion as following from premises, does it follow? If not, what situation shows the gap, and which premise would close it?

## Who does what

| Party | Work |
|---|---|
| Language models | annotate syntax, answer the server's questions about the text, map the argument, write logical forms |
| The server | fixes the words, derives the questions, validates every submission, evaluates the rules, simulates a reader's state, searches for proofs and countermodels, writes reports |
| The owner | states intent, sets house style, decides what to do about each finding |

The server is deterministic. It calls no model and makes no network connection.

## What baroco claims

baroco proves properties of declared data, such as "under reading `b1`, step `s3` is valid".

It never claims that a reading is the right reading of the text, and never claims that a premise is true. A reading is a model's judgement. The design makes a bad reading visible (the server asks the questions, readers work independently, alternatives are recorded, forms are reviewed against the words) but it cannot make a reading correct.

Out of scope: an authoring interface, fact checking, automatic rewriting, fiction, languages other than English, and detection of machine-written text. baroco has no theory of generics, counterfactuals, vagueness or tense; a form that simplifies one of these must declare the simplification (a *liberty*), and every verdict lists the liberties it rests on.

## Vocabulary

| Term | Meaning |
|---|---|
| source | the draft as bytes, in Markdown |
| block | a paragraph, heading, list item, block quotation, footnote or code block of the source |
| paragraph | a block that holds text; the unit of annotation, with ids `p01`, `p02`, … |
| token | a maximal run of source bytes that the tokenizer returns, with byte offsets |
| word | a syntactic word; a token is one word, or two for a contraction (`don't` is `do` + `n't`) |
| span | a half-open range `[a, b)` of word numbers inside one paragraph |
| layer | one kind of data about a paragraph or document |
| reader | a named producer of layers: a model session, a parser or a person |
| reading | everything one reader says about one version of a document |
| obligation | a question that the server derives from the text and that a reading must answer |
| unit | a span that does one thing: it has a force (assert, suppose, define, …) and a holder (the author, an opponent, a source) |
| proposition | a claim with an id and a one-sentence gloss; several units can express one proposition |
| step | an inference from premise propositions to a conclusion proposition |
| form | a formula that states a proposition in baroco's logic |
| liberty | a named simplification that a form makes |
| alternative | a second answer or form that a careful reader could also take; `live` or `remote` |
| finding | one reported problem: a check id, a span, a message, evidence and repairs |
| decision | what the owner decided about a finding: fixed, a reading error, or waived |
| profile | an assumed reader: the terms they know and what they accept as support |
| lexicon | word classes and triggers, kept as data files |
| rule, pack | a style check; a named set of style checks |
| intent sheet | the author's own statement of thesis, claims and intended referents |
| certificate | a Lean file that restates the results of the checks as theorems |

## Layers and tiers

Data about a document is organised in layers. Each layer refers only to the layers before it.

| Layer | Content | Made by |
|---|---|---|
| L0 source | bytes, blocks, inline spans, citations | the server |
| L1 words | tokens with offsets; words | the server |
| L2 syntax | lemma, part of speech, features, head and relation of each word | a reader |
| L3 reference | chains: the things the text refers to, and where | a reader |
| L4 discourse | units, and the answers to the obligations | a reader |
| L5 argument | propositions, steps, attacks, a thesis | a reader |
| L6 forms | a signature, formulas, liberties, alternatives | a reader |
| L7 certificates | proofs, models, countermodels | the server |

Checks are grouped in tiers. Cheap tiers run first, and a later tier needs more from a reader.

| Tier | Checks | Needs |
|---|---|---|
| T0 | lexical style: rules over the words and the Markdown structure | the text |
| T1 | structural style: rules over sentences and dependency trees | a syntax annotation (L2) |
| T2 | uptake: what the text says to a reader who does not know the author's intent | a reading (L3, L4); optionally an intent sheet |
| T3 | coherence, for an assumed reader | a reading with an argument map (L5), and a profile |
| T4 | validity of each step that the text presents as necessary | the forms of the propositions (L6) |
| T5 | certification: the results restated as Lean theorems | a reading; T4 first, for the verdicts |

T2 does not need T1: most obligations come from the words and the lexicon alone. T3 and T4 need the reading that T2 collects.

## Principles

Each principle is a constraint that a test can check.

| | Principle | In practice |
|---|---|---|
| P1 | The server fixes the words. | Annotations refer to word numbers and repeat each form. A mismatch is an error. |
| P2 | An annotation can answer a question, not remove one. | The only exception is a form that the lexicon marks `narrow`, and the report counts those removals. |
| P3 | Every finding points at words. | The server cuts the quoted words from the source bytes. |
| P4 | Every verdict names its reading. | |
| P5 | Verdicts have three values: yes, no, unknown. | Unknown is never reported as a pass. |
| P6 | Search is untrusted and checking is small. | A proof search, a model search, a parser and a Markdown segmenter can all be wrong. A short decidable function accepts or rejects what they return. |
| P7 | The server calls no model. | |
| P8 | No partial function is on the checking path. | Every function that contributes to a verdict is total, so the Lean kernel can evaluate it. |
| P9 | Ambiguity is data. | A reader records live alternatives, and the server reports which verdicts change under them. |
| P10 | A finding faults the reading, the text, the lexicon or the tool. | The reader's work is checked before the text is blamed, and the decision is recorded. |
| P11 | Overrides are recorded. | Every report lists waivers and lexicon overrides. |
| P12 | Cheap checks run first. | A report states which checks did not run, and why. |
| P13 | The server makes no network connection. | |

## Trust model

What is produced by whom, what checks it, and what is still taken on trust.

| Link | Produced by | Checked on the fast path by | Checked in a certificate by | Remains on trust |
|---|---|---|---|---|
| source bytes to tokens and words | the server (`tokenize`, total) | compiled code | the kernel, which evaluates the coverage check | the tokenizer rules define "word" |
| syntax rows to the same words | a reader | echo and well-formedness checks | the kernel, on restated literals | the parse may be wrong |
| obligations | the server, from words, lexicon and optional syntax | compiled code | the kernel, which evaluates the same function | the trigger list is complete enough |
| answers discharge obligations | a reader | compiled code | the kernel | the answers may be wrong |
| style verdicts | the server | compiled code | the kernel, which proves the exact list of failing rules | lexicon classes and thresholds |
| reader-state findings | the server | compiled code | the kernel | the reading |
| propositional validity | the server (`propValid`) | compiled code | the kernel, with a soundness theorem | nothing beyond the kernel |
| countermodel | a search, untrusted | evaluation by `evalFin` | the kernel, with `countermodel_refutes` | nothing beyond the kernel |
| first-order proof | a fixed tactic set, untrusted | Lean elaboration and an axiom check | the kernel, then a replay by `leanchecker` | the Lean kernel |
| workspace files to Lean literals | the certificate generator | content hashes | `#guard` lines, run by Lean's evaluator | Lean's JSON parser and evaluator |
| a reading matches the prose | readers | agreement between readers; round-trip review of forms | not certified | model judgement |
| a reader was independent | the caller's declaration | recorded | recorded | the caller |

A client supplies data, never Lean code. The server parses that data into literals of fixed types and writes every proof file and certificate itself.

### What is proved in the library

These theorems are part of `Baroco`. `BarocoTest/Audit.lean` checks that each uses only the three permitted axioms.

| Theorem | Statement |
|---|---|
| `Source.pieces_flatten`, `tokenize_forms`, `tokenize_slice` | The tokenizer only groups characters: the pieces of a text, joined, are the text; the tokens are its non-whitespace pieces; and each token is the slice of the text at its byte offsets. |
| `sortBy_perm` | The sort that puts findings in text order only reorders: it drops, adds and changes nothing. |
| `Logic.propValid_sound` | A step that the truth table accepts is valid: its premises entail its conclusion in every model. |
| `Logic.evalFin_iff` | The computed truth value of a form in a finite model is its truth in that model. |
| `Logic.countermodel_refutes`, `model_satisfies` | A finite model with true premises and a false conclusion refutes a step; a finite model of the premises shows them consistent. |
| `Logic.Search.satisfy_sound`, `countermodel_sound` | Whatever the search returns really is a model, or a countermodel. |
| `Logic.resultOf_invalid`, `resultOf_table`, `resultOf_consistent`, `resultOf_inconsistent` | The verdict procedure is sound wherever it does not rely on a run of Lean: `invalid` means not valid, `valid` by truth table means valid, and likewise for consistency. |
| `Logic.needOf_idle`, `needOf_needed` | A premise reported idle is idle; a premise reported needed is needed. |
| `Logic.modalEntails_of_entails`, `countermodel_refutes_modal` | The translation of a modal step into first-order logic is correct in both directions that matter: a proof of the translation proves the modal step, and a finite countermodel of the translation refutes it. |

A verdict of `valid` that comes from the tactic set has no theorem in the library. Lean checks that step's proof file in a run of its own, and a certificate proves the step again.

A certificate for a document is one sentence with its parts filled in:

> For source `<sha>`, reading `<reader>@<sha>`, lexicon `<sha>` and `baroco <version>` on Lean `<version>`: the listed checks give exactly the listed results, and each result is a theorem that uses no axiom outside `propext`, `Classical.choice` and `Quot.sound`.

[certificate.md](certificate.md) describes the file, how to make one and how to read it.

## Architecture

```
 client model (Claude Code, Claude app)
        |  MCP over stdio
        v
 baroco-mcp       Python, thin: tool schemas, the workspace, child processes
        |  one process per call; JSON on stdin and stdout
        v
 baroco           Lean executable: every check
        |  only for first-order proofs and certificates
        v
 lake env lean    elaborates server-written files against the Baroco library
```

- `Baroco` is a Lean library: the data types, validators, rule evaluators, the reader-state machine, the logic, the report builder and the certificate generator. It uses Lean core and `Std` only.
- `baroco` is a Lean executable with one subcommand per tool. A subcommand is a pure function: it reads one JSON request from standard input and writes one JSON response to standard output. It reads and writes no file and starts no process.
- `baroco-mcp` is a Python package that exposes each subcommand as an MCP tool of the same name, keeps the workspace on disk, and runs child processes. It makes no decision about a check.
- The agent kit in `kit/` holds the manual and the protocol texts that the `guide` tool serves, subagent definitions and a skill.

Because the executable is pure, a tool call is: read from the workspace what the subcommand needs, send one request, store what the response returns for the workspace, and return the rest to the client. The executable computes every SHA-256 stamp, so a record is complete when it leaves the executable, and Python only compares stamps.

### Process rules

- The server starts the executable once per call. A Lean binary starts quickly, so there is no daemon.
- Each child runs in its own process group with a time limit: 20 seconds for the proof of a step (the caller can raise it), 10 minutes for a certificate, 10 minutes for its kernel replay.
- At most one Lean job runs at a time.
- Every tool call is self-contained. State lives on disk, named by handles that the server mints and the client passes back.
- A certificate run outlives the call that starts it: `certify` returns a job handle, and `job` reports its state.
- An invalid input returns a tool error whose text says how to correct it. Diagnostics go to standard error and to the call log.

### Command line

```sh
baroco --version
baroco --help                                   # lists the subcommands
baroco <subcommand> < request.json > response.json
```

| Exit code | Meaning | Standard output |
|---|---|---|
| 0 | a result | the response, on one line |
| 2 | a rejected request | `{"schema": …, "error": {"code": …, "message": …}}`; the message says how to correct the request |
| 64 | an unusable command line | nothing; usage is on standard error |

Every request and response carries `"schema": "baroco/0.1"`. Every response has a `text` field written for a reader; the other fields hold the same data in structured form. `schema/` has a JSON Schema file for each format.

A subcommand that works on a document takes the source text and the layer records in its request. The MCP server supplies them from the workspace, which is why its tools take only a handle.

### Workspace

The server keeps its files in `.baroco/` under the directory where it starts, or in the directory named by `BAROCO_HOME`.

```
.baroco/
  docs/<doc-id>/
    meta.json                      id and title of the document
    v001/
      source.md                    the source, byte for byte
      blocks.json                  L0
      p01.words.json …             L1, one file per paragraph
      syntax/<reader>/p01.conllu … L2: one reader's annotation of one paragraph
      readings/<reader>/reading.json   L3–L6: one reader's reading
      intent.json                  the intent sheet
      findings.jsonl               findings and decisions; append-only
      cert/                        the certificate file, its job and its result
    v002/ …
    proofs/<sha>.lean, <sha>.json  proof files of steps, and the record of each run
  lexicon/local.json               lexicon decisions for this workspace
  sources/<key>.txt                registered source texts, by citation key
  log/calls.jsonl                  one record per tool call
```

- A handle such as `essay-3f9a@v001` names one version of a document. A job handle adds `#` and eight hex digits.
- The source, blocks and words of a version never change, and readers add their layers to the latest version only. `doc_revise` writes a new version in one step and carries forward every layer whose paragraph did not change.
- Each record carries the SHA-256 of the text it describes. A record whose text has changed is *stale*; stale layers take no part in a check, and `doc_status` lists them.
- Files are indented JSON and CoNLL-U text, so a workspace suits version control.

## Limits

These are properties of the design, not defects to be fixed in passing.

- Readers of one model share habits. When two instances of the same model agree, the text is not thereby clear to a person. Every agreement rate is labelled with the readers that produced it; a statistical parser and a human reader can be added as further readers, and `DIFF-ATTACH` reports where a parser and a model attach a word differently.
- Independence is declared, not verified. The server records what a reader says it saw. It cannot see what a caller tells a subagent.
- Search is bounded: the countermodel search covers domains of up to four elements. An invalid step that only an infinite model refutes gets `unknown`, never `valid`.
- Proof search is a fixed tactic set. A valid step that the tactics cannot prove gets `unknown`.
- Modal logic is propositional: a modal step whose forms use terms, equality or quantifiers gets `unknown`.
- Certificates are slow: the kernel evaluates every check. A 2,000-word text takes about three minutes; texts much beyond 3,000 words exceed the ten-minute limit and must be certified in parts.
- English only, and a subset of Markdown. Constructs outside the subset are reported (`SRC-UNSUPPORTED`), never silently skipped.

## Sources

The approach comes from [StoryLangLib](https://github.com/kiranandcode/StoryLangLib) (MIT licence, commit `47f8343`). Ported material keeps its notice (`LICENSES/StoryLangLib.txt`), and each ported file names its source.

baroco keeps four of its ideas:

- every claim is anchored to exact tokens;
- completeness is the discipline: every question must be answered;
- a failed check may fault the reading and not the text;
- a fresh agent reads blind.

It differs in four ways:

- the server makes the words, and a model only annotates them;
- questions come from the words and a lexicon, not from the model's own tree;
- a reading can record alternatives;
- a step that claims to be deductive needs a certificate.

Further sources:

- Universal Dependencies: universaldependencies.org
- D. Walton, C. Reed and F. Macagno, *Argumentation Schemes*, Cambridge University Press, 2008
- S. Modgil and H. Prakken on ASPIC+; P. M. Dung (1995) and M. Caminada (2006) on grounded labelling
- D. Fuenmayor and C. Benzmüller, "A Computational-Hermeneutic Approach for Conceptual Explicitation", arXiv 1906.06582
- A. Kocurek and C. Pavese, "The Dynamics of Argumentative Discourse", *Journal of Philosophical Logic* 51(2), 413–456
- C. Dutilh Novaes, *The Dialogical Roots of Deduction*, Cambridge University Press, 2020
- Lean reference, "Validating a Lean Proof": lean-lang.org/doc/reference/4.36.0/ValidatingProofs/
- Argdown: argdown.org
- ICD 203, for the estimative scale used by the `estimative` rule pack
- tropes.fyi and Wikipedia, "Signs of AI writing", for the `tropes` rule pack
