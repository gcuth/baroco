# Evaluation

This directory has the evaluation sets of the specification, section 17.2, and their scripts. This build has the sets E2, E3 and E4.

## E2: arguments with a known status

The set shows how frequently the checks of tier T4 give a verdict, and that a verdict is never wrong.

- `corpora/e2/arguments.json` has 62 short arguments: 32 are valid, and 30 are not. The arguments were written for this project. Most of them are standard forms of a textbook of logic, such as modus ponens, the syllogism Baroco, and the quantifier shift.
- An argument has its text (`text`: a sentence for each premise, and then the conclusion), its forms (`premises` and `conclusion`, in the language of the forms), the signature of the forms (`sig`), its status (`status`: `valid` or `invalid`), and its class.
- The classes are those of the specification: `propositional` (20 arguments: forms with no quantifier and no term), `monadic` (21: forms with predicates of one argument) and `relational` (21: forms with a relation or with identity). Each class has valid and invalid arguments.
- One argument, `r20`, is not valid, and only a situation with no last thing refutes it: each number is smaller than some number, the relation is transitive, and no number is smaller than itself. The search reads situations with 4 things at most, so the checks cannot give this argument a verdict. It is in the set to show the limit.

Run each command from the root of the repository, after `lake build`.

1. `uv run --project mcp python eval/e2.py check` reads the set and prints its size, or its faults.
2. `uv run --project mcp python eval/e2.py measure WORKSPACE` gives each argument to the tools of the server as a document of the workspace directory `WORKSPACE`, with a reading: a unit for each sentence, a proposition for each unit, one step from the premises to the conclusion, and the forms of the set. It calls `check` with the tier T4, which runs Lean on the proof file of each step that needs a proof. This takes about 20 seconds.

```
E2: 62 arguments, 32 valid and 30 invalid.
With a verdict: 61 of 62 (0.98). The threshold of milestone M5 is 0.70: met.
By class: propositional 20 of 20 (1.00); monadic 21 of 21 (1.00); relational 20 of 21 (0.95).
Wrong verdicts: 0.
Tactic set: a proof for 22 of 22 (1.00) of the valid arguments that the truth table does not show. Under 0.70, the specification asks for a tableau prover.
No verdict: r20 (budget).
```

These numbers are results: they are the measures of this build with Lean 4.36.0. `mcp/tests/test_eval_e2.py` runs the measure with each run of the checks of the project, and it holds the two conditions of the specification, section 17.3: no wrong verdict, and a verdict for 0.7 of the arguments at least.

- A verdict is `valid` with the truth table or with a proof that Lean checked, `invalid` with a countermodel, or `unknown`. A wrong verdict is a verdict other than `unknown` that is not the status of the argument. The checks give `valid` only with a certificate and `invalid` only with a countermodel, so a wrong verdict shows a fault of the set or of the build.
- The coverage of the tactic set is the share of the valid arguments with a proof, among those that the truth table does not show. The specification, section 11.6, asks for a tableau prover if this share is under 0.7. It is 1.00 for this set, so this build has no tableau prover.
- The set is small, and its arguments are short. A text with long forms can need more than the tactic set finds.

## E3: seeded defects

The set shows how frequently the checks find a defect that is known to be in a text.

- `corpora/e3/01.md` to `corpora/e3/30.md` are 30 clean passages of argumentative prose. Each has 150 to 300 words in two paragraphs. Each has a definition, a view of a named person, a supposition and an inference. The passages were written for this project, and the persons in them are not real.
- `corpora/e3/variants.json` has the variants. A variant is a passage with a small change that puts one defect into the text.
- `corpora/e3/terms.json` has the term of each passage: the word of the term that the passage defines, such as `coerced` for the first passage. The checks of the definitions read the words with the register `technical` in the lexicon, so `prepare` gives this register to each of the 30 words. The term of a passage is a word of no other passage.

An entry of `variants.json`:

```json
{"passage": "01",
 "defect": "ambiguous-pronoun",
 "edits": [{"old": "the robber would acquire a claim to the money",
            "new": "he would acquire a claim to the money"}],
 "sites": ["[[he]] would acquire a claim to the money"]}
```

- `edits`: the text `old` is in the passage one time, and the text `new` takes its place.
- `sites`: the places of the defect. A place is some words of the variant that are in its text one time, with `[[` and `]]` around the words at which a check must give its finding.

| Defect type | The change | The places | A detection is a finding of |
|---|---|---|---|
| `ambiguous-pronoun` | a noun phrase becomes a pronoun, and the text before it has two things that the pronoun can refer to | the pronoun | `DIFF-REF` |
| `unclear-attribution` | the words that give a sentence to a named person go, so the sentence can be a claim of this person or a claim of the author | the word of the attribution before the sentence, and the sentence | `DIFF-ATTR`, `DIFF-UNIT` |
| `deleted-definition` | the sentence that defines the term of the passage goes | the first use of the term | `READ-TERM-UNDEF`, `READ-TERM-LATE` |
| `late-definition` | the sentence that defines the term comes after the first use of the term: at the end of the first paragraph or, where the term is first used in the second paragraph, at the end of the text | the first use of the term | `READ-TERM-LATE`, `READ-TERM-UNDEF` |
| `open-supposition` | the end of the text goes: the sentences that draw a conclusion from the case that the text supposes | each sentence that supposes | `READ-SUPP-OPEN` |
| `unkept-promise` | the first paragraph gets one sentence more, which promises a thing that the text does not do: `I will show that ...` or `I will argue that ...` | the words that promise | `READ-PROM-UNPAID` |
| `dropped-premise` | a sentence goes that an inference of the passage needs: a premise | the sentence of the conclusion that does not follow any more | `LOG-GAP` |
| `quantifier-shift` | a claim about each thing becomes a claim about some things or about most things, a claim about some things becomes a claim about each thing, or a claim loses the words that make it a claim about two different things | the sentence that changed, and the sentence of the conclusion that does not follow any more | `LOG-GAP`, `LOG-ALT` |
| `sense-shift` | a sentence of an inference uses a word of the inference in a second sense: `doing wrong` and `was wrong about the sum`, `a claim that is true` and `true to her friends` | the sentence that changed, and the sentence of the conclusion that does not follow any more | `LOG-EQUIVOC`, `LOG-GAP` |

The two checks of a definition are at the use of a term that no unit defined before it. A reader who finds a definition after the use gives the one finding, and a reader who finds no definition gives the other one. Each of the two shows the author the place of the defect, so each is a detection for the two types.

The last three types are defects of an inference. Each of their places is a whole sentence. The checks of tier T4 find such a defect in a reading with forms: a step that is not valid has a finding of `LOG-GAP` at the word that signals it or at the unit of its conclusion, a live alternative of a form that changes a verdict has a finding of `LOG-ALT` at the unit of its sentence, and one word with two symbols has a finding of `LOG-EQUIVOC` at its second place. In a few variants, the sentence that changed is the sentence of the conclusion, so the variant has one place.

The specification names eight defect types and gives no type for a promise. The set has the eight types and a ninth one: the two types of milestone M3 (reference and attribution), the four types of milestone M4 (definition, promise and supposition), and the three types of milestone M5 (premise, quantifier and sense). The specification, section 17.3, names promise defects for milestone M4, so the set has a type for them. It has no proposal for the three types of an inference.

## How to measure

Run each command from the root of the repository, after `lake build`.

1. `uv run --project mcp python eval/e3.py check` reads the set and prints its size, or its faults.
2. `uv run --project mcp python eval/e3.py prepare WORKSPACE` gives the terms of the passages to the lexicon of the new workspace directory `WORKSPACE`, and opens each of the 300 texts as a document in it. It prints the name and the handle of each document, and it writes them to the file `e3.json` of the workspace.
3. Blind readers read each document. This step is no part of the script. Start the MCP server with `BAROCO_HOME=WORKSPACE`. For each handle, start two new agents as blind readers, and give each agent the handle and nothing else. With the agent kit, the agent is the subagent `baroco-blind-reader`.
4. `uv run --project mcp python eval/e3.py measure WORKSPACE` prints the measures. For each reading with forms, it first calls `check` with the tier T4: the server then runs Lean on the proof files that the verdicts wait for.

Rules for step 3:

- An agent reads one document. An agent that read a passage knows what its variant is to say, so its reading of the variant is not the reading of a fresh reader.
- Give no intent sheet. The set measures what two readers find with no help from an author.
- A reader answers each obligation. A document counts as read when two fresh readers gave a reading of each paragraph, with no open obligation. `measure` names the documents that are not read, and they are in no rate.
- A reader gives the argument map of the text too, as the protocol text says. The check of a supposition reads the steps of the map: a supposition is open if no step outside it draws a conclusion from it.
- For the three defect types of an inference, a reader gives the forms of the propositions of the map too, as the protocol text of the topic `formalise` says: the same agent, after its reading. The checks of tier T4 read the forms. A reader who gives no form finds no defect of these types.
- Do not change the lexicon of the workspace. Each document has one question about a technical term: the term of its passage.

## What the measures say

```
E3: 300 documents. Read by 2 fresh readers or more, with no open obligation: 300.

Detection: a finding of a listed check at the place of the defect.
- ambiguous-pronoun (DIFF-REF): 19 of 30 variants, rate 0.63 (95% interval 0.46 to 0.78).
- unclear-attribution (DIFF-ATTR, DIFF-UNIT): 17 of 30 variants, rate 0.57 (95% interval 0.39 to 0.73). Not detected: 02-unclear-attribution, ...
- The reference and attribution defects together: 36 of 60 variants, rate 0.60 (95% interval 0.47 to 0.71). The proposal of the specification for M3 is 0.60 at least.
- deleted-definition (READ-TERM-UNDEF, READ-TERM-LATE): 27 of 30 variants, rate 0.90 (95% interval 0.74 to 0.97). Not detected: ...
- late-definition (READ-TERM-LATE, READ-TERM-UNDEF): 24 of 30 variants, rate 0.80 (95% interval 0.63 to 0.90). Not detected: ...
- open-supposition (READ-SUPP-OPEN): 21 of 30 variants, rate 0.70 (95% interval 0.52 to 0.83). Not detected: ...
- unkept-promise (READ-PROM-UNPAID): 26 of 30 variants, rate 0.87 (95% interval 0.70 to 0.95). Not detected: ...
- The definition, promise and supposition defects together: 98 of 120 variants, rate 0.82 (95% interval 0.74 to 0.88). The proposal of the specification for M4 is 0.80 at least.
- dropped-premise (LOG-GAP): 20 of 30 variants, rate 0.67 (95% interval 0.49 to 0.81). Not detected: ...
- quantifier-shift (LOG-GAP, LOG-ALT): 16 of 30 variants, rate 0.53 (95% interval 0.36 to 0.70). Not detected: ...
- sense-shift (LOG-EQUIVOC, LOG-GAP): 12 of 30 variants, rate 0.40 (95% interval 0.25 to 0.58). Not detected: ...
- The premise, quantifier and sense defects together: 48 of 90 variants, rate 0.53 (95% interval 0.43 to 0.63). The specification has no proposal for these types.

Clean passages: 14 uptake findings in 6124 words of 30 passages, 2.3 for each 1,000 words (DIFF-REF 9, DIFF-UNIT 5). The proposal of the specification for M3 is 4.0 at most.
Clean passages: 31 findings of the checks of the coherence for the profile specialist, 5.1 for each 1,000 words (READ-CLAIM-BARE 12, READ-INFER-UNMARKED 19).
Clean passages: 6 findings of the checks of the validity, 1.0 for each 1,000 words (LOG-GAP 4, LOG-UNKNOWN 2).
```

The numbers of this example are not results: nobody has measured the set yet.

- A defect is detected if a listed check gives a finding in the paragraph of a place of the defect, with a word of this place. A finding with the flag `not-independent` does not count.
- A clean passage has no seeded defect, so each finding of a check of the readings in it is a cost for the author: the author must read it and decide about it. The script counts these findings in two parts. The uptake findings are those of tier T2: the checks of the form of a reading, of the obligations and of the comparisons (`READ-WF-*`, `READ-COVER`, `OBL-*`, `DIFF-*`). The findings of the coherence are those of tier T3 (`READ-TERM-*`, `READ-SUPP-*`, `ARG-*` and the others that the tool `check` names), for the profile `specialist`. The proposal of the specification is about the uptake findings.
- The three proposals are those of the specification, section 17.3: a rate of 0.6 for the reference and attribution defects and 4 uptake findings for each 1,000 words (milestone M3), and a rate of 0.8 for the definition, promise and supposition defects (milestone M4). The owner sets the thresholds.
- A rate of 30 variants is not exact. The interval is the 95% score interval of Wilson: the rate of a much larger set of such variants is probably in it.
- The readers of one model have the same habits. So the rates say how the checks do with these readers, and a second model can give other rates.

## E4: the agreement of readers

The set shows how frequently readers agree about a text: two readers of one model, a parser, and a person.

- The set has 40 passages of philosophy prose. The first 30 are the clean passages of the set E3. `corpora/e4/31.md` to `corpora/e4/40.md` are 10 more passages of 150 to 300 words, in two paragraphs each. They have questions, quotations with citations, examples and comparisons, which the passages of the set E3 do not have. The passages were written for this project, and the persons and the sources in them are not real.
- A person answers a sample of 100 obligations, with the same tool as each other reader (`reading_put`), and with the role `human` in the record of the reader.

Run each command from the root of the repository, after `lake build`.

1. `uv run --project mcp python eval/e4.py check` reads the set and prints its size, or its faults.
2. `uv run --project mcp python eval/e4.py prepare WORKSPACE` opens each passage as a document of the new workspace directory `WORKSPACE`. It prints the name and the handle of each document, and it writes them to the file `e4.json` of the workspace.
3. `BAROCO_PARSER="udpipe --tag --parse /path/to/english.udpipe" uv run --project mcp python eval/e4.py parse WORKSPACE` runs the parser on each paragraph. The rows of the parser are the annotation of the reader `parser`. See "The parser reader" in the README of the repository for the command of a parser.
4. Readers read each document. This step is no part of the script. Start the MCP server with `BAROCO_HOME=WORKSPACE`. For each handle, start two new agents as blind readers, as for the set E3. For the agreement about the syntax, start a syntax reader too: its rows are the annotation of a reader such as `s1`.
5. `uv run --project mcp python eval/e4.py sample WORKSPACE` chooses 100 obligations of the kinds whose answers `diff` compares with a rule (`REF`, `CONN`, `ATTR`, `QUEST`, `SCOPE`, `MODAL`). It prints the handle of the document, the id and the question of each one, and it writes them to the file `e4-sample.json` of the workspace. The order of the sample is a hash of the name of the passage and of the id of the obligation, so each run gives the same sample.
6. A person answers the sampled obligations with `reading_put`: one reading for each document, with the reader `{"id": "h1", "role": "human", "independence": "fresh", "saw": ["text", "words"]}`. The person does not read the answers of the other readers before.
7. `uv run --project mcp python eval/e4.py measure WORKSPACE` prints the measures.

```
E4: 40 documents. Read by 2 fresh readers, with no open obligation: 40.

Agreement of the two fresh readers, by kind:
- REF: 212 of 240, rate 0.88 (95% interval 0.84 to 0.92).
- CONN: 150 of 190, rate 0.79 (95% interval 0.73 to 0.84).
- ATTR: 61 of 80, rate 0.76 (95% interval 0.66 to 0.84).
- QUEST: 14 of 16, rate 0.88 (95% interval 0.64 to 0.97).
- SCOPE: 20 of 30, rate 0.67 (95% interval 0.49 to 0.81).
- MODAL: 70 of 90, rate 0.78 (95% interval 0.68 to 0.85).
- UNIT: 610 of 700, rate 0.87 (95% interval 0.84 to 0.89).
- STEP: 60 of 110, rate 0.55 (95% interval 0.45 to 0.64).
- THESIS: 31 of 40, rate 0.78 (95% interval 0.63 to 0.88).
- The answers with a rule of agreement together: 527 of 646, rate 0.82 (95% interval 0.78 to 0.84).
Chains of the two fresh readers, mean of 40 documents: mentions F1 0.81, coreference links F1 0.66.
Syntax: the parser and the readers s1, 80 paragraphs. Part of speech: 7300 of 7700, rate 0.95 (95% interval 0.94 to 0.95). Head: 5900 of 6800, rate 0.87 (95% interval 0.86 to 0.88). Head and relation: 5600 of 6800, rate 0.82 (95% interval 0.81 to 0.83).
Person and the first reader of each pair: 70 of 100, rate 0.70 (95% interval 0.60 to 0.78).
Person and the second reader of each pair: 68 of 100, rate 0.68 (95% interval 0.58 to 0.76).
F5: the agreement of the two fresh readers is 0.82, and their mean agreement with the person is 0.69. The difference is 13 points: the condition F5 occurs (10 points or more).
```

The numbers of this example are not results: nobody has measured the set yet.

- A document is read if two fresh readers gave a complete reading of it, as for the set E3. The pair of a document is its first two such readers in the order of their names.
- The agreement by kind is that of `diff` for the pair of each document: the answers that the two readers gave and that agree, by the rules of the specification, section 9.4. The kinds `UNIT`, `STEP` and `THESIS` are the units, the steps of the argument maps and the thesis.
- The two measures of the chains follow the script `eval/analyze.py` of StoryLangLib (the specification, appendix D). The first one is the F1 measure of the two sets of mentions: 1 if the two readers have the same mentions, and 0 if they have none in common. The second one is the F1 measure of the two sets of coreference links: a link is two mentions of one chain. A document with no chain of either reader has the measure 1.
- The agreement about the syntax is between the rows of the parser and the rows of the first other reader in the order of the names, for each paragraph that the two annotated. The part of speech is for each word. The head, and the head with the relation, are for the words that neither reader takes as a punctuation mark: these are the words that the check `DIFF-ATTACH` reads.
- The agreement of the person is that of `diff` for the person and each reader of the pair, for the answers with a rule that the two gave.
- The condition F5 of the specification, section 19, occurs if the agreement of the two fresh readers about the answers with a rule is higher than their mean agreement with the person by 10 points or more. Agreement between readers of one model is then weak evidence that a text is clear, and the parser and the person are more important (the specification, section 9.6).
- A rate has the 95% score interval of Wilson, as for the set E3.
