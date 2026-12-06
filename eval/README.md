# Evaluation

The unit tests show that each check does what it says. The evaluation sets ask a different question: how well do the checks, together with model readers, find real problems in prose?

| Set | Content | Measures | Needs |
|---|---|---|---|
| E2 | 62 short arguments of known status | share that gets a verdict; wrong verdicts | Lean |
| E3 | 30 clean passages, each with 9 variants that seed one defect | detection rate per defect type; findings on the clean passages | two blind readers per document |
| E4 | 40 passages of philosophy prose | agreement between two readers, a parser and a person | two blind readers, a parser, a syntax reader, a person |

E2 is measured on every test run. **E3 and E4 have not been measured yet**: they need model readers and a person, which are outside the test suite. [`TODO.md`](../TODO.md) has the steps.

Run every command from the repository root, after `lake build`. `WORKSPACE` is a new, empty directory.

## Thresholds

| Set | Requirement |
|---|---|
| E2 | no wrong verdict; a verdict other than `unknown` for at least 0.70 of the arguments |
| E3, uptake | reference and attribution defects detected at a rate of at least 0.60; at most 4 uptake findings per 1,000 words on the clean passages |
| E3, coherence | definition, promise and supposition defects detected at a rate of at least 0.80 |
| the owner's documents | of the style hits on 10 real documents, at most 1 in 10 is marked wrong |

These were proposed before anything was measured, and the owner has yet to confirm them. They are constants in `e2.py` (`THRESHOLD`) and `e3.py` (`GROUPS`, `CLEAN_THRESHOLD`).

One more rule guards against a failure of the whole approach: if more than half of the findings on the owner's first ten real documents are decided `reading-error`, the readers are the problem, and the reader protocols need repair before anything else.

## E2: arguments of known status

`corpora/e2/arguments.json` holds 62 arguments written for this project: 32 valid and 30 invalid. Most are textbook forms, such as modus ponens, the syllogism Baroco and the quantifier shift. Each has its sentences, its forms, a signature, its status and a class: `propositional` (20), `monadic` (21: one-place predicates) or `relational` (21: a relation or identity).

```sh
uv run --project mcp python eval/e2.py check              # validate the set
uv run --project mcp python eval/e2.py measure WORKSPACE  # about 20 seconds
```

`measure` opens each argument as a document, gives it a reading with one step from the premises to the conclusion, and runs `check` at T4, which runs Lean where a step needs a proof.

```
E2: 62 arguments, 32 valid and 30 invalid.
With a verdict: 61 of 62 (0.98). The threshold is 0.70: met.
By class: propositional 20 of 20 (1.00); monadic 21 of 21 (1.00); relational 20 of 21 (0.95).
Wrong verdicts: 0.
Tactic set: a proof for 22 of 22 (1.00) of the valid arguments that the truth table does not show. Under 0.70, the logic needs a tableau prover.
No verdict: r20 (budget).
```

These are real results, with Lean 4.36.0. `mcp/tests/test_eval_e2.py` repeats the measurement on every test run and fails on a wrong verdict or a share under 0.70.

- A verdict is wrong if it is not `unknown` and differs from the argument's status. `valid` always comes with a certificate and `invalid` with a countermodel, so a wrong verdict would mean a fault in the set or in the build.
- `r20` is invalid, but only an infinite model refutes it (every number is smaller than some number; the relation is transitive and irreflexive). The search stops at four elements, so the argument gets no verdict. It is in the set to show that limit.
- The set is small and its arguments are short. Long forms may need more than the tactic set can find.

## E3: seeded defects

`corpora/e3/01.md` to `30.md` are clean passages of argumentative prose, 150 to 300 words in two paragraphs, written for this project (the people in them are invented). Each contains a definition, a view attributed to a named person, a supposition and an inference. `variants.json` describes nine variants of each passage; each makes one small edit that plants one defect. `terms.json` names the technical term each passage defines.

| Defect | The edit | Counts as detected by |
|---|---|---|
| `ambiguous-pronoun` | a noun phrase becomes a pronoun with two possible antecedents | `DIFF-REF` |
| `unclear-attribution` | the words that attribute a sentence to someone are removed | `DIFF-ATTR`, `DIFF-UNIT` |
| `deleted-definition` | the defining sentence is removed | `READ-TERM-UNDEF`, `READ-TERM-LATE` |
| `late-definition` | the defining sentence moves after the first use | `READ-TERM-LATE`, `READ-TERM-UNDEF` |
| `open-supposition` | the sentences that draw a conclusion from a supposition are removed | `READ-SUPP-OPEN` |
| `unkept-promise` | a sentence is added that promises something the text never does | `READ-PROM-UNPAID` |
| `dropped-premise` | a premise that an inference needs is removed | `LOG-GAP` |
| `quantifier-shift` | "every" becomes "some" or "most", or the reverse | `LOG-GAP`, `LOG-ALT` |
| `sense-shift` | a word of the inference is used in a second sense | `LOG-EQUIVOC`, `LOG-GAP` |

The first two types test uptake (T2), the next four coherence (T3), and the last three validity (T4). The validity types need forms as well as a reading and have no threshold.

A variant records where its defect is: `sites` gives phrases that occur once in the text, with `[[ ]]` around the words where a finding must land.

```json
{"passage": "01", "defect": "ambiguous-pronoun",
 "edits": [{"old": "the robber would acquire a claim to the money",
            "new": "he would acquire a claim to the money"}],
 "sites": ["[[he]] would acquire a claim to the money"]}
```

### Measuring

```sh
uv run --project mcp python eval/e3.py check
uv run --project mcp python eval/e3.py prepare WORKSPACE   # opens the 300 documents
#   … blind readers read each document (see below) …
uv run --project mcp python eval/e3.py measure WORKSPACE
```

`prepare` registers the 30 terms as `technical` in the workspace lexicon, opens every text as a document, and writes the handles to `WORKSPACE/e3.json`. `measure` first runs `check` at T4 for each reading that has forms.

The reading step is not scripted. Start the MCP server with `BAROCO_HOME=WORKSPACE` and, for each handle, start two new agents as blind readers (`baroco-blind-reader` in the agent kit), giving each the handle and nothing else.

- One agent, one document: an agent that has read a passage knows what its variant is meant to say, so it is no longer a fresh reader of the variant.
- No intent sheet: the set measures what two readers find without help from an author.
- Complete readings: a document counts as read when two fresh readers have each read every paragraph and left no obligation open. `measure` lists the documents that do not qualify and leaves them out of every rate.
- An argument map: each reader gives one, because the supposition check reads the steps of the map.
- Forms, for the validity types only. The same agent adds forms after its reading, following the `formalise` protocol. A reader who gives no forms finds none of those defects.
- Leave the lexicon alone: each document should raise exactly one `TERM` question.

### Reading the result

```
E3: 300 documents. Read by 2 fresh readers or more, with no open obligation: 300.

Detection: a finding of a listed check at the place of the defect.
- ambiguous-pronoun (DIFF-REF): 19 of 30 variants, rate 0.63 (95% interval 0.46 to 0.78).
- unclear-attribution (DIFF-ATTR, DIFF-UNIT): 17 of 30 variants, rate 0.57 (95% interval 0.39 to 0.73). Not detected: 02-unclear-attribution, ...
- The reference and attribution defects together: 36 of 60 variants, rate 0.60 (95% interval 0.47 to 0.71). The threshold is 0.60 at least.
...
Clean passages: 14 uptake findings in 6124 words of 30 passages, 2.3 for each 1,000 words (DIFF-REF 9, DIFF-UNIT 5). The threshold is 4.0 at most.
```

The numbers in this sample are invented; it shows the format only.

- A defect is detected if a listed check reports a finding in the paragraph of a site, on at least one of its words. Findings flagged `not-independent` do not count.
- A clean passage has no planted defect, so every finding on it is a cost to the author, who must read it and decide. The script counts them in three groups: uptake (T2), coherence (T3, for the `specialist` profile) and validity (T4). The threshold applies to the uptake group.
- A rate over 30 variants is imprecise. The interval is Wilson's 95% score interval.
- Readers of one model share habits. The rates describe the checks *with these readers*; another model may give other rates.

## E4: agreement between readers

The 30 clean passages of E3 plus `corpora/e4/31.md` to `40.md`: ten more passages that add questions, quotations with citations, examples and comparisons. Again written for this project, with invented people and sources.

```sh
uv run --project mcp python eval/e4.py check
uv run --project mcp python eval/e4.py prepare WORKSPACE
BAROCO_PARSER="udpipe --tag --parse /path/to/english.udpipe" \
  uv run --project mcp python eval/e4.py parse WORKSPACE     # the parser annotates every paragraph
#   … two blind readers and one syntax reader read each document …
uv run --project mcp python eval/e4.py sample WORKSPACE      # picks 100 obligations
#   … a person answers the sample …
uv run --project mcp python eval/e4.py measure WORKSPACE
```

- `parse` stores the parser's rows as the annotation of the reader `parser`. Any Universal Dependencies parser that reads and writes CoNLL-U on standard input and output will do; UDPipe 1 is one.
- The readers work as for E3. For the syntax comparison, also start a syntax reader (`baroco-syntax-reader`), for example as `s1`.
- `sample` picks 100 obligations of the kinds that `diff` compares by rule (`REF`, `CONN`, `ATTR`, `QUEST`, `SCOPE`, `MODAL`) and writes them to `WORKSPACE/e4-sample.json`. The choice is a hash of passage and obligation id, so it is the same on every run.
- The person answers the sampled obligations with `reading_put`, one reading per document, as reader `{"id": "h1", "role": "human", "independence": "fresh", "saw": ["text", "words"]}`, without looking at the other readers' answers first.

`measure` reports:

- The agreement of the two fresh readers per kind, as `diff` computes it, including units, steps and thesis.
- The agreement of their chains: F1 over mentions, and F1 over coreference links (pairs of mentions of one chain), after StoryLangLib's `eval/analyze.py`.
- The agreement of the parser with the syntax reader. Part of speech is compared for every word. Head, and head with relation, are compared for every word that neither treats as punctuation.
- The agreement of the person with each of the two readers.
- Whether forecast F5 holds (see below).

```
Person and the first reader of each pair: 70 of 100, rate 0.70 (95% interval 0.60 to 0.78).
Person and the second reader of each pair: 68 of 100, rate 0.68 (95% interval 0.58 to 0.76).
F5: the agreement of the two fresh readers is 0.82, and their mean agreement with the person is 0.69. The difference is 13 points: the condition F5 occurs (10 points or more).
```

As in the E3 sample, these numbers are invented and show the format only.

## Forecasts

Five forecasts were recorded on 2 December 2026, before the system was built. Each names an event, a threshold and a source that settles it. The likelihood terms follow the ICD 203 scale.

| # | Event | Forecast | Status |
|---|---|---|---|
| F1 | By 2 January 2027, `style_check` has been used on at least 10 distinct documents | very likely (80–95%); moderate confidence | open |
| F2 | On the first E3 run, at least 60% of the seeded reference and attribution defects are detected | likely (55–80%); low confidence | open |
| F3 | At least 70% of E2 arguments receive a verdict other than `unknown` | likely (55–80%); low confidence | **occurred**: 61 of 62 |
| F4 | By 5 March 2027, at least 25% of T4 findings on the owner's own drafts are decided `fixed` | roughly even chance (45–55%); low confidence | open |
| F5 | On the first E4 run, the two fresh readers agree with each other at least 10 percentage points more than they agree, on average, with the person | likely (55–80%); low confidence | open |

F1 was to be settled from `log/calls.jsonl`, but the call log records the tool and the time of each call, not the document. Settle it from the `style_check` calls in the log together with the documents under `docs/` in the workspaces used.

F5 matters most. If it occurs, agreement between two readers of one model is weak evidence that a text is clear, and the parser and the human reader carry more of the weight.
