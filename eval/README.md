# Evaluation

This directory has the evaluation sets of the specification, section 17.2, and their scripts. This build has the set E3.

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

The two checks of a definition are at the use of a term that no unit defined before it. A reader who finds a definition after the use gives the one finding, and a reader who finds no definition gives the other one. Each of the two shows the author the place of the defect, so each is a detection for the two types.

The specification names eight defect types and gives no type for a promise. The set has the types for which this build has checks: the two types of milestone M3 (reference and attribution), and the four types of milestone M4 (definition, promise and supposition). The specification, section 17.3, names promise defects for this milestone, so the set has a type for them. The other types (a dropped premise, a quantifier shift, a sense shift) come with the milestone that has their checks, and `TODO.md` has the tasks.

## How to measure

Run each command from the root of the repository, after `lake build`.

1. `uv run --project mcp python eval/e3.py check` reads the set and prints its size, or its faults.
2. `uv run --project mcp python eval/e3.py prepare WORKSPACE` gives the terms of the passages to the lexicon of the new workspace directory `WORKSPACE`, and opens each of the 210 texts as a document in it. It prints the name and the handle of each document, and it writes them to the file `e3.json` of the workspace.
3. Blind readers read each document. This step is no part of the script. Start the MCP server with `BAROCO_HOME=WORKSPACE`. For each handle, start two new agents as blind readers, and give each agent the handle and nothing else. With the agent kit, the agent is the subagent `baroco-blind-reader`.
4. `uv run --project mcp python eval/e3.py measure WORKSPACE` prints the measures.

Rules for step 3:

- An agent reads one document. An agent that read a passage knows what its variant is to say, so its reading of the variant is not the reading of a fresh reader.
- Give no intent sheet. The set measures what two readers find with no help from an author.
- A reader answers each obligation. A document counts as read when two fresh readers gave a reading of each paragraph, with no open obligation. `measure` names the documents that are not read, and they are in no rate.
- A reader gives the argument map of the text too, as the protocol text says. The check of a supposition reads the steps of the map: a supposition is open if no step outside it draws a conclusion from it.
- Do not change the lexicon of the workspace. Each document has one question about a technical term: the term of its passage.

## What the measures say

```
E3: 210 documents. Read by 2 fresh readers or more, with no open obligation: 210.

Detection: a finding of a listed check at the place of the defect.
- ambiguous-pronoun (DIFF-REF): 19 of 30 variants, rate 0.63 (95% interval 0.46 to 0.78).
- unclear-attribution (DIFF-ATTR, DIFF-UNIT): 17 of 30 variants, rate 0.57 (95% interval 0.39 to 0.73). Not detected: 02-unclear-attribution, ...
- The reference and attribution defects together: 36 of 60 variants, rate 0.60 (95% interval 0.47 to 0.71). The proposal of the specification for M3 is 0.60 at least.
- deleted-definition (READ-TERM-UNDEF, READ-TERM-LATE): 27 of 30 variants, rate 0.90 (95% interval 0.74 to 0.97). Not detected: ...
- late-definition (READ-TERM-LATE, READ-TERM-UNDEF): 24 of 30 variants, rate 0.80 (95% interval 0.63 to 0.90). Not detected: ...
- open-supposition (READ-SUPP-OPEN): 21 of 30 variants, rate 0.70 (95% interval 0.52 to 0.83). Not detected: ...
- unkept-promise (READ-PROM-UNPAID): 26 of 30 variants, rate 0.87 (95% interval 0.70 to 0.95). Not detected: ...
- The definition, promise and supposition defects together: 98 of 120 variants, rate 0.82 (95% interval 0.74 to 0.88). The proposal of the specification for M4 is 0.80 at least.

Clean passages: 14 uptake findings in 6124 words of 30 passages, 2.3 for each 1,000 words (DIFF-REF 9, DIFF-UNIT 5). The proposal of the specification for M3 is 4.0 at most.
Clean passages: 31 findings of the checks of the coherence for the profile specialist, 5.1 for each 1,000 words (READ-CLAIM-BARE 12, READ-INFER-UNMARKED 19).
```

The numbers of this example are not results: nobody has measured the set yet.

- A defect is detected if a listed check gives a finding in the paragraph of a place of the defect, with a word of this place. A finding with the flag `not-independent` does not count.
- A clean passage has no seeded defect, so each finding of a check of the readings in it is a cost for the author: the author must read it and decide about it. The script counts these findings in two parts. The uptake findings are those of tier T2: the checks of the form of a reading, of the obligations and of the comparisons (`READ-WF-*`, `READ-COVER`, `OBL-*`, `DIFF-*`). The findings of the coherence are those of tier T3 (`READ-TERM-*`, `READ-SUPP-*`, `ARG-*` and the others that the tool `check` names), for the profile `specialist`. The proposal of the specification is about the uptake findings.
- The three proposals are those of the specification, section 17.3: a rate of 0.6 for the reference and attribution defects and 4 uptake findings for each 1,000 words (milestone M3), and a rate of 0.8 for the definition, promise and supposition defects (milestone M4). The owner sets the thresholds.
- A rate of 30 variants is not exact. The interval is the 95% score interval of Wilson: the rate of a much larger set of such variants is probably in it.
- The readers of one model have the same habits. So the rates say how the checks do with these readers, and a second model can give other rates.
