# Evaluation

This directory has the evaluation sets of the specification, section 17.2, and their scripts. This build has the set E3.

## E3: seeded defects

The set shows how frequently the checks find a defect that is known to be in a text.

- `corpora/e3/01.md` to `corpora/e3/30.md` are 30 clean passages of argumentative prose. Each has 150 to 300 words in two paragraphs. Each has a definition, a view of a named person, a supposition and an inference. The passages were written for this project, and the persons in them are not real.
- `corpora/e3/variants.json` has the variants. A variant is a passage with a small change that puts one defect into the text.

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

The specification names eight defect types. The set has the two types for which this build has checks: the defects of reference and of attribution. The other types come with the milestones that have their checks, and `TODO.md` has the tasks.

## How to measure

Run each command from the root of the repository, after `lake build`.

1. `uv run --project mcp python eval/e3.py check` reads the set and prints its size, or its faults.
2. `uv run --project mcp python eval/e3.py prepare WORKSPACE` opens each of the 90 texts as a document in the new workspace directory `WORKSPACE`. It prints the name and the handle of each document, and it writes them to the file `e3.json` of the workspace.
3. Blind readers read each document. This step is no part of the script. Start the MCP server with `BAROCO_HOME=WORKSPACE`. For each handle, start two new agents as blind readers, and give each agent the handle and nothing else. With the agent kit, the agent is the subagent `baroco-blind-reader`.
4. `uv run --project mcp python eval/e3.py measure WORKSPACE` prints the measures.

Rules for step 3:

- An agent reads one document. An agent that read a passage knows what its variant is to say, so its reading of the variant is not the reading of a fresh reader.
- Give no intent sheet. The set measures what two readers find with no help from an author.
- A reader answers each obligation. A document counts as read when two fresh readers gave a reading of each paragraph, with no open obligation. `measure` names the documents that are not read, and they are in no rate.

## What the measures say

```
E3: 90 documents. Read by 2 fresh readers or more, with no open obligation: 90.

Detection: a finding of a listed check at the place of the defect.
- ambiguous-pronoun (DIFF-REF): 19 of 30 variants, rate 0.63 (95% interval 0.46 to 0.78).
- unclear-attribution (DIFF-ATTR, DIFF-UNIT): 17 of 30 variants, rate 0.57 (95% interval 0.39 to 0.73). Not detected: 02-unclear-attribution, ...
- Together: 36 of 60 variants, rate 0.60 (95% interval 0.47 to 0.71). The proposal of the specification for M3 is 0.60 at least for the reference and attribution defects.

Clean passages: 14 uptake findings in 6124 words of 30 passages, 2.3 for each 1,000 words (DIFF-REF 9, DIFF-UNIT 5). The proposal of the specification for M3 is 4.0 at most.
```

The numbers of this example are not results: nobody has measured the set yet.

- A defect is detected if a listed check gives a finding in the paragraph of a place of the defect, with a word of this place. A finding with the flag `not-independent` does not count.
- The uptake findings of a clean passage are the findings of the checks `READ-*`, `OBL-*` and `DIFF-*`. A clean passage has no seeded defect, so each of these findings is a cost for the author: the author must read it and decide about it.
- The two proposals are those of the specification, section 17.3. The owner sets the thresholds.
- A rate of 30 variants is not exact. The interval is the 95% score interval of Wilson: the rate of a much larger set of such variants is probably in it.
- The readers of one model have the same habits. So the rates say how the checks do with these readers, and a second model can give other rates.
