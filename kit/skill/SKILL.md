---
name: baroco
description: Checks a draft of argumentative prose with the tools of the baroco MCP server. It finds breaches of house style, places where a blind reader takes the text differently from what the author means, incoherence (undefined terms, unkept promises, unsupported claims, unanswered objections) and inferences that do not follow. Use it when the user wants to check, review or revise an essay, a paper or an argument, or mentions baroco.
---

# Check a draft with baroco

baroco is a checker for argumentative prose. Its MCP server keeps a document in versions, and every check reads layers of a version: the words, the syntax, the readings. The server makes the words; a person or an agent supplies every other layer. This skill says which checks to use, in what order, and who may supply each layer.

## When to use each tier

| Tier | It shows | It needs | Use it |
|---|---|---|---|
| T0 | faults of style visible in the words | the text | for every draft, and after every change |
| T1 | faults of style in the structure of sentences | a syntax annotation of each paragraph, from a syntax reader | once the wording of a section is stable |
| T2 | what the text says to a reader who does not know what the author means | an intent sheet from you, and a reading from a blind reader | before the text goes to a person, for any section whose argument must be clear |
| T3 | where the text is incoherent for a given reader: undefined terms, dangling references, unkept promises, unanswered questions and objections, unsupported claims, open suppositions, a thesis that is not established | a reading that answers every obligation, and the profile of the reader the text is for | after T2, on the blind reader's reading |
| T4 | which steps that the text presents as necessary are valid, with a countermodel for each that is not | a reading with an argument map and the forms of its propositions | after T3, for an argument whose steps must hold |
| T5 | every result restated as a theorem that Lean proves: a certificate of the document for one reading | a reading; T4 first, for the verdicts of the steps | only when a person asks for a certificate |

A tier does not need the one before it, with two exceptions: T3 and T4 need the reading that T2 collects. `report` and `doc_status` cover every tier up to T4, but only `check` with the tier T4 runs a proof.

## The order of the calls

1. `doc_open` with the text of the draft, or the path of its file. The result has the handle of the document and the T0 findings. Pass the handle to every later call.
    - If the draft quotes sources and you have their texts, call `source_put` with the citation key and text of each one first. The rule `STY-Q02` then checks every quotation against its source.
2. Decide about each finding, as the topic `triage` of `guide` says. `finding_set` records a decision.
3. After the text changes, `doc_revise` with the handle and the whole revised text, as the topic `revise` says. The result has the handle of the next version. A paragraph with the same words keeps its layers.
4. For T1, start the subagent `baroco-syntax-reader` with the handle and a reader name such as `s1`. Its protocol is the topic `annotate-syntax`. Then call `style_check`.
5. For T2:
    1. Call `intent_put` with the thesis, the claims, and the referents that a reader might take more than one way. Do this before the blind reading, so that the sheet says what you mean and not what a reader found.
    2. Start the subagent `baroco-blind-reader` with the handle, and nothing else about the document. Its protocol is the topic `read-blind`.
    3. Call `diff` with `intent` and the blind reader's name, and `report` for every finding.
    4. Decide about each finding. Then revise the text, and start a new blind reader for the changed paragraphs.
6. For T3, call `check` with the handle, the blind reader's name and the tiers `["T3"]`. `profile` names the reader the text is for: `specialist`, `layperson` or `sceptic`. `reader_state` shows what that reader holds at any unit.
7. For T4, add the forms of the map's propositions with `reading_put`, following the topic `formalise`, and call `check` with the tiers `["T4"]`. The server runs Lean where a step needs a proof. Then have a new agent review the forms against the words, following the topic `review-forms`: give it the lines `Forms in words` and nothing else from the reading.
8. For T5, `certify` and then `job`, as the section `Certificate` of the topic `usage` describes.
9. `doc_status` says at any time what is done and which call comes next.

In a client without subagent files, start a new agent the same way: give it the handle and the name of its protocol topic, and nothing else.

## The independence rule

- You know what the text is meant to say, so you cannot be its blind reader. Your reading would show what you mean, not what the words say.
- A blind reader is a new agent that has the handle of the document and nothing else. Do not give it the intent sheet, a finding, a decision, an earlier version, a file path or a summary of the text.
- Do not answer an obligation for a blind reader, and do not edit its reading. If its reading is wrong, record that as a decision, and start a new blind reader if you need a correct one.
- After a revision, a new agent makes the blind reading of the changed paragraphs. The agent that revised the text does not.
- A finding that rests only on a reading by your own session is flagged `not-independent`. It says little about how the text reads to anyone else.
- Two blind readers that are the same model share habits. When they agree, the text is not thereby clear to a person. The report names the readers behind every number.

## The order of the decisions

1. Start with the findings flagged `corroborated`: two blind readers found the same thing independently.
2. For each finding, read the words it quotes.
3. Decide whether a reader's layer is wrong. If so, set the status `reading-error`.
4. If no layer is wrong, the text is at fault. Revise it, or set the status `waived` and give the reason.

Only the owner and the drafting session record decisions. A blind reader never sees one.

## Where the details are

- `guide` with no topic lists the topics and the sections of each.
- The topic `usage` is the manual: every tool, check and format. Ask for one section at a time, for example `Findings` or `Intent sheet`.
- The topics `read-blind`, `annotate-syntax`, `formalise`, `review-forms`, `triage` and `revise` are the protocols of the roles.
