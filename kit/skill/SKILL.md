---
name: baroco
description: Checks a draft of argumentative prose with the tools of the baroco MCP server. The checks are style rules on the words, style rules on the syntax, a comparison of what the author wants to say with what a blind reader takes the text to say, and checks of the coherence of the text for a reader. Use it when the user wants to check, to review or to revise an essay, a paper or an argument, or when the user names baroco.
---

# Check a draft with baroco

baroco is a checker for argumentative prose. Its MCP server keeps a document in versions. Each check reads layers of a version: the words, the syntax and the readings. A person or an agent gives each layer after the words. This skill says which checks to use, in which order, and who can give each layer.

## When to use each tier

| Tier | It shows | It needs | Use it |
|---|---|---|---|
| T0 | faults of style that the words show | the text | for each draft, and after each change |
| T1 | faults of style in the structure of the sentences | a syntax annotation of each paragraph, from a syntax reader | when the wording of a section is stable |
| T2 | what the text says to a reader who does not know what the author wants to say | an intent sheet from you, and a reading from a blind reader | before the text goes to a person, for each section whose argument must be clear |
| T3 | where the text is not coherent for a reader: this build has the checks of the technical terms, of the references, of the promises, of the questions, of the claims, of the inferences, of the suppositions, of the dialectic, of the schemes of the steps, of their support and of the thesis, the labels of the steps under the attacks of the map, and the list of the background terms that the text needs | a reading with an answer to each obligation, and the profile of the reader that the text is for | after tier T2, on the reading of the blind reader |
| T4 | which steps that the text presents as necessary are valid: a verdict for each such step, with a countermodel for a step that is not valid. This build has the verdicts, and the findings for a step that is not valid, for premises that are inconsistent, for a live alternative that changes a verdict, for one word with two symbols on which a step depends, for two places that are held to say one thing and do not, for a form that does not say what its words say for a reviewer, for a premise that the conclusion does not need, for a conclusion that repeats a premise, for steps in a circle, and for a step with no verdict | a reading with an argument map and with the forms of its propositions | after tier T3, for an argument whose steps must be valid |
| T5 | the result of each check as a theorem that Lean proves: the certificate of the document for one reading | a reading; for the verdicts of the steps, the checks of tier T4 before | when a person asks for a certificate of a version |

Tier T5 is the certificate of a document: `certify` writes a Lean file that states the result of each check as a theorem, and `job` gives the result of Lean for it. Call them only when a person asks for a certificate: the section `Certificate` of the topic `usage` says how. Tier T4 has the round-trip review: a reader who did not write the forms compares each form in words with the words of the text, and gives the answers in the section `reviews` of `reading_put`. The reader of a map gives its forms by the protocol `formalise`, and the reviewer is a new agent with the protocol `review-forms`. `report` and `doc_status` have the findings of each tier, and only `check` with the tier T4 runs a proof. A tier does not need the tier before it, with two exceptions: tier T2 runs with no syntax annotation, and the tiers T3 and T4 need the reading of tier T2.

## The order of the calls

1. `doc_open` with the text of the draft, or with the path of its file. The result has the handle of the document and the findings of tier T0. Give the handle to each later call.
    - If the draft quotes sources and you have their texts, call `source_put` with the citation key and the text of each source before `doc_open`. The rule `STY-Q02` then compares each quotation with the text of its source.
2. Decide about each finding, as the topic `triage` of `guide` says. `finding_set` records a decision.
3. After a change of the text, `doc_revise` with the handle and the whole revised text, as the topic `revise` says. The result has the handle of the next version. A paragraph with the same words keeps its layers.
4. For tier T1, start the subagent `baroco-syntax-reader` with the handle and the name of a reader, such as `s1`. Its protocol is the topic `annotate-syntax`. Then call `style_check`.
5. For tier T2:
    1. Call `intent_put` with the thesis, the claims, and the referents that a reader can take in more than one way. Give the sheet before the blind reading, so that it says what you want to say and not what a reader found.
    2. Start the subagent `baroco-blind-reader` with the handle, and with nothing else about the document. Its protocol is the topic `read-blind`.
    3. Call `diff` with `intent` and the name of the blind reader, and call `report` for each finding.
    4. Decide about each finding. Then revise the text, and start a new blind reader for the changed paragraphs.
6. For tier T3, call `check` with the handle, the name of the blind reader and the tiers `["T3"]`. The argument `profile` names the reader that the text is for: `specialist`, `layperson` or `sceptic`. `reader_state` shows what this reader has at a unit of the reading.
7. For tier T4, give the forms of the propositions of the argument map with `reading_put` (the section "Readings" of the topic `usage`), and call `check` with the tiers `["T4"]`. The server runs Lean on the proof of a step that needs one.
8. `doc_status` says at any time what is done, and which call is next.

In a client with no subagent files, start a new agent in the same way: give it the handle and the name of its protocol topic, and nothing else.

## The independence rule

- You know what the text is to say, so you cannot be its blind reader. Your reading shows what you mean, and not what the words say.
- A blind reader is a new agent that has the handle of the document and nothing else. Do not give it the intent sheet, a finding, a decision, an earlier version, the path of a file or a summary of the text.
- Do not answer an obligation for a blind reader, and do not change its reading. If its reading is wrong, record this as a decision, and start a new blind reader if you need a correct reading.
- After a revision, a new agent makes the blind reading of the changed paragraphs. The agent that revised the text does not make it.
- A finding that rests only on a reading of your session has the flag `not-independent`. It is no sign of what the text says to another reader.
- Two blind readers that are one model have the same habits. If they agree, the text is not always clear to a person. The report names the readers of each number.

## The order of the decisions

1. Start with the findings that have the flag `corroborated`: two blind readers found the same thing, each in its own reading.
2. For each finding, read the words that the finding quotes.
3. Decide whether the layer of a reader is wrong. If it is, set the status `reading-error`.
4. If no layer is wrong, the text is at fault. Revise the text, or set the status `waived` and give the reason.

Only the owner and the drafting session record a decision. A blind reader does not see a decision.

## Where the details are

- `guide` with no topic lists the topics and the sections of each topic.
- The topic `usage` describes each tool, each check and each form. Ask for one section of it, for example `Findings` or `Intent sheet`.
- The topics `read-blind`, `annotate-syntax`, `triage` and `revise` are the protocol texts of the roles.
