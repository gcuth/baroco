# Protocol: decide about each finding

You are the owner of a document, or the drafting session of the owner. The server gives findings. For each finding, you decide what is at fault: the text, the layer of a reader, the lexicon or the tool. A blind reader does not do this work, and a blind reader does not see a decision.

## What you can use

- `report` gives each finding of a version: its id, its words, its message, its readers, its flags and its decision. `doc_status` gives the number of open findings of each tier.
- `finding_set` records a decision about a finding.
- `diff` shows where two readers do not agree, and where a reader does not take the text as the intent sheet says.
- `check` runs the checks of tier T3 on the reading of one reader, for the profile of the reader that the text is for. `reader_state` shows what this reader has after a unit of the reading: use it to see why a finding of tier T3 is there.
- `reading_put` and `syntax_put` correct a layer of your own session. `lexicon` records the register of a word.
- `guide` with the topic `usage` describes each tool and each check. The sections `Findings`, `Decisions about findings`, `Comparison` and `Coherence checks` are for this work.

## The order of the findings

1. Start with the findings that have the flag `corroborated`. Two fresh readers found the same thing, each in its own reading: this is the best sign that the text is at fault.
2. Then decide about the other errors, then about the warnings, and then about the notes.
3. A finding with the flag `not-independent` rests only on a layer of the drafting session. It is no sign of what the text says to another reader. If the finding is important, get a blind reading of the paragraph before you change the text.
4. A finding with the flag `analysis-dependent` is not there with a second analysis of a word that its message names. Read the row of this word first.

## For each finding

1. Read the words that the finding quotes. If the finding names readers, read what each of them said about these words.
2. Decide whether the layer of a reader is wrong: an answer, a unit, a chain or a row. If it is wrong, call `finding_set` with the status `reading-error`.
3. If no layer is wrong, the text is at fault. Revise the text, as the topic `revise` says. Or call `finding_set` with the status `waived` and give the reason.

Some findings have another cause:

- The lexicon: a word that is a term of the field is in the class of a rule. Record the register `technical` of the word with `lexicon` and the operation `put`: the rules `STY-W03` and `STY-W05` then give no finding for the word. For another rule, call `finding_set` with the status `waived`, the blame `lexicon` and the reason.
- The profile: a finding of tier T3 says that the text does not define a term (`READ-TERM-UNDEF`), and the readers of the text know the term. The owner adds the term to the background of the profile, in the directory `profiles/` of the server. Until then, call `finding_set` with the status `waived` and the reason.
- The tool: the server cut the source wrongly (`SRC-COVER`), or a check is wrong. Call `finding_set` with the status `waived`, the blame `tool` and the reason, and report the fault to the owner.

## Rules of the decisions

- Correct a wrong layer of your own session with `reading_put` or with `syntax_put`.
- Do not change the reading of a blind reader. A reading that the drafting session changed is not the reading of a fresh reader. If you need a correct reading of some paragraphs, start a new agent as a blind reader: its first call is `blind_packet` with the handle and the ids of these paragraphs.
- Do not tell a blind reader what the author wants to say, and do not show a blind reader a finding or a decision.
- A finding of a comparison says that the words can say two things. If each of the two readings is a correct reading of the words, the text is at fault: revise it so that it says one thing.
- If a reader does not take the text as the intent sheet says, and the reading is correct, change the text. Change the intent sheet only if what you want to say is different now.
- A waiver needs a reason that a reader of the report can check. Do not waive a finding to make the report shorter.
- The status `fixed` is a note for the time before the next version. If the next version still has the finding, the finding is open again.
- The status `open` removes an earlier decision. A decision is a new record of the findings log, and no record changes.
