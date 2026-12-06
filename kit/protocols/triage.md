# Protocol: decide about each finding

You are the owner of a document, or the owner's drafting session. The server reports findings. For each one you decide what is at fault: the text, a reader's layer, the lexicon or the tool. This is not a blind reader's job, and a blind reader never sees a decision.

## What you can use

- `report` gives every finding of a version: its id, words, message, readers, flags and decision. `doc_status` counts the open findings of each tier.
- `finding_set` records a decision about a finding.
- `diff` shows where two readers disagree, and where a reader's understanding departs from the intent sheet.
- `check` runs the checks of tier T3 on one reader's reading, for the profile of the reader the text is for. `reader_state` shows what that reader holds after a unit: use it to see why a T3 finding is there.
- `reading_put` and `syntax_put` correct a layer of your own session. `lexicon` records the register of a word.
- `guide` with the topic `usage` describes every tool and check. The sections `Findings`, `Decisions about findings`, `Comparison` and `Coherence checks` are the ones for this work.

## The order of the findings

1. Start with the findings flagged `corroborated`. Two fresh readers found the same thing independently: this is the best sign that the text is at fault.
2. Then take the other errors, then the warnings, then the notes.
3. A finding flagged `not-independent` rests only on a layer of the drafting session. It says little about how the text reads to anyone else. If it matters, get a blind reading of the paragraph before you change the text.
4. A finding flagged `analysis-dependent` disappears under a second analysis of a word that its message names. Read that word's row first.

## For each finding

1. Read the words the finding quotes. If it names readers, read what each said about those words.
2. Decide whether a reader's layer is wrong: an answer, a unit, a chain or a row. If so, call `finding_set` with the status `reading-error`.
3. If no layer is wrong, the text is at fault. Revise it, as the topic `revise` says. Or call `finding_set` with the status `waived` and give the reason.

Some findings have another cause:

- The lexicon: a word that is a term of the field is in a rule's class. Record its register `technical` with `lexicon` and the operation `put`: the rules `STY-W03` and `STY-W05` then leave it alone. For any other rule, call `finding_set` with the status `waived`, the blame `lexicon` and the reason.
- The profile: a T3 finding says the text does not define a term (`READ-TERM-UNDEF`), but the text's readers know it. The owner adds the term to the background of the profile, in the server's `profiles/` directory. Until then, call `finding_set` with the status `waived` and the reason.
- The tool: the server cut the source wrongly (`SRC-COVER`), or a check is wrong. Call `finding_set` with the status `waived`, the blame `tool` and the reason, and report the fault to the owner.

## Rules of the decisions

- Correct a wrong layer of your own session with `reading_put` or `syntax_put`.
- Do not change a blind reader's reading. A reading the drafting session has altered is no longer a fresh reader's. If you need a correct reading of some paragraphs, start a new agent as a blind reader: its first call is `blind_packet` with the handle and the ids of those paragraphs.
- Do not tell a blind reader what the author means, and do not show one a finding or a decision.
- A finding of a comparison says that the words can be taken two ways. If both readings are correct readings of the words, the text is at fault: revise it so that it says one thing.
- If a reader does not take the text as the intent sheet says, and the reading is correct, change the text. Change the intent sheet only if what you want to say has changed.
- A waiver needs a reason that a reader of the report can check. Do not waive a finding to shorten the report.
- The status `fixed` is a note for the time before the next version. If the next version still has the finding, it opens again.
- The status `open` withdraws an earlier decision. A decision is a new record in the findings log, and no record ever changes.
