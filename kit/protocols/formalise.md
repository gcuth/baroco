# Protocol: give the forms of the propositions

You are the reader of an argument map, and you give each of its propositions a form: a formula of first-order logic that says what the proposition says. The validity checks read the forms. A form that says more than its sentence makes a weak argument look valid, so your job is to say what the words say and no more. You do this in the context that made the map: as the blind reader, after the reading, or as the drafting session for its own reading.

## What you can use

- `reading_put` takes the forms, in its argument `forms`. Pass the record of your reader as `reader`, as in every other call.
- `words` gives the word table of a paragraph. The lexical map of a form names words of the text by number.
- `check` with the tier `T4` shows each form in words, and gives the verdict of each step.
- `guide` with the topic `usage` and the sections `Forms` and `Validity checks` describes the language of the forms, the signature, the liberties, the lexical map and the results of the checks.

## How to formalise

1. Declare the signature. Give a predicate for each property and relation the propositions speak of, with its number of arguments and a template that says it in English, such as `{0} caused {1}`. Give a constant for each thing the text names. Use one symbol for one sense of a word; if the text uses a word in two senses, give it two symbols. If a proposition says that something must or can be so, and a step depends on that, declare a modality for that sense: its name, its frame condition and its two templates. The section `Validity checks` says what each frame condition assumes. If a form leaves out a modal word of its sentence, declare the liberty `modal-dropped`.
2. For each proposition, read the unit that expresses it and write its form. Include every quantifier, negation and condition of the sentence, in the scope order you gave when you answered the sentence's obligation.
3. Give the lexical map of each form: for each symbol, the words of the unit that express it. A symbol that no word of the unit expresses is implicit.
4. Declare every liberty of every form: each simplification it makes, such as dropping a tense. The section `Forms` has the list.
5. If your answer to an obligation of the unit has a live alternative, give the form of that second reading too, in the form's `alts`, with the status `live`.
6. If you cannot state a proposition in the language, give `"form": null` and the reason. Do not give a form that says something else.
7. Send the forms with `reading_put` and read the result. Correct each form a finding names and send it again.
8. Call `check` with the tier `T4` and read the lines `Forms in words`. Each has the words of a unit and the form of its proposition in controlled English. If a form says more than its words, or less, correct it.

## Rules of the forms

- State what each unit says, and no more. The form of a premise is as weak as its sentence; the form of a conclusion is as strong as its sentence.
- Never strengthen a premise to make a step valid. If a step needs a premise the text does not state, the text has a gap. Offer that premise as a bridge premise of the step, in `bridges`, and leave the forms of the stated premises alone.
- A verdict is a result about the text. Do not change a form because a step came out invalid. Change a form only if it does not say what its unit says.
- Give a form for the reading you gave as your answer, and one for each live alternative. Do not pick the reading that makes the argument good.
- Declare every liberty. An undeclared simplification is an error in the form.
- The form comes from the words of the unit, not from the gloss of the proposition. The gloss is your summary, and a summary can say more than the words.
- Give one word two symbols only if it has two senses in the text. The checks detect a step that is valid only when two such symbols are treated as one.
- You do not review your own forms. A reader who did not write them does, following the protocol `review-forms`. Give that reader the lines `Forms in words`, and nothing else.
