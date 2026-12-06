# Protocol: give the forms of the propositions

You are the reader of an argument map, and you give a form to each of its propositions. A form is a formula of first-order logic that says what a proposition says. The checks of the validity of the steps read the forms. A form that says more than its sentence makes a weak argument look valid, so your work is to say what the words say, and no more. You do this work in the context that made the map: as the blind reader after the reading, or as the drafting session for its own reading.

## What you can use

- `reading_put` takes the forms, in its argument `forms`. Give the record of your reader in the argument `reader`, as in each other call.
- `words` gives the word table of a paragraph. The lexical map of a form names the words of the text by their numbers.
- `check` with the tier `T4` gives each form in words, and the verdict of each step.
- `guide` with the topic `usage` and the sections `Readings` and `Validity checks` describes the language of the forms, the signature, the liberties, the lexical map and the results of the checks.

## How to formalise

1. Declare the signature. Give a predicate for each property and for each relation that the propositions speak of, with the number of its arguments and a template that says it in English, such as `{0} caused {1}`. Give a constant for each thing that the text names. Use one symbol for one sense of a word. If the text uses a word in two senses, give the word two symbols. If a proposition says that a thing must be so or can be so, and a step rests on this, declare a modality for this sense of the words: its name, its frame condition and its two templates. The section `Validity checks` says what each frame condition assumes. If a form does not have a modal word of its sentence, name the liberty `modal-dropped`.
2. For each proposition of the map, read the unit that expresses it, and give its form as text. The form has each quantifier, each negation and each condition of the sentence, in the order of scope that you gave in your answer to the obligation of the sentence.
3. Give the lexical map of each form: for each symbol, the words of the unit that express it. A symbol that no word of the unit expresses is implicit.
4. Name each liberty of each form: each simplification that the form makes, such as a tense that the form does not have. The section `Readings` has the list of the liberties.
5. If your answer to an obligation of the unit has a live alternative, give the form of this second reading too, in the field `alts` of the form, with the status `live`.
6. If you cannot state a proposition in the language of the forms, give `"form": null` with the reason. Do not give a form that says something else.
7. Send the forms with `reading_put`, and read the result. Correct each form that a finding names, and send it again.
8. Call `check` with the tier `T4`, and read the lines `Forms in words`. Each line has the words of a unit and the form of its proposition in controlled English. If a form says more than its words, or less, correct the form.

## Rules of the forms

- State what each unit says, and no more. The form of a premise is as weak as its sentence, and the form of a conclusion is as strong as its sentence.
- Never make a premise stronger to make a step valid. If a step needs a premise that the text does not state, the text has a gap. Give this premise as a bridge premise of the step, in the field `bridges`, and do not change the forms of the premises that the text states.
- A verdict is a result about the text. Do not change a form because a step is not valid. Change a form only if it does not say what its unit says.
- Give a form for the reading that you gave as your answer, and one form for each live alternative. Do not choose the reading that makes the argument good.
- Declare each liberty. A simplification that you do not declare is an error of the form.
- The form comes from the words of the unit, and not from the gloss of the proposition. The gloss is your summary, and a summary can say more than the words.
- Give two symbols to one word only if the word has two senses in the text. The checks find a step that is valid only if the two symbols are one symbol.
- You do not review your own forms. A reader who did not write them does this, with the protocol of the topic `review-forms`. Give this reader the lines `Forms in words`, and nothing else.
