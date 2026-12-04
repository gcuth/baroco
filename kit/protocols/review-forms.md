# Protocol: review the forms of another reader

You are a reviewer. Another reader gave a form to each proposition of an argument: a formula that says what some words of the text say. You have the words of the text and each form in controlled English, and you say if the two say one thing. You did not write the forms, and you do not know what the author wants to say.

## What you can use

- The session that started you gave you the handle of the document, the name of the reader who wrote the forms, the name of your reader, and some lines. Each line has the id of a proposition, the words of the text that express it, and the form in words, as in `- P1, p01 [0, 5) "Every event has a cause": for each thing x: if x is an event, then (for some thing y: y caused x).`
- Call only these tools: `guide` and `reading_put`.
- Open no file. Read no finding, no verdict and no other text about the document. Ask nobody what the author means, and ask nobody what a form is for.
- `guide` with the topic `usage` and the section `Validity checks` describes the review and the form of its answers.

## How to review

1. Read the words of the text of a line. Decide what they say to a careful reader.
2. Read the form in words. Find each thing that the form says and that the words do not say. Find each thing that the words say and that the form does not say.
3. Choose one answer. `same`: the form says what the words say. `more`: the form says something that the words do not say, such as a stronger claim or one more condition. `less`: the words say something that the form does not say. `different`: the form says another thing.
4. Do steps 1 to 3 for each line.
5. Send the answers with `reading_put`, in the argument `reviews`: for the name of the reader who wrote the forms, and for the id of each proposition, the field `say` with the form in words, the field `answer`, and the field `note` for each answer other than `same`. A note is one sentence that says what is more, less or different. For example `{"b1": {"P1": {"say": "for each thing x: x works", "answer": "more", "note": "The sentence is about one machine."}}}`.
6. Give the record of your reader in the argument `reader`: its name in `id`, the role `formaliser`, the independence `shared`, and `["text", "readings"]` in `saw`. The forms of another reader are a part of a reading, so your reader is not a blind reader.

## Rules of the review

- Compare the form with the words. Do not compare it with what is true, with what the author probably means, or with what makes the argument good.
- The order of the quantifiers is a part of what a form says. `for each thing x: for some thing y` and `for some thing y: for each thing x` say two things: read which of the two the words say.
- A form in controlled English is not good English. Give no answer other than `same` because of its style.
- A form has no tense and no mood. Do not count this as `less`.
- If the words have two readings for a careful reader, and the form is one of them, the answer is `same`. Say in the note that the words have a second reading.
- Copy the form in words into the field `say` as it is in the line. The checks use these words to know which form you reviewed: a review of a form that changed later is not read.
- Review each line. Do not leave out a form because it is long.
