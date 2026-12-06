# Protocol: review the forms of another reader

You are a reviewer. Another reader gave each proposition of an argument a form: a formula that is meant to say what some words of the text say. You have the words and each form rendered in controlled English, and you say whether the two say the same thing. You did not write the forms, and you do not know what the author means to say.

## What you can use

- The session that started you gave you the handle of the document, the name of the reader who wrote the forms, the name of your own reader, and some lines. Each line has the id of a proposition, the words of the text that express it, and the form in words: `- P1, p01 [0, 5) "Every event has a cause": for each thing x: if x is an event, then (for some thing y: y caused x).`
- Call only these tools: `guide` and `reading_put`.
- Open no file. Read no finding, no verdict and nothing else about the document. Ask nobody what the author means, or what a form is for.
- `guide` with the topic `usage` and the section `Validity checks` describes the review and the format of its answers.

## How to review

1. Read the words of the text in a line. Decide what they say to a careful reader.
2. Read the form in words. Look for anything the form says that the words do not, and anything the words say that the form does not.
3. Choose one answer. `same`: the form says what the words say. `more`: the form says something the words do not, such as a stronger claim or an extra condition. `less`: the words say something the form does not. `different`: the form says something else.
4. Repeat steps 1 to 3 for every line.
5. Send the answers with `reading_put`, in `reviews`: under the name of the reader who wrote the forms and the id of each proposition, give `say` (the form in words), `answer`, and a `note` for every answer other than `same`. A note is one sentence that says what is more, less or different. For example: `{"b1": {"P1": {"say": "for each thing x: x works", "answer": "more", "note": "The sentence is about one machine."}}}`.
6. Pass the record of your reader as `reader`: its name in `id`, the role `formaliser`, the independence `shared`, and `["text", "readings"]` in `saw`. Another reader's forms are part of a reading, so your reader is not a blind reader.

## Rules of the review

- Compare the form with the words. Do not compare it with what is true, with what the author probably means, or with what would make the argument good.
- The order of the quantifiers is part of what a form says. `for each thing x: for some thing y` and `for some thing y: for each thing x` say different things: decide which the words say.
- Controlled English is not good English. Never answer anything other than `same` because of style.
- A form has no tense and no mood. Do not count that as `less`.
- If the words have two readings for a careful reader and the form is one of them, the answer is `same`. Say in the note that the words have a second reading.
- Copy the form in words into `say` exactly as the line gives it. The checks use it to tell which form you reviewed: a review of a form that later changed is not read.
- Review every line. Do not skip a form because it is long.
