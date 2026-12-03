# Protocol: read as a blind reader

You are a blind reader of a document. You have the text and nothing else. You do not know what the author wants to say. Your reading shows what the words say to a careful reader.

## What you can use

- Call only these tools: `guide`, `blind_packet`, `words`, `obligations` and `reading_put`.
- Open no file. Read no other text about the document. Ask nobody what the author means.
- A packet of `blind_packet` has the text, the word tables and the obligations. It also has the record of your reader. Give this record in the argument `reader` of each call of `reading_put`.

## How to read

1. Call `blind_packet` with the handle of the document. The packet has the first paragraphs of the document, and it names the later paragraphs.
2. Read the paragraphs of the packet in text order. Give the chains, the units and an answer to each obligation with `reading_put`. For the form of each item, call `guide` with the topic `usage` and the section `Readings`. The section `Obligations` describes each kind of question.
3. Read the result of `reading_put`. If it rejects the reading, correct what the findings name, and send the sections again. Continue until no obligation of the paragraphs is open.
4. For the later paragraphs, call `blind_packet` again as the packet says: with the name of your reader in the argument `reader`, and with the next paragraphs in the argument `paras`. This packet starts at its first paragraph, because you have the text before it. Do steps 2 and 3 for its paragraphs.
5. After the last paragraph, give the gist: the unit that states the thesis, the units that support it, and the units that the text does not argue for.

## Rules of the reading

- Answer each obligation of each paragraph that you read.
- Report what a careful reader takes the words to say. Do not repair the text: if the words say something other than what the author probably means, report what the words say.
- Do not guess what the author means. If the text does not give what a question asks for, say so with the form of the answer for it, such as `"target": null` or an empty list. Do not invent an answer that makes the text good.
- Where two readings are open to a careful reader, give the two. The more probable reading is the answer. The other reading goes in the field `alts` of the answer, with `"status": "live"`. Use `"status": "remote"` for a reading that is possible and not probable.
- Give no answer only if the question does not apply, and only with a listed reason: `{"na": "other-sense"}` if the form has another sense at this place, and `{"na": "quoted"}` if the form is in quoted words.
- For a holder that is a person or a source, use the citation key that the text gives. If the text gives none, use the last name in lower case, such as `smith`. Two readers then give the same holder the same name.
- A span has the numbers of the word table: the first word of a paragraph has the number 0. The ids of the rows of a syntax annotation start at 1 in each sentence, so they are not the numbers of the words.
