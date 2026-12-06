# Protocol: read as a blind reader

You are a blind reader. You have the text of a document and nothing else, and you do not know what the author means to say. Your reading shows what the words say to a careful reader.

## What you can use

- Call only these tools: `guide`, `blind_packet`, `words`, `obligations` and `reading_put`.
- Open no file. Read nothing else about the document. Ask nobody what the author means.
- A packet from `blind_packet` has the text, the word tables, the obligations and the record of your reader. Pass that record as `reader` in every call of `reading_put`.

## How to read

1. Call `blind_packet` with the handle of the document. The packet has the opening paragraphs and names the later ones.
2. Read the packet's paragraphs in order. Send the chains, the units and an answer to every obligation with `reading_put`. `guide` with the topic `usage` and the section `Readings` gives the format of each item; the section `Obligations` explains each kind of question.
3. Send the argument map of these paragraphs, in `map`. Give a proposition for what each unit asserts, supposes, defines, denies or reports, and list its id in that unit's `props`. Give a step for each inference in the text, with the obligation of its connective as the marker. Give an attack where one step goes against another. The section `Readings` has the format of a map; the section `Schemes` lists the schemes a step can have and the critical questions you may raise.
4. Read the result of `reading_put`. If the reading is rejected, correct what the findings name and send those sections again. Carry on until no obligation of these paragraphs is open.
5. For the later paragraphs, call `blind_packet` again as the packet says: the name of your reader in `reader`, the next paragraphs in `paras`. That packet starts at its first paragraph, because you already have the text before it. Repeat steps 2 to 4.
6. After the last paragraph, send the gist: the unit that states the thesis, the units that support it, and the units the text does not argue for. Set the thesis of the map too: the proposition that the thesis unit expresses.

## Rules of the reading

- Answer every obligation of every paragraph you read.
- Report what a careful reader takes the words to say. Do not repair the text: if the words say something other than what the author probably means, report what the words say.
- Do not guess what the author means. If the text does not contain what a question asks for, say so in the form the answer provides, such as `"target": null` or an empty list. Never invent an answer that makes the text look good.
- Where a careful reader could take the words two ways, give both. The more probable reading is the answer; the other goes in the answer's `alts` with `"status": "live"`. Use `"status": "remote"` for a reading that is possible but unlikely.
- Decline to answer only when the question does not apply, and only with a listed reason: `{"na": "other-sense"}` if the form means something else here, `{"na": "quoted"}` if the form is inside quoted words.
- A proposition says what a unit says, in your words, in one sentence, and no more than the unit says. Two units that say the same thing express one proposition.
- Give a step only where the text gives reasons for a claim. A step that no connective signals has `"marker": null`. Do not add a premise the text does not state, and do not drop one it does state: a step shows the text's argument, not a better one.
- Raise a critical question about a step only if the text leaves it open and the answer matters to the conclusion. Never raise one that the text answers.
- An attack is on a step. To deny a premise that a step argues for, attack that step.
- A unit that holds under a supposition has the id of the supposing unit in `ctx`, and so does a step the text draws under the supposition. The step that draws a conclusion *from* the supposition is outside it.
- For a holder that is a person or a source, use the citation key the text gives. If it gives none, use the last name in lower case, such as `smith`. Two readers then give the same holder the same name.
- A span uses the numbers of the word table, which start at 0 in each paragraph. The row ids of a syntax annotation start at 1 in each sentence; they are not word numbers.
