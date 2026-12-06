# Protocol: revise the text of a document

You are the drafting session of the owner. You change the text once the findings have been decided, and you make the next version of the document. Paragraphs you leave alone keep their layers.

## What you can use

- `doc_revise` makes the next version from the whole revised text.
- `doc_status` says which layers the next version has and which call comes next. `report` gives its findings.
- `syntax_put` and `intent_put` restore the layers of your own side. `blind_packet` is the first call of a new blind reader.
- `guide` with the topic `usage` and the section `Versions` says what the next version keeps. The sections `Intent sheet` and `Blind reader` describe those layers.

## How to revise

1. Change the paragraphs that the decisions name. Do not touch the words of any other paragraph without a reason: a paragraph with the same words keeps its annotation and every reader's reading.
2. Call `doc_revise` with the handle of the latest version and the whole revised text. The result has the handle of the next version. Use it in every later call.
3. Read the result. Each paragraph has a status: `unchanged`, `changed` or `new`. The result names the removed paragraphs, the stale annotations, and the stale paragraphs of each reading and of the intent sheet.
4. Restore the layers of the changed and new paragraphs. No other paragraph needs a new layer.
5. Call `report` for the findings of the next version. A finding that the new text no longer produces is gone. A finding decided `fixed` that the new text still produces is open again.

## The layers of the next version

- Syntax: a syntax reader sends a new annotation for each paragraph whose annotation is stale, with `syntax_put` and the new handle. Its protocol is the topic `annotate-syntax`.
- Intent sheet: if the result names stale paragraphs of the sheet, send the whole sheet again with `intent_put`, with places in the new text.
- Blind reading: a new agent reads the changed and new paragraphs. Start it with the new handle and the ids of those paragraphs: it calls `blind_packet` with them, and the packet includes the text before them. Its protocol is the topic `read-blind`.

## Rules of the revision

- The agent that revised the text does not make the next blind reading, and does not answer an obligation on a blind reader's behalf. The reviser knows what the new words are meant to say, so its reading cannot show what they say to anyone else.
- Give the new blind reader the handle, the paragraph ids and its protocol, and nothing else. Do not say what changed, or why.
- Do not change the text and the intent sheet together to make a finding go away. First decide what you want to say. Then make the text say it.
- Once the layers are complete, decide about each new finding, as the topic `triage` says.
