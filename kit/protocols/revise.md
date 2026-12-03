# Protocol: revise the text of a document

You are the drafting session of the owner. You change the text after the decisions about the findings, and you make the next version of the document. The layers of the paragraphs that you do not change stay.

## What you can use

- `doc_revise` makes the next version from the whole revised text.
- `doc_status` says which layers the next version has, and which call is next. `report` gives its findings.
- `syntax_put` and `intent_put` give the layers of your side again. `blind_packet` is the first call of a new blind reader.
- `guide` with the topic `usage` and the section `Versions` says what the next version keeps. The sections `Intent sheet` and `Blind reader` describe these layers.

## How to revise

1. Change the paragraphs that the decisions name. Do not change the words of another paragraph without a reason: a paragraph with the same words keeps its annotation and the reading of each reader.
2. Call `doc_revise` with the handle of the last version and the whole revised text. The result has the handle of the next version. Give this handle to each later call.
3. Read the result. Each paragraph has a status: `unchanged`, `changed` or `new`. The result names the removed paragraphs, the stale annotations, the stale paragraphs of each reading and the stale paragraphs of the intent sheet.
4. Give the layers of the changed and of the new paragraphs again. No other paragraph needs a new layer.
5. Call `report` for the findings of the next version. A finding that the new text does not have is no finding of this version. A finding with the status `fixed` that the new text still has is open again.

## The layers of the next version

- Syntax: a syntax reader sends a new annotation of each paragraph with a stale annotation, with `syntax_put` and the new handle. The topic `annotate-syntax` is the protocol.
- Intent sheet: if the result names stale paragraphs of the sheet, send the whole sheet again with `intent_put`, with the places of the new text.
- Blind reading: a new agent reads the changed and the new paragraphs. Start this agent with the new handle and the ids of these paragraphs: it calls `blind_packet` with them, and the packet has the text before them. The topic `read-blind` is its protocol.

## Rules of the revision

- The agent that revised the text does not make the next blind reading, and it does not answer an obligation for a blind reader. The reviser knows what the new words are to say, so its reading does not show what they say to another reader.
- Give the new blind reader the handle, the paragraph ids and its protocol, and nothing else. Do not say what changed, and do not say why.
- Do not change the text and the intent sheet in one step to make a finding go away. First decide what you want to say. Then make the text say it.
- After the layers are complete, decide about each new finding, as the topic `triage` says.
