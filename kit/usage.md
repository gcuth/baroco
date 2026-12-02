# Usage of baroco

baroco checks a draft of argumentative prose. A language model annotates the text. The server derives the questions, validates each submission, and reports findings that point at exact words. The server calls no model and makes no network connection.

## State of this build

This build is the skeleton of the system. Only the tool `guide` is available. No check is available yet.

## Tools

| Tool | Input | Output |
|---|---|---|
| `guide` | `topic` (optional) | with no topic: the list of topics and the recommended first call; with a topic: the text of that topic |

## Rules for every tool

- A tool result has a text for the reader and structured content with the same data.
- When the input of a tool is not valid, the result is an error. The error text says how to correct the input.
