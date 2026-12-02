import Baroco.Command.Version
import Baroco.Lexicon.Audit
import Baroco.Wire.Document
import Baroco.Wire.Lexicon
import Baroco.Wire.Log

/-!
# The subcommand `lexicon`

`lexicon` shows the lexicon of a request and compares a document with it. The
field `op` names the operation.

`get` gives the merged lexicon: the members of each class, the register of
each word that has one, and the drops. With the name of a class in the field
`cls`, it gives this class only.

`audit` lists the words of a version of a document that nobody classified: a
word that is not in the list of common words, has no register and is in no
class. The request holds the list of common words in the field `common`.
`Baroco/Lexicon/Audit.lean` describes the audit.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source

/-- The names of the classes of a lexicon, in the order of the names. -/
private def classNames (lexicon : Lexicon) : List String :=
  sortBy (· < ·) (lexicon.classes.map (·.1))

/-- The classes of a response: for each of the classes `names`, its members. -/
private def classesJson (lexicon : Lexicon) (names : List String) : Json :=
  Json.mkObj <| names.map fun name =>
    (name, Json.arr ((lexicon.entries name).map Wire.memberJson).toArray)

/-- The operation `get`: the merged lexicon, or one class of it. -/
private def get (fields : Wire.Fields) (lexicon : Lexicon) : Wire.Decoded (List (String × Json)) := do
  let names := classNames lexicon
  let registers := sortBy (fun first second => first.1 < second.1) lexicon.register
  let chosen ← (fields.optional "cls").mapM fun cursor => do
    let name ← cursor.string
    unless names.contains name do
      throw ⟨"unknown-class",
        s!"The lexicon has no class \"{name}\". The classes are: {", ".intercalate names}."⟩
    pure name
  let shown := (chosen.map fun name => [name]).getD names
  let text := match chosen with
    | some name =>
      [s!"Class {name}: {counted (lexicon.entries name).length "member"}.",
       ", ".intercalate ((lexicon.entries name).map (·.text))]
    | none =>
      [s!"The lexicon has {names.length} class{if names.length == 1 then "" else "es"}, " ++
       s!"{counted registers.length "register"} and {counted lexicon.drops.length "drop"}."] ++
      (names.map fun name => s!"{name}: {counted (lexicon.entries name).length "member"}") ++
      (if registers.isEmpty then [] else
        [s!"Registers: {", ".intercalate (registers.map fun (word, register) =>
          s!"{word} ({register.toString})")}."]) ++
      (if lexicon.drops.isEmpty then [] else
        [s!"Drops: {", ".intercalate (lexicon.drops.map fun (name, member) =>
          s!"{member.text} from {name}")}."])
  pure [
    ("classes", classesJson lexicon shown),
    ("register", Json.mkObj (registers.map fun (word, register) => (word, register.toString))),
    ("drops", Json.arr (lexicon.drops.map fun (name, member) =>
      Json.mkObj [("cls", name), ("member", Wire.memberJson member)]).toArray),
    ("text", "\n".intercalate text)]

/-- The operation `audit`: the words of a version of a document that nobody classified. -/
private def auditOp (fields : Wire.Fields) (lexicon : Lexicon) :
    Wire.Decoded (List (String × Json)) := do
  let docCursor ← fields.required "doc"
  let some handle := Wire.Handle.parse (← docCursor.string)
    | docCursor.mustBe "a handle such as \"essay-3f9a@v001\""
  let document ← fields.document
  let isCommon ← (← fields.required "common").wordSet
  let undecided := audit isCommon lexicon document.blocks
  let line (word : Undecided) : String :=
    s!"{word.form}: {counted word.count "place"}, first in {word.para} " ++
    s!"[{word.span.start}, {word.span.stop})"
  let rest := undecided.length - Wire.findingLimit
  let text := match undecided.length with
    | 0 => [s!"Audit of {handle}: each word is in the list of common words or has a register."]
    | total =>
      [s!"Audit of {handle}: {counted total "word"} {if total == 1 then "is" else "are"} not in " ++
       s!"the list of common words and {if total == 1 then "has" else "have"} no register."] ++
      (undecided.take Wire.findingLimit).map line ++
      (if rest == 0 then [] else
        [s!"... and {counted rest "more word"}. The structured content has each word."]) ++
      [s!"{if total == 1 then "It needs" else "Each of them needs"} a register in the local " ++
       "lexicon: technical, proper, rare or plain."]
  pure [
    ("doc", handle.toString),
    ("undecided", Json.arr (undecided.map fun word => Json.mkObj
      [("form", word.form), ("count", word.count), ("para", word.para.toString),
       ("span", Json.arr #[word.span.start, word.span.stop])]).toArray),
    ("total", undecided.length),
    ("text", "\n".intercalate text)]

/-- The subcommand `lexicon`. -/
def lexicon : Wire.Handler := fun request => do
  let top := Wire.Cursor.top request
  let opCursor ← (← top.anyObject).required "op"
  let op ← opCursor.string
  let result ← match op with
    | "get" => do
      let fields ← top.object ["op", "lexicon", "cls"]
      get fields (← fields.lexicon)
    | "audit" => do
      let fields ← top.object (["op", "lexicon", "doc", "common"] ++ Wire.documentFields)
      auditOp fields (← fields.lexicon)
    | _ => opCursor.mustBe "\"get\" or \"audit\""
  pure <| Json.mkObj (("op", (op : Json)) :: result)

end Baroco.Command
