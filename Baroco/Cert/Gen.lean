import Baroco.Cert.Tie
import Baroco.Oblig.Discharge
import Baroco.Source.Cover
import Baroco.Style.Audit

/-!
# The certificate file of a document

A certificate is a Lean file that the executable writes for a version of a
document and for the reading of one reader (the specification, section 16).
Lean checks the file. This module writes the parts of the file: the literals,
the `#guard` lines that tie each literal to its file, and the theorems.

A literal is a definition whose value is data: the source, its blocks, the
words, the lexicon, the syntax annotations in force, the obligations and the
reading. The reading has its argument map and its forms. The file states
each later item about these literals.

The value of a literal is the printed form of the data (the instance `Repr`
of its type), on one line. A text of a client is in the file only as a string
literal or as a character literal of this printed form, so the file has no
Lean code of a client.

A value has no line break, because Lean reads the columns of a structure
that has more than one line: each field must start at the column of the first
field or after it. The printed form of a structure in an argument of a
constructor, such as `some { ... }`, does not keep this rule when it has more
than one line.

A `#guard` line reads a file of the workspace by its path from the directory
of the certificate file, `cert/` in the directory of the version (the
specification, section 6.5). The documents of the lexicon are not files of
the version: the MCP server writes the documents that it sent to the
directory `cert/lexicon/`.

A theorem states the result of one check for the literals, and the kernel of
Lean evaluates the check (`decide +kernel`). The statement has the exact
result: a list that is not empty when the check finds something. So the
certificate describes the document as it is.
-/

namespace Baroco.Cert

open Baroco.Source
open Std (Format)

/-- A literal of a certificate file: a definition whose value is data. -/
structure Literal where
  /-- The name of the definition. -/
  name : String
  /-- The type of the definition, as Lean text. -/
  type : String
  /-- What the literal holds: the text of its documentation comment. -/
  says : String
  /-- The value, as Lean text. -/
  value : Format

/-- The text of a value on one line. The width is larger than each value, so the printer
puts a space at each place where it can break a line. -/
def flat (value : Format) : String := (Format.group value).pretty (width := 2 ^ 62)

/-- The text of a literal: its documentation comment, and its definition with the value on
one line. -/
def Literal.text (literal : Literal) : String :=
  s!"/-- {literal.says} -/\ndef {literal.name} : {literal.type} :=\n  {flat literal.value}\n"

/-- The literals of a certificate, in the order of the file. -/
def literals (subject : Subject) : List Literal :=
  [{ name := "source"
     type := "List Char"
     says := "The characters of the source."
     value := repr subject.source },
   { name := "parts"
     type := "List Baroco.Source.Part"
     says := "The blocks of the source, with their paragraph ids."
     value := repr subject.parts },
   { name := "words"
     type := "List (Baroco.Source.ParaId × List Baroco.Source.Word)"
     says := "The words of each block of text."
     value := repr (wordsOf subject.blocks) },
   { name := "lexicon"
     type := "Baroco.Lexicon"
     says := "The lexicon."
     value := repr subject.lexicon },
   { name := "settings"
     type := "Baroco.Style.Settings"
     says := "The settings of the owner for the style rules, from the documents of the lexicon."
     value := repr subject.settings },
   { name := "annotations"
     type := "List Baroco.Cert.Annotated"
     says := "The syntax annotation in force for each paragraph that has one: the " ++
             "paragraph, the reader and the sentences of the file."
     value := repr subject.annotations },
   { name := "parses"
     type := "List (Baroco.Source.ParaId × Baroco.Parse)"
     says := "The typed rows of each annotation."
     value := repr subject.parses },
   { name := "obligations"
     type := "Baroco.Oblig.Asked"
     says := "The obligations of the document."
     value := repr subject.asked },
   { name := "reading"
     type := "Baroco.Read.Reading"
     says := "The reading, with its argument map and its forms."
     value := repr subject.reading }]

/-- The Lean text of the file with the path `path` from the directory of the certificate
file. -/
def included (path : String) : String := s!"include_str {repr path}"

/-- The Lean text of a list of files. -/
def includedAll (paths : List String) : String :=
  s!"[{", ".intercalate (paths.map included)}]"

/-- The `#guard` lines of a certificate, in the order of the literals that they tie. The
literals `parses` and `obligations` have no file: they come from the other literals. -/
def guards (subject : Subject) : List String :=
  let words := subject.blocks.map fun block => s!"../{block.id}.words.json"
  let lexicon := subject.documents.map fun name => s!"lexicon/{name}.json"
  let rows := subject.annotations.map fun (para, reader, _) =>
    s!"../syntax/{reader}/{para}.conllu"
  [s!"#guard {``isSource} ({included "../source.md"}) source",
   s!"#guard {``areBlocks} ({included "../blocks.json"}) source parts",
   s!"#guard {``areWords} {includedAll words} parts words",
   s!"#guard {``isLexicon} {includedAll lexicon} lexicon",
   s!"#guard {``areSettings} {includedAll lexicon} settings",
   s!"#guard {``areAnnotations} {includedAll rows} annotations",
   s!"#guard {``isReading} ({included s!"../readings/{subject.reading.reader.id}/reading.json"}) " ++
     "parts reading"]

/-- The Lean text of the blocks of text of the literal `parts`. -/
def blocksText : String := s!"({``textBlocks} parts)"

/-- The definitions of a certificate file that are no literals: each one is a function of
literals, and the theorems name it. -/
def definitions : List String :=
  ["/-- The document, as each check reads it. -/\n" ++
   s!"def doc : {``Doc} :=\n  {``Doc.of} {blocksText} lexicon parses\n",
   "/-- The document as the style rules read it: with the waivers in the source. -/\n" ++
   s!"def styled : {``Doc} :=\n  {``Style.waived} doc parts\n"]

/-- A theorem of a certificate file: the result of one check. -/
structure Theorem where
  /-- The name of the theorem. -/
  name : String
  /-- What the theorem is about: the text of its documentation comment. It has no text of
  a client. -/
  says : String
  /-- The statement, as Lean text. -/
  statement : String
  /-- The result that the statement has, as a sentence for a person. -/
  states : String

/-- The text of a theorem: its documentation comment, its statement, and the proof by the
kernel. -/
def Theorem.text (item : Theorem) : String :=
  s!"/-- {item.says} -/\ntheorem {item.name} :\n    {item.statement} := by\n  decide +kernel\n"

/-- The words `count things`, with the plural form of the noun for a count that is not 1. -/
private def counted (count : Nat) (noun : String) (plural : String := noun ++ "s") : String :=
  s!"{count} {if count == 1 then noun else plural}"

/-- The theorems about the layers that the checks read: the blocks and the words, the syntax
annotations, the obligations, and what the reading does with them. -/
def layerTheorems (subject : Subject) : List Theorem :=
  let annotations := subject.annotations.length
  let obligations := subject.asked.obligations
  let scope := Oblig.readParas subject.blocks subject.reading
  let left := Oblig.openIds subject.reading obligations
  [{ name := "cover_ok"
     says := "The blocks fit the source: each byte of the source is in one block or is " ++
             "whitespace, and each token and each word of a block is the text at its bytes."
     statement := s!"{``Source.Cover.check} source parts = []"
     states := "The blocks, the tokens and the words fit the source." },
   { name := "syntax_wf"
     says := "Each syntax annotation in force is a correct annotation of the words of its " ++
             "paragraph, and the literal `parses` has its typed rows."
     statement := s!"{``typed} {blocksText} annotations = some parses"
     states :=
       if annotations == 0 then "No paragraph has a syntax annotation in force."
       else
         s!"The {counted annotations "syntax annotation"} in force " ++
         s!"{if annotations == 1 then "is a correct annotation" else "are correct annotations"}" ++
         " of the words." },
   { name := "obligations_are"
     says := "The literal `obligations` has the obligations that the document raises."
     statement := s!"{``Oblig.asked} doc = obligations"
     states := s!"The document raises {counted obligations.length "obligation"}." },
   { name := "reading_wf"
     says := "The reading has no fault of its form."
     statement := s!"{``Read.validate} {blocksText} reading = []"
     states := "The reading has no fault of its form." },
   { name := "reading_scope"
     says := "The paragraphs that the reading reads: those with a unit or an answer."
     statement := s!"{``Oblig.readParas} {blocksText} reading = {flat (repr scope)}"
     states :=
       if scope.isEmpty then "The reading reads no paragraph."
       else
         s!"The reading reads {counted scope.length "paragraph"}: " ++
         s!"{", ".intercalate (scope.map (·.toString))}." },
   { name := "open_obligations"
     says := "The obligations with no answer, in the paragraphs that the reading reads."
     statement :=
       s!"{``Oblig.openIds} reading obligations.obligations = {flat (repr left)}"
     states :=
       if left.isEmpty then "The reading leaves no obligation open."
       else
         s!"The reading leaves {counted left.length "obligation"} open: " ++
         s!"{", ".intercalate left}." }]

/-- The theorems about the style rules: the rules that do not run, the audit of the pack
`clarity`, and the rules of each pack that fail. The rules read the document as the reader
of the reading reads it. The pack `clarity` has a theorem only if the audit certifies it
(the specification, section 12.2). -/
def styleTheorems (subject : Subject) : List Theorem :=
  let doc := subject.styled
  let readings := [subject.reading]
  let idle := Style.idle subject.settings doc readings
  let audit := Style.clarityAudit doc
  let packs := Style.packs.filter fun pack =>
    pack.name != Style.auditedPack || audit.certifies
  [{ name := "style_idle"
     says := "The style rules that do not run: a rule that is off, and a rule that needs a " ++
             "layer that the version does not have."
     statement := s!"{``Style.idle} settings styled [reading] = {flat (repr idle)}"
     states :=
       if idle.isEmpty then "Each style rule runs."
       else
         s!"{counted idle.length "style rule"} " ++
         s!"{if idle.length == 1 then "does" else "do"} not run: {", ".intercalate idle}." },
   { name := "audit_clarity"
     says := "The audit of the pack clarity: the verbs and the nouns with no decision, and " ++
             "the paragraphs with no syntax annotation in force."
     statement := s!"{``Style.clarityAudit} styled = {flat (repr audit)}"
     states :=
       if audit.certifies then
         "The audit certifies the pack clarity: each paragraph with a word has a syntax " ++
         "annotation in force, and the lists of the audit are empty."
       else
         "The audit does not certify the pack clarity, so the file has no theorem " ++
         s!"style_clarity: {", and ".intercalate audit.reasons}." }] ++
  packs.map fun pack =>
    let failing := Style.failing subject.settings doc readings pack.name
    { name := s!"style_{pack.name}"
      says := s!"The rules of the pack {pack.name} that fail: each rule that runs and has a " ++
              "finding."
      statement :=
        s!"{``Style.failing} settings styled [reading] {repr pack.name} = {flat (repr failing)}"
      states :=
        if failing.isEmpty then s!"No rule of the pack {pack.name} has a finding."
        else
          s!"{counted failing.length "rule"} of the pack {pack.name} " ++
          s!"{if failing.length == 1 then "has" else "have"} a finding: " ++
          s!"{", ".intercalate failing}." }

/-- The theorems of a certificate, in the order of the file. -/
def theorems (subject : Subject) : List Theorem := layerTheorems subject ++ styleTheorems subject

/-- The name of the namespace of a certificate file. -/
def space : String := "Certificate"

/-- The first lines of a certificate file. -/
def header : String :=
  "import Baroco\n\n" ++
  "/-!\n# Certificate\n\n" ++
  "The executable `baroco` wrote this file for a version of a document and for the reading\n" ++
  "of one reader. Each literal is data of the workspace, and a `#guard` line ties it to its\n" ++
  "file. Each theorem states the result of one check, and the kernel of Lean evaluates the\n" ++
  "check. Do not change the file: write it again with `certify`.\n-/\n\n" ++
  s!"namespace {space}\n"

/-- The text of the certificate file of a subject. -/
def file (subject : Subject) : String :=
  "\n".intercalate (header :: (literals subject).map (·.text)) ++ "\n" ++
  "\n".intercalate (guards subject) ++ "\n\n" ++
  "\n".intercalate (definitions ++ (theorems subject).map (·.text)) ++ s!"\nend {space}\n"

end Baroco.Cert
