import Baroco.Cert.Tie
import Baroco.Oblig.Discharge
import Baroco.Source.Cover
import Baroco.State.Check
import Baroco.Style.Audit

/-!
# The certificate file of a document

A certificate is a Lean file that the executable writes for a version of a
document and for the reading of one reader (the specification, section 16).
Lean checks the file. This module writes the parts of the file: the literals,
the `#guard` lines that tie each literal to its file, and the theorems.

A literal is a definition whose value is data: the source, its blocks, the
lexicon, the syntax annotations in force, the paragraphs with their words,
the obligations and the reading. The reading has its argument map and its
forms. The file states each later item about these literals.

Three literals restate what a function gives for other literals: the typed
rows of the annotations, the paragraphs of the document and its
obligations. A theorem states each of them one time. Each later theorem
reads the literal, so the kernel does not cut the text into words again for
each check.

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

A step that the text presents as necessary has a theorem for its verdict:
its premises entail its conclusion, or they do not. The proof is the
soundness theorem of the truth table, the soundness theorem of a countermodel
that the file names, or the tactic set (the specification, section 11.5 and
11.6). A step with no verdict has no theorem, and the response says why.

The theorem of a modal step states the modal entailment for the frame
conditions of its modalities (`Baroco.Logic.ModalEntails`; the
specification, section 11.9), and a theorem before it states these
conditions for the signature of the reading. The proof is a proof of the
first-order step of the modal step, with the theorem of the library that
such a proof is a proof of the modal step. So the statement speaks of
Kripke models only, and the translation is not a part of what a reader of
the certificate trusts.

The last theorems are about the argument: the labels of the steps of the map,
and the findings of the checks of the coherence of the text for each profile.
They read the verdicts of the steps in the definition `proved`. This
definition is data of the generator, and no theorem ties it to the theorems
of the steps: its documentation comment names them.

The file ends with a line `#print axioms` for each theorem. Lean prints the
axioms of each proof, and `Baroco.Cert.Run` reads them: a proof can use
`propext`, `Classical.choice` and `Quot.sound` only.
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

/-- A name as a Lean identifier. An id of a reading and the name of a profile can have a
hyphen. -/
def ident (name : String) : String :=
  if name.all fun c => c.isAlphanum || c == '_' then name else s!"«{name}»"

/-- The text of a literal: its documentation comment, and its definition with the value on
one line. -/
def Literal.text (literal : Literal) : String :=
  s!"/-- {literal.says} -/\ndef {ident literal.name} : {literal.type} :=\n" ++
  s!"  {flat literal.value}\n"

/-- The name of the literal of the profile with the name `name`. -/
def profileName (name : String) : String := s!"profile_{name}"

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
   { name := "paras"
     type := "List Baroco.Para"
     says := "The paragraphs of the document, as each check reads them: each block of text " ++
             "with its words, its sentences, its quoted words and its typed rows."
     value := repr subject.doc.paras },
   { name := "obligations"
     type := "Baroco.Oblig.Asked"
     says := "The obligations of the document."
     value := repr subject.asked },
   { name := "reading"
     type := "Baroco.Read.Reading"
     says := "The reading, with its argument map and its forms."
     value := repr subject.reading }] ++
  subject.profiles.map fun profile =>
    { name := profileName profile.name
      type := "Baroco.State.Profile"
      says := "The profile of an assumed reader."
      value := repr profile }

/-- The Lean text of the file with the path `path` from the directory of the certificate
file. -/
def included (path : String) : String := s!"include_str {repr path}"

/-- The Lean text of a list of files. -/
def includedAll (paths : List String) : String :=
  s!"[{", ".intercalate (paths.map included)}]"

/-- The `#guard` lines of a certificate, in the order of the literals that they tie. The
literals `parses` and `obligations` have no file: they come from the other literals. The
profiles are no files of the version: the MCP server writes the documents that it sent to
the directory `cert/profiles/`. -/
def guards (subject : Subject) : List String :=
  let words := subject.blocks.map fun block => s!"../{block.id}.words.json"
  let lexicon := subject.documents.map fun name => s!"lexicon/{name}.json"
  let rows := subject.annotations.map fun (para, reader, _) =>
    s!"../syntax/{reader}/{para}.conllu"
  [s!"#guard {``isSource} ({included "../source.md"}) source",
   s!"#guard {``areBlocks} ({included "../blocks.json"}) source parts",
   s!"#guard {``areWords} {includedAll words} parts",
   s!"#guard {``isLexicon} {includedAll lexicon} lexicon",
   s!"#guard {``areSettings} {includedAll lexicon} settings",
   s!"#guard {``areAnnotations} {includedAll rows} annotations",
   s!"#guard {``isReading} " ++
     s!"({included s!"../readings/{subject.reading.reader.id}/reading.json"}) parts reading"] ++
  subject.profiles.map fun profile =>
    s!"#guard {``isProfile} ({included s!"profiles/{profile.name}.json"}) " ++
    ident (profileName profile.name)

/-- The Lean text of the blocks of text of the literal `parts`. -/
def blocksText : String := s!"({``textBlocks} parts)"

/-- The definitions of a certificate file that are no literals: each one is a function of
literals, and the theorems name it. -/
def definitions : List String :=
  ["/-- The document, as each check reads it: the paragraphs and the lexicon. The theorem " ++
   "`doc_is` says\nthat the paragraphs are those of the blocks. -/\n" ++
   s!"def doc : {``Doc} :=\n  " ++ "{ paras := paras, lexicon := lexicon }\n",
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
  /-- The proof, as Lean text. Without another proof, the kernel evaluates the check of the
  statement. -/
  proof : String := "by decide +kernel"

/-- The text of a theorem: its documentation comment, its statement and its proof. -/
def Theorem.text (item : Theorem) : String :=
  s!"/-- {item.says} -/\ntheorem {ident item.name} :\n    {item.statement} :=\n" ++
  s!"  {item.proof}\n"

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
   { name := "doc_is"
     says := "The literal `paras` has the paragraphs of the document: the words, the " ++
             "sentences and the quoted words of each block of text, with its typed rows."
     statement := s!"{``Doc.of} {blocksText} lexicon parses = doc"
     states :=
       s!"The document has {counted subject.blocks.length "block"} of text with " ++
       s!"{counted subject.doc.wordCount "word"}." },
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

/-- The Lean text of the statement that some premises entail a conclusion. -/
def entails (premises : List Logic.Form) (conclusion : Logic.Form) : String :=
  s!"{``Logic.Entails} {flat (repr premises)} {flat (reprArg conclusion)}"

/-- Why the checks have no verdict, as the end of a sentence. -/
def whyUnknown : Logic.Unknown → String
  | .modal =>
    "it has a modal operator with a term, an equality or a quantifier, and this build has " ++
    "no check for such a step"
  | .pending _ =>
    "its proof file has no run. Call check with the tier T4, and call certify again"
  | .unproved .. => "the checks found no proof and no countermodel"

/-- The Lean text of the statement that some premises entail a conclusion for some frame
conditions: the entailment of a modal step. -/
def modalEntails (frames : List Logic.Frame) (premises : List Logic.Form)
    (conclusion : Logic.Form) : String :=
  s!"{``Logic.ModalEntails} {flat (repr frames)} {flat (repr premises)} " ++
  flat (reprArg conclusion)

/-- The theorem of the frame conditions of a modal step: the condition that the signature of
the reading gives to each of its modalities for the forms of the step. The theorem of the
verdict has these conditions in its statement. A step that is no modal step that the checks
read has no such theorem. `what` names the step in a sentence, and `has` is the verb of this
sentence: `has`, or `have` for a name in the plural. -/
def framesTheorem (sig : Logic.Signature) (stem what : String) (premises : List Logic.Form)
    (conclusion : Logic.Form) (has : String := "has") : Option Theorem :=
  if !Logic.isModalStep premises conclusion then none else
    let named := (Validity.framesOf sig premises conclusion).map fun (name, frame) =>
      s!"{frame.name} for the modality {name}"
    some
      { name := s!"{stem}_frames"
        says := "The frame condition of each modality of the signature for the forms of " ++
                "the step: the condition of a modality of these forms, and no condition " ++
                "for each other modality."
        statement :=
          s!"{``Logic.Signature.framesFor} reading.forms.sig " ++
          s!"{flat (repr (conclusion :: premises))} = " ++
          flat (repr (sig.framesFor (conclusion :: premises)))
        states :=
          s!"{what} {has} the frame condition{if named.length == 1 then "" else "s"} " ++
          s!"{joined named}." }

/-- The Lean text of the statement that some premises entail a conclusion, for forms of the
signature `sig`: the modal entailment for the frame conditions of the modalities of a modal
step that the checks read, and the entailment of first-order logic for each other step. -/
def entailment (sig : Logic.Signature) (premises : List Logic.Form) (conclusion : Logic.Form) :
    String :=
  if Logic.isModalStep premises conclusion then
    modalEntails (sig.framesFor (conclusion :: premises)) premises conclusion
  else entails premises conclusion

/-- The Lean text of the proof that the premises of a step entail a form, as the checks read
the step for the signature `sig` (`Logic.Signature.pose`): the soundness theorem of the truth
table, or the tactic set. For a modal step, the proof of the tactic set states the
first-order step, so the tactic set reads literal forms. -/
def basisProof (sig : Logic.Signature) (premises : List Logic.Form) (conclusion : Logic.Form)
    (form : Logic.Form) : Logic.Proof → String
  | .table => s!"{``Logic.propValid_sound} (by decide +kernel)"
  | .script =>
    if Logic.isModalStep premises conclusion then
      s!"by show {entails (sig.pose premises conclusion).1 form}; baroco_fo"
    else "by baroco_fo"

/-- The Lean text of the proof of the statement of a step (`entailment`), from the text of a
proof of the step as the checks read it. The proof of a modal step goes through the theorem
that a proof of its first-order step is a proof of the modal step. -/
def liftedProof (sig : Logic.Signature) (premises : List Logic.Form) (conclusion : Logic.Form)
    (proof : String) : String :=
  if Logic.isModalStep premises conclusion then
    s!"{``Logic.modalEntails_of_entails} (base := {sig.preds.length}) " ++
    s!"(here := {sig.consts.length}) ({proof})"
  else proof

/-- The theorem of a verdict for some forms of the signature `sig`, or the reason why the
verdict has no theorem. `stem` starts the name of the theorem, and `what` names the step in a
sentence, such as `The step s1`.

The theorem of a modal step that the checks read states the modal entailment for the frame
conditions of the modalities of the step (`Logic.ModalEntails`). Its proof is the proof of
the first-order step of the modal step (`Logic.Signature.pose`), with the theorem that such
a proof is a proof of the modal step. A modal step that is not valid has the Kripke model
of its countermodel in its proof. -/
def verdictTheorem (sig : Logic.Signature) (stem what : String) (premises : List Logic.Form)
    (conclusion : Logic.Form) (result : Logic.Result) : Except String Theorem :=
  let modal := Logic.isModalStep premises conclusion
  let goal := (sig.pose premises conclusion).2
  let numbers := s!"(base := {sig.preds.length}) (here := {sig.consts.length})"
  let statement := entailment sig premises conclusion
  let basis := basisProof sig premises conclusion
  let assumed :=
    ((Validity.framesText (Validity.framesOf sig premises conclusion)).map (" " ++ ·)).getD ""
  let valid (states proof : String) : Theorem :=
    { name := s!"{stem}_valid"
      says :=
        if modal then
          "The premises of the step entail its conclusion, for the frame conditions of its " ++
          "modalities."
        else "The premises of the step entail its conclusion."
      statement
      states := s!"{what} is valid{states}.{assumed}"
      proof := liftedProof sig premises conclusion proof }
  match result.verdict, result.consistency with
  | .valid .table, _ =>
    pure <| valid ": its truth table has no row with true premises and a false conclusion"
      (basis goal .table)
  | .valid .script, _ =>
    pure <| valid ": Lean checks a proof of the tactic set" (basis goal .script)
  | .trivial, .inconsistent how =>
    pure <| valid " for a trivial reason: its premises are inconsistent"
      s!"{``Logic.Entails.of_fls} ({basis .fls how})"
  | .trivial, _ => throw s!"{what} has no theorem: the checks do not say how it is valid."
  | .invalid model, _ =>
    pure
      { name := s!"{stem}_invalid"
        says :=
          if modal then
            "The premises of the step do not entail its conclusion for the frame " ++
            "conditions of its modalities: each premise is true and the conclusion is " ++
            "false in a world of the Kripke model of the proof."
          else
            "The premises of the step do not entail its conclusion: each premise is " ++
            "true and the conclusion is false in the model of the proof."
        statement := s!"¬ {statement}"
        states :=
          s!"{what} is not valid: its premises are true and its conclusion is false in a " ++
          (if modal then s!"world of a Kripke model with {counted (model.n + 1) "world"}."
           else s!"model with {counted (model.n + 1) "thing"}.") ++ assumed
        proof :=
          if modal then
            s!"{``Logic.countermodel_refutes_modal} {numbers} {flat (reprArg model)} " ++
            "(by decide +kernel)"
          else s!"{``Logic.countermodel_refutes} {flat (reprArg model)} (by decide +kernel)" }
  | .unknown why, _ => throw s!"{what} has no theorem: {whyUnknown why}."

/-- The theorems about the steps that the text presents as necessary, and the reasons why a
step or an alternative has no theorem. A step with a form of each proposition has a theorem
for its forms and a theorem for its verdict, and so has each live alternative of these
forms. A modal step with a theorem for its verdict has a theorem for its frame conditions
too. -/
def stepTheorems (subject : Subject) : List Theorem × List String :=
  let sig := subject.reading.forms.sig
  let each : List (List Theorem × List String) := subject.steps.map fun found =>
    let id := found.step.id
    match found.judged with
    | .unformalised props =>
      ([], [s!"The step {id} has no theorem: {", ".intercalate props} " ++
            s!"{if props.length == 1 then "has" else "have"} no form."])
    | .judged premises conclusion result =>
      let forms : Theorem :=
        { name := s!"step_{id}_forms"
          says := "The forms of the premises and of the conclusion of the step, from the " ++
                  "texts of the reading."
          statement :=
            s!"{``Validity.stepForms} reading {repr id} = " ++
            s!"some ({flat (repr premises)}, {flat (repr conclusion)})"
          states :=
            s!"The step {id} has the forms of {counted premises.length "premise"} and of " ++
            "its conclusion." }
      let alternatives := found.alternatives.zipIdx.map fun (alt, index) =>
        let what :=
          s!"With the alternative {alt.number} of the form of {alt.prop}, the step {id}"
        let stem := s!"alt_{id}_{index + 1}"
        (({ name := s!"{stem}_forms"
            says := "The forms of the step with a live alternative of the form of one " ++
                    "proposition, from the texts of the reading."
            statement :=
              s!"{``Validity.alternativeForms} reading {repr id} {repr alt.prop} " ++
              s!"{alt.number} = some ({flat (repr alt.premises)}, {flat (repr alt.conclusion)})"
            states := s!"{what} has the forms of the alternative." } : Theorem) ::
           (framesTheorem sig stem what alt.premises alt.conclusion).toList,
         verdictTheorem sig stem what alt.premises alt.conclusion alt.result)
      let (stem, what) := (s!"step_{id}", s!"The step {id}")
      let verdict := verdictTheorem sig stem what premises conclusion result
      let verdicts := verdict :: alternatives.map (·.2)
      let stated := match verdict with
        | .ok item => forms :: (framesTheorem sig stem what premises conclusion).toList ++ [item]
        | .error _ => [forms]
      (stated ++ alternatives.flatMap fun (ties, verdict) =>
          match verdict with
          | .ok item => ties ++ [item]
          | .error _ => [],
       verdicts.filterMap fun
         | .ok _ => none
         | .error why => some why)
  (each.flatMap (·.1), each.flatMap (·.2))

/-- The definition of what the logic knows of the reading, for the checks of tier T3. The
value is data that the theorems of the steps prove. -/
def provedText (subject : Subject) : String :=
  "/-- What the logic knows of the reading, for the checks of the coherence of the text: " ++
  "the verdicts\nof the steps, and the commitments of the author if the logic refutes " ++
  "them. Each step of\n`valid` has a theorem `step_<id>_valid` of this file, each step of " ++
  "`invalid` has a theorem\n`step_<id>_invalid`, and a clash has the theorem " ++
  "`commitments_clash`. -/\n" ++
  s!"def proved : {``State.Proved} :=\n  {flat (repr subject.proved)}\n"

/-- The numbers of some findings for each check, in the order of the ids of the checks, as
in `ARG-THESIS-OUT 1, READ-CLAIM-BARE 2`. -/
private def byCheck (checks : List String) : String :=
  ", ".intercalate <| (sortBy (· < ·) checks.eraseDups).map fun check =>
    s!"{check} {(checks.filter (· == check)).length}"

/-- The theorems about the argument and about the coherence of the text: the commitments of
the author if the logic refutes them, the labels of the steps of the map, and the findings
of tier T3 for each profile. They read the definition `proved`. Commitments with a modal form
have a theorem for their frame conditions, and their clash is a modal entailment
(`entailment`). -/
def argumentTheorems (subject : Subject) : List Theorem :=
  let proved := subject.proved
  let commitments := subject.known.commitments
  let sig := subject.reading.forms.sig
  let clash : List Theorem := match commitments.consistency with
    | .inconsistent how =>
      [{ name := "commitments_forms"
         says := "The forms of the commitments of the author, each one time: a denial is " ++
                 "the denial of the form."
         statement :=
           s!"{``Validity.commitmentForms} doc obligations reading = " ++
           flat (repr commitments.forms)
         states :=
           s!"The commitments of the author have {counted commitments.forms.length "form"}." }] ++
      (framesTheorem sig "commitments" "The commitments of the author" commitments.forms .fls
        "have").toList ++
      [{ name := "commitments_clash"
         says := "The commitments of the author are inconsistent: their forms entail the " ++
                 "form that is never true."
         statement := entailment sig commitments.forms .fls
         states :=
           "The commitments of the author are inconsistent." ++
           ((Validity.framesText commitments.frames).map (" " ++ ·)).getD ""
         proof :=
           liftedProof sig commitments.forms .fls
             (basisProof sig commitments.forms .fls .fls how) }]
    | _ => []
  let map := subject.reading.map
  let labelled (name says intro : String) (labels : List (String × Arg.Label))
      (function : Lean.Name) : Theorem :=
    { name, says
      statement := s!"{function} reading.map proved.verdicts = {flat (repr labels)}"
      states :=
        if labels.isEmpty then "The map has no step." else s!"{intro}: {Arg.labelText labels}." }
  clash ++
  [labelled "labels" "The label of each step under the attacks of the map."
     "Under the attacks of the map" (map.labels proved.verdicts) ``Arg.ArgMap.labels,
   labelled "labels_questions"
     ("The label of each step under the attacks of the map and the critical questions that " ++
      "the reader raises.")
     "With the critical questions that the reader raises"
     (map.labelsWithQuestions proved.verdicts) ``Arg.ArgMap.labelsWithQuestions] ++
  subject.profiles.map fun profile =>
    let found := State.findings subject.doc subject.asked profile subject.reading proved
    { name := s!"trace_{profile.name}"
      says := "The findings of the checks of the coherence of the text for the reader of " ++
              "the profile: the check, the severity and the place of each one."
      statement :=
        s!"{``State.findings} doc obligations {ident (profileName profile.name)} reading " ++
        s!"proved = {flat (repr found)}"
      states :=
        s!"For the profile {profile.name}, the checks of the coherence of the text have " ++
        (if found.isEmpty then "no finding."
         else s!"{counted found.length "finding"}: {byCheck (found.map (·.1))}.") }

/-- The theorems of a certificate, in the order of the file. -/
def theorems (subject : Subject) : List Theorem :=
  layerTheorems subject ++ styleTheorems subject ++ (stepTheorems subject).1 ++
  argumentTheorems subject

/-- The reasons why a step or an alternative of a step has no theorem. -/
def omitted (subject : Subject) : List String := (stepTheorems subject).2

/-- The last lines of a certificate file: for each theorem, the line that makes Lean print
the axioms of its proof. The server reads what Lean prints. -/
def axiomLines (subject : Subject) : List String :=
  (theorems subject).map fun item => s!"#print axioms {ident item.name}"

/-- The name of the namespace of a certificate file. -/
def space : String := "Certificate"

/-- The first lines of a certificate file. The file imports the library, and the tactic set
of the logic, which is no module of the executable. -/
def header : String :=
  "import Baroco\nimport Baroco.Logic.Tactic\n\n" ++
  "/-!\n# Certificate\n\n" ++
  "The executable `baroco` wrote this file for a version of a document and for the reading\n" ++
  "of one reader. Each literal is data of the workspace, and a `#guard` line ties it to its\n" ++
  "file. Each theorem states the result of one check, and the kernel of Lean evaluates the\n" ++
  "check. Do not change the file: write it again with `certify`.\n-/\n\n" ++
  "-- A literal of a long document is a deep term for the elaborator of Lean.\n" ++
  "set_option maxRecDepth 1000000\n\n" ++
  s!"namespace {space}\n"

/-- The text of the certificate file of a subject. -/
def file (subject : Subject) : String :=
  let first := layerTheorems subject ++ styleTheorems subject ++ (stepTheorems subject).1
  "\n".intercalate (header :: (literals subject).map (·.text)) ++ "\n" ++
  "\n".intercalate (guards subject) ++ "\n\n" ++
  "\n".intercalate (definitions ++ first.map (·.text) ++ [provedText subject] ++
    (argumentTheorems subject).map (·.text)) ++ "\n" ++
  "\n".intercalate (axiomLines subject) ++ s!"\n\nend {space}\n"

end Baroco.Cert
