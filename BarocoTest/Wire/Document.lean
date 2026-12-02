import Baroco.Wire.Document

/-!
# Tests for `Baroco.Wire.Document`
-/

namespace BarocoTest.Wire.Document

open Lean (Json)
open Baroco
open Baroco.Source
open Baroco.Wire

deriving instance DecidableEq for Except

/-- A document of three paragraphs. -/
def document : Document :=
  let source := "One.\n\nTwo.\n\nThree.".toList
  { source, parts := layout source, lastId := ⟨3⟩ }

/-- The ids of the paragraphs that the JSON list `list` names, or the code and the message of
its rejection. -/
def named (list : String) : Except (String × String) (List String) :=
  let decoded : Decoded (List Block) :=
    Cursor.paragraphs { path := "paras", value := (Json.parse list).toOption.getD .null } document
  (decoded.map fun blocks => blocks.map (·.id.toString)).mapError fun rejection =>
    (rejection.code, rejection.message)

-- The paragraphs are in the order of the request.
#guard named "[\"p03\", \"p01\"]" = .ok ["p03", "p01"]
#guard named "[\"p02\"]" = .ok ["p02"]

#guard named "[]" = .error ("bad-request", "The field \"paras\" must name one paragraph at least.")
#guard named "[\"p01\", \"p02\", \"p01\"]" =
  .error ("bad-request", "The field \"paras[2]\" repeats the paragraph \"p01\".")
#guard named "[\"1\"]" =
  .error ("bad-request", "The field \"paras[0]\" must be a paragraph id such as \"p01\".")
#guard named "\"p01\"" = .error ("bad-request", "The field \"paras\" must be a list.")
-- A paragraph that the document does not have is not a fault of the form.
#guard named "[\"p01\", \"p09\"]" =
  .error ("unknown-paragraph", "There is no paragraph \"p09\". The paragraphs are: p01, p02, p03.")

/-- The id of the paragraph that the JSON value `value` names, or the code and the message of
its rejection. -/
def one (value : String) : Except (String × String) String :=
  let decoded : Decoded Block :=
    Cursor.paragraph { path := "para", value := (Json.parse value).toOption.getD .null } document
  (decoded.map fun block => block.id.toString).mapError fun rejection =>
    (rejection.code, rejection.message)

#guard one "\"p02\"" = .ok "p02"
#guard one "\"2\"" =
  .error ("bad-request", "The field \"para\" must be a paragraph id such as \"p01\".")
#guard one "\"p09\"" =
  .error ("unknown-paragraph", "There is no paragraph \"p09\". The paragraphs are: p01, p02, p03.")

end BarocoTest.Wire.Document
