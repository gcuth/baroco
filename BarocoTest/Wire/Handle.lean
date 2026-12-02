import Baroco.Wire.Handle

/-!
# Tests for `Baroco.Wire.Handle`
-/

namespace BarocoTest.Wire.Handle

open Baroco.Wire

/-- A SHA-256 that starts with `3f9a`. -/
def sha : String := "3f9a" ++ String.ofList (List.replicate 60 '0')

/-! ## Document ids: a name from the title and the start of the SHA-256 of the source -/

#guard docId (some "Essay") sha = "essay-3f9a"
#guard docId (some "On the First Cause, Part 2") sha = "on-the-first-cause-part-2-3f9a"
-- Characters outside the ASCII letters and digits become one hyphen.
#guard docId (some "  Über   Kausalität!  ") sha = "ber-kausalit-t-3f9a"
#guard docId (some "a/b\\c..d") sha = "a-b-c-d-3f9a"
-- No title, or a title with no letter and no digit, gives the name `doc`.
#guard docId none sha = "doc-3f9a"
#guard docId (some "") sha = "doc-3f9a"
#guard docId (some "?!") sha = "doc-3f9a"
-- A long title is cut to 40 characters, and the cut leaves no hyphen at the end.
#guard docId (some (String.ofList (List.replicate 60 'x'))) sha =
  String.ofList (List.replicate 40 'x') ++ "-3f9a"
#guard docId (some (String.ofList (List.replicate 39 'x') ++ " y")) sha =
  String.ofList (List.replicate 39 'x') ++ "-3f9a"

/-! ## Handles: a document id and a version -/

#guard ({ doc := "essay-3f9a", version := 1 } : Handle).toString = "essay-3f9a@v001"
#guard ({ doc := "essay-3f9a", version := 42 } : Handle).toString = "essay-3f9a@v042"
#guard ({ doc := "essay-3f9a", version := 1000 } : Handle).toString = "essay-3f9a@v1000"

#guard Handle.parse "essay-3f9a@v001" = some { doc := "essay-3f9a", version := 1 }
#guard Handle.parse "doc-00ff@v120" = some { doc := "doc-00ff", version := 120 }
#guard Handle.parse "a-b-c-1234@v1000" = some { doc := "a-b-c-1234", version := 1000 }
-- A handle has a document id, `@v` and a version of three digits or more that is not zero.
#guard ["essay-3f9a", "essay-3f9a@", "essay-3f9a@v1", "essay-3f9a@v000", "essay-3f9a@v0001",
        "essay-3f9a@001", "@v001", "Essay-3f9a@v001", "essay 3f9a@v001", "essay-3f9a@v001x",
        "essay-3f9@v001", "../x-3f9a@v001", "essay--3f9a@v001", "-3f9a@v001", ""].all
  (Handle.parse · |>.isNone)
-- The text of a handle that `parse` reads is the handle again.
#guard ["essay-3f9a@v001", "doc-00ff@v120", "a-b-c-1234@v1000"].all fun text =>
  (Handle.parse text).map (·.toString) = some text

end BarocoTest.Wire.Handle
