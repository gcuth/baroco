import Baroco.Read.Reader

/-!
# Tests for `Baroco.Read.Reader`
-/

namespace BarocoTest.Read.Reader

open Baroco.Read

/-! ## The closed lists of a reader record -/

-- The roles and the kinds of independence of the specification, section 9.1.
#guard Role.all.map (·.name) = ["syntax", "blind", "author", "formaliser", "parser", "human"]
#guard Role.all.all fun role => Role.parse role.name == some role
#guard Role.parse "reader" = none
#guard Independence.all.map (·.name) = ["fresh", "shared", "tool"]
#guard Independence.all.all fun item => Independence.parse item.name == some item
#guard Independence.parse "independent" = none

-- What a reader was shown. A blind packet holds the text, the words and the syntax rows. It
-- never holds the intent sheet, another reading, a finding, an earlier version or a file.
#guard Seen.all.map (·.name) =
  ["text", "words", "syntax", "intent", "readings", "findings", "versions", "files"]
#guard Seen.all.all fun item => Seen.parse item.name == some item
#guard (Seen.all.filter (·.inPacket)).map (·.name) = ["text", "words", "syntax"]

/-! ## The record -/

/-- A blind reader. -/
def blind : Reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text, .words] }

-- A reader with the independence `fresh` saw only what a packet holds: such a record keeps its
-- promise. A reader of another kind can have seen more.
#guard blind.keepsFresh
#guard !{ blind with saw := [.text, .intent] }.keepsFresh
#guard { blind with independence := .shared, saw := [.text, .intent, .findings] }.keepsFresh
#guard { blind with saw := [] }.keepsFresh

end BarocoTest.Read.Reader
