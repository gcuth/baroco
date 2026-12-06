import Baroco.Source.Bytes
import Baroco.Source.NfcData

/-!
# NFC quick check

The server never changes a character of a source. A source that is not in
Unicode Normalization Form C can spell one word in two ways: `é` can be one
character, or `e` followed by a combining accent. The two spellings are not
equal, so a word in such a text can fail to match its lexicon entry. The server
reports every source that is not in NFC.

The library has no tables for normalization itself. Instead it runs the quick
check of Unicode Standard Annex #15, which reads two properties of each
character: its canonical combining class and its `NFC_Quick_Check` value. The
check has three outcomes. "Yes" and "no" are certain. "Maybe" means the text
contains a character that can combine with the one before it, and only full
normalization can decide such a text.
-/

namespace Baroco.Source

/-- Outcome of the NFC quick check on a text. -/
inductive NfcResult where
  /-- The text is in NFC. -/
  | yes
  /-- The text is not in NFC. `char`, at byte `offset`, is the first character that proves
  it: it never occurs in NFC text, or not in this position. -/
  | no (offset : Nat) (char : Char)
  /-- The text may not be in NFC. `char`, at byte `offset`, is the first character that can
  combine with the one before it. -/
  | maybe (offset : Nat) (char : Char)
  deriving DecidableEq, Repr

/-- Looks up a code point in a sorted table of ranges with values, and returns 0 when no
range contains it. -/
private def valueIn : List (Nat × Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (first, last, value) :: rest, code =>
    if code < first then 0 else if code ≤ last then value else valueIn rest code

/-- Whether a sorted table of ranges contains the code point. -/
private def isIn : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (first, last) :: rest, code => first ≤ code && (code ≤ last || isIn rest code)

/-- The canonical combining class of a character. -/
def combiningClass (c : Char) : Nat := valueIn NfcData.combiningClasses c.toNat

/--
Runs the quick check over the remaining characters. `offset` is the byte
offset of the first of them, `last` is the canonical combining class of the
character just before them, and `maybe` holds the first earlier character, if
any, that can combine with its predecessor.

A character below the first code point in the tables is always allowed and has
class 0, so the check skips the table lookups for it.
-/
private def checkFrom (offset last : Nat) (maybe : Option (Nat × Char)) : List Char → NfcResult
  | [] =>
    match maybe with
    | some (place, char) => .maybe place char
    | none => .yes
  | c :: rest =>
    if c.toNat < NfcData.firstCodePoint then checkFrom (offset + c.utf8Size) 0 maybe rest
    else
      let cls := combiningClass c
      if (cls != 0 && cls < last) || isIn NfcData.never c.toNat then .no offset c
      else
        let found := if isIn NfcData.maybe c.toNat then some (offset, c) else none
        checkFrom (offset + c.utf8Size) cls (maybe <|> found) rest

/-- Runs the NFC quick check of Unicode Standard Annex #15 on a text. A character whose
nonzero combining class is smaller than the class of the character before it is out of
canonical order, so the text is not in NFC. -/
def nfcCheck (text : List Char) : NfcResult := checkFrom 0 0 none text

end Baroco.Source
