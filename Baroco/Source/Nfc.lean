import Baroco.Source.Bytes
import Baroco.Source.NfcData

/-!
# The quick check for Unicode NFC

The server does not change a character of a source. A source that is not in
Unicode Normalization Form C can hold one word in two forms: the letter `é`
is one character, or it is `e` and a combining accent. The two forms are not
equal, so a word of such a text does not match its entry in the lexicon. The
server reports a source that is not in NFC.

The library has no table for the normalization itself. It runs the quick
check of Unicode Standard Annex #15, which reads two properties of each
character: the canonical combining class, and the value of `NFC_Quick_Check`.
The check has three results. "Yes" and "no" are certain. "Maybe" is the
result for a text with a character that can combine with the character
before it: only the normalization itself decides such a text.
-/

namespace Baroco.Source

/-- The result of the quick check of a text for NFC. -/
inductive NfcResult where
  /-- The text is in NFC. -/
  | yes
  /-- The text is not in NFC. The character `char` at the byte `offset` is the first that
  shows it: a text in NFC does not have it, or does not have it at this place. -/
  | no (offset : Nat) (char : Char)
  /-- The text is possibly not in NFC. The character `char` at the byte `offset` is the
  first that can combine with the character before it. -/
  | maybe (offset : Nat) (char : Char)
  deriving DecidableEq, Repr

/-- The value of the code point `code` in a table of ranges with values, or 0 for a code
point in no range. The ranges are in order. -/
private def valueIn : List (Nat × Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (first, last, value) :: rest, code =>
    if code < first then 0 else if code ≤ last then value else valueIn rest code

/-- Is the code point `code` in a table of ranges? The ranges are in order. -/
private def isIn : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | (first, last) :: rest, code => first ≤ code && (code ≤ last || isIn rest code)

/-- The canonical combining class of a character. -/
def combiningClass (c : Char) : Nat := valueIn NfcData.combiningClasses c.toNat

/--
The quick check of some characters. `offset` is the byte offset of the first
of them, `last` is the canonical combining class of the character before
them, and `maybe` is the first character before them that can combine with
the character before it.

A character before the first code point of the tables has no fault and the
class 0, so the check reads no table for it.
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

/-- The quick check of a text for NFC, as Unicode Standard Annex #15 gives it. A character
with a combining class that is smaller than the class before it is not in canonical order,
so the text is not in NFC. -/
def nfcCheck (text : List Char) : NfcResult := checkFrom 0 0 none text

end Baroco.Source
