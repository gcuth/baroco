import Baroco.Style.Rule

/-!
# Rules about the Markdown structure

Some rules read the markup of a block and not its words: the kind of the
block and its inline spans. The hit of such a rule still points at words.
-/

namespace Baroco.Style

open Baroco.Source

/-- The offset of the first byte of a text that is not whitespace and not in one of the
stretches `skipped`. `offset` is the offset of the first byte of `text`. -/
private def firstByte (skipped : List (Nat × Nat)) (offset : Nat) : List Char → Option Nat
  | [] => none
  | c :: rest =>
    if isSpace c || skipped.any (fun (start, stop) => start ≤ offset && offset < stop) then
      firstByte skipped (offset + c.utf8Size) rest
    else some offset

/-- The mark of emphasis or of strong emphasis at the start of a block: the mark starts at
the first byte of the content of the block, after the marker of the block. -/
def openingEmphasis (block : Block) : Option Mark :=
  let markers := (block.marks.filter (·.kind == .marker)).map fun mark => (mark.start, mark.stop)
  (firstByte markers 0 block.text).bind fun first =>
    block.marks.find? fun mark =>
      mark.start == first && (mark.kind == .emph || mark.kind == .strong)

/--
The hits of the blocks that start with emphasis. `reason` gives the reason for
a hit in a block of a kind, for emphasis (`false`) or strong emphasis
(`true`), or no reason when such a block is no hit.

The hit is the words of the mark. A mark with no word gives no hit.
-/
def emphasisAtStart (reason : TextKind → Bool → Option String) (doc : Doc) : List Hit :=
  doc.paras.filterMap fun para => do
    let mark ← openingEmphasis para.block
    let why ← reason para.block.kind (mark.kind == .strong)
    let inside := para.words.filter fun word => mark.start ≤ word.start && word.stop ≤ mark.stop
    let first ← inside.head?
    let last ← inside.getLast?
    pure { para := para.block.id, span := ⟨first.index, last.index + 1⟩, why }

end Baroco.Style
