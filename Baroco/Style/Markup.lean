import Baroco.Style.Rule

/-!
# Markdown structure rules

Some rules read the markup of a block instead of its words: the block kind and its inline
spans. Their hits still point at words.
-/

namespace Baroco.Style

open Baroco.Source

/-- Offset of the first byte of a text that is neither whitespace nor inside one of the
`skipped` ranges. `offset` is the offset at which the text starts. -/
private def firstByte (skipped : List (Nat × Nat)) (offset : Nat) : List Char → Option Nat
  | [] => none
  | c :: rest =>
    if isSpace c || skipped.any (fun (start, stop) => start ≤ offset && offset < stop) then
      firstByte skipped (offset + c.utf8Size) rest
    else some offset

/-- The emphasis or strong-emphasis mark that opens a block: one that starts at the first
byte of the block's content, after any block marker. -/
def openingEmphasis (block : Block) : Option Mark :=
  let markers := (block.marks.filter (·.kind == .marker)).map fun mark => (mark.start, mark.stop)
  (firstByte markers 0 block.text).bind fun first =>
    block.marks.find? fun mark =>
      mark.start == first && (mark.kind == .emph || mark.kind == .strong)

/--
Hits for blocks that start with emphasis. Given the block kind and whether the mark is
strong emphasis (`true`) or plain emphasis (`false`), `reason` returns the reason for the
hit, or `none` if such a block is not a hit.

The hit spans the words inside the mark; a mark with no words yields no hit.
-/
def emphasisAtStart (reason : TextKind → Bool → Option String) (doc : Doc) : List Hit :=
  doc.paras.filterMap fun para => do
    let mark ← openingEmphasis para.block
    let why ← reason para.block.kind (mark.kind == .strong)
    let inside := para.words.filter fun word => mark.start ≤ word.start && word.stop ≤ mark.stop
    let first ← inside.head?
    let last ← inside.getLast?
    pure { para := para.block.id, span := ⟨first.index, last.index + 1⟩, why }

/-- One hit for every heading with at least one word. The hit spans the words of the heading,
and its reason is the heading level. -/
def headings (doc : Doc) : List Hit :=
  doc.paras.filterMap fun para =>
    match para.block.kind with
    | .heading level =>
      if para.words.isEmpty then none
      else some { para := para.block.id, span := ⟨0, para.words.length⟩, why := s!"level {level}" }
    | _ => none

end Baroco.Style
