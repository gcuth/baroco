import Baroco.Source.Runs
import Baroco.Source.Token
import Baroco.Source.Block

/-!
# The alignment of two versions

A paragraph id does not change between the versions of a document. When an
author revises a text, each block of the new text is one of three things:

* `unchanged`: a block of the old version with the same kind, text and
  markup. It keeps its id, also when it moves.
* `changed`: a block of the old version with another text. It keeps its id.
* `new`: it gets the next id that no version used.

A block of the old version with no partner in the new text is removed, and no
later version uses its id again.

A new block is a changed block of the old version when the two are alike:
they share half or more of their runs of two words, counted against the block
with more runs. A run is of the keys of the words with a letter or a digit,
so punctuation marks, capital letters and markup do not count. A block with
one word is compared by its words. A block with no word has no partner with
another text.

The alignment does not read the order of the blocks. First, each new block
takes the first free old block with the same text. Then each other new block,
in text order, takes the free old block that is most like it.
-/

namespace Baroco.Source

/-- What a block of text of a new version is to the version before it. -/
inductive Change where
  /-- A block of the earlier version, with the same kind, text and markup. -/
  | unchanged
  /-- A block of the earlier version, with another text. -/
  | changed
  /-- No block of the earlier version. -/
  | new
  deriving DecidableEq, Repr

/-- The name of a change on the wire and in a text. -/
def Change.name : Change → String
  | .unchanged => "unchanged"
  | .changed => "changed"
  | .new => "new"

/-- The result of an alignment. -/
structure Alignment where
  /-- The blocks of the new version. Each block of text has its id. -/
  parts : List Part
  /-- The id of each block of text of the new version, in text order, and what the block is
  to the earlier version. -/
  changes : List (ParaId × Change)
  /-- The ids of the blocks of the earlier version that the new version does not have, in
  the order of the earlier version. -/
  removed : List ParaId
  /-- The highest paragraph id that the new version, or a version before it, uses. -/
  lastId : ParaId

/-- The words of a block that the alignment compares. -/
private structure Profile where
  /-- The number of words with a letter or a digit. -/
  count : Nat
  /-- The distinct keys of these words, sorted. -/
  words : List String
  /-- The distinct runs of two of these keys, sorted. -/
  pairs : List String

/-- The profile of a block. -/
private def Profile.of (block : Block) : Profile :=
  let keys := (block.words.filter Word.isLexical).map (·.key)
  { count := keys.length, words := distinctSorted keys, pairs := distinctSorted (grams 2 keys) }

/-- How much two blocks are alike: the number of runs that both have, and the number of
runs of the block with more runs. Two blocks with two words or more are compared by their
runs of two words. If one of them has one word, they are compared by their words. A block
with no word shares nothing. -/
private def likeness (first second : Profile) : Nat × Nat :=
  if first.count == 0 || second.count == 0 then (0, 1)
  else
    let (runs, others) :=
      if min first.count second.count ≥ 2 then (first.pairs, second.pairs)
      else (first.words, second.words)
    (shared (runs.length + others.length) runs others, max runs.length others.length)

/-- Are two blocks alike: do they share half or more of the runs of the block with more
runs? -/
private def isAlike (likeness : Nat × Nat) : Bool :=
  0 < likeness.1 && 2 * likeness.1 ≥ likeness.2

/-- Is the first likeness higher than the second, as a fraction? -/
private def isHigher (first second : Nat × Nat) : Bool := first.1 * second.2 > second.1 * first.2

/-- Is the new block `fresh` the old block `old` with no change: do they have one kind, one
text and the same markup? -/
private def isSame (old fresh : Block) : Bool :=
  old.kind == fresh.kind && old.text == fresh.text && old.marks == fresh.marks

/-- Give each new block the first free old block with the same text. The result is the new
blocks, each with the id of its partner if it has one, and the old blocks that are free. -/
private def takeSame (free : List Block) : List Block → List (Block × Option ParaId) × List Block
  | [] => ([], free)
  | fresh :: rest =>
    match free.find? (isSame · fresh) with
    | some old =>
      let (done, left) := takeSame (free.filter (·.id != old.id)) rest
      ((fresh, some old.id) :: done, left)
    | none =>
      let (done, left) := takeSame free rest
      ((fresh, none) :: done, left)

/-- The free old block that is most like a new block, if one is alike. Of two blocks that
are equally alike, the first is the result. -/
private def mostAlike (fresh : Profile) (free : List (Block × Profile)) : Option Block :=
  let best := free.foldl (init := (none : Option (Block × (Nat × Nat)))) fun best (old, profile) =>
    let found := likeness fresh profile
    if !isAlike found then best
    else match best with
      | some (_, score) => if isHigher found score then some (old, found) else best
      | none => some (old, found)
  best.map (·.1)

/--
Give an id to each new block that has none. `free` holds the old blocks that
are free, and `last` is the last id that is in use.

A new block that is like a free old block takes its id: the block is changed.
Each other block gets the id after the last id: the block is new. The result
also has the old blocks that stay free and the last id.
-/
private def takeAlike (free : List (Block × Profile)) (last : Nat) :
    List (Block × Option ParaId) → List (Block × ParaId × Change) × List Block × Nat
  | [] => ([], free.map (·.1), last)
  | (fresh, some id) :: rest =>
    let (done, left, final) := takeAlike free last rest
    ((fresh, id, .unchanged) :: done, left, final)
  | (fresh, none) :: rest =>
    match mostAlike (Profile.of fresh) free with
    | some old =>
      let (done, left, final) := takeAlike (free.filter (·.1.id != old.id)) last rest
      ((fresh, old.id, .changed) :: done, left, final)
    | none =>
      let (done, left, final) := takeAlike free (last + 1) rest
      ((fresh, ⟨last + 1⟩, .new) :: done, left, final)

/-- The blocks with the ids `ids` for the blocks of text, in order. -/
private def withIds : List ParaId → List Part → List Part
  | id :: ids, .text block :: rest => .text { block with id } :: withIds ids rest
  | ids, .other block :: rest => .other block :: withIds ids rest
  | _, rest => rest

/-- The alignment of the blocks `parts` of a new text with the blocks of text `old` of the
version before it. `last` is the highest paragraph id that the old version, or a version
before it, uses. The ids of the blocks of `parts` are not read. -/
def align (old : List Block) (last : ParaId) (parts : List Part) : Alignment :=
  let (same, free) := takeSame old (textBlocks parts)
  let profiles := free.map fun block => (block, Profile.of block)
  let (done, left, final) := takeAlike profiles last.number same
  let changes := done.map fun (_, id, change) => (id, change)
  { parts := withIds (changes.map (·.1)) parts
    changes
    removed := left.map (·.id)
    lastId := ⟨final⟩ }

end Baroco.Source
