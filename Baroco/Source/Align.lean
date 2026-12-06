import Baroco.Source.Runs
import Baroco.Source.Token
import Baroco.Source.Block

/-!
# Version alignment

Paragraph ids stay fixed across the versions of a document. When an author
revises a text, every block of the new text is one of three things:

* `unchanged`: an old block with the same kind, text and markup. It keeps its
  id, even if it moves.
* `changed`: an old block with a different text. It keeps its id.
* `new`: it gets the next id that no version has used.

An old block with no partner in the new text is removed, and no later version
reuses its id.

A new block counts as a changed old block when the two are alike: they share
at least half of their two-word runs, counted against the block with more
runs. Runs are built from the keys of the words that contain a letter or a
digit, so punctuation, capital letters and markup do not count. If either block
has only one word, the two are compared by their words. A block with no words
never pairs with a block of different text.

The alignment ignores the order of the blocks. First, every new block takes
the first free old block with the same kind, text and markup. Then every
remaining new block, in text order, takes the free old block most like it.
-/

namespace Baroco.Source

/-- How a text block of a new version relates to the version before it. -/
inductive Change where
  /-- A block of the earlier version with the same kind, text and markup. -/
  | unchanged
  /-- A block of the earlier version with a different text. -/
  | changed
  /-- Matches no block of the earlier version. -/
  | new
  deriving DecidableEq, Repr

/-- Name of a change, on the wire and in text output. -/
def Change.name : Change → String
  | .unchanged => "unchanged"
  | .changed => "changed"
  | .new => "new"

/-- The result of an alignment. -/
structure Alignment where
  /-- The blocks of the new version, every text block with its assigned id. -/
  parts : List Part
  /-- The id of every text block of the new version, in text order, with how the block
  relates to the earlier version. -/
  changes : List (ParaId × Change)
  /-- Ids of the blocks of the earlier version that the new version drops, in their earlier
  order. -/
  removed : List ParaId
  /-- The highest paragraph id used by the new version or any version before it. -/
  lastId : ParaId

/-- The words of a block that the alignment compares. -/
private structure Profile where
  /-- Number of words that contain a letter or a digit. -/
  count : Nat
  /-- The distinct keys of these words, sorted. -/
  words : List String
  /-- The distinct two-word runs of these keys, sorted. -/
  pairs : List String

/-- The profile of a block. -/
private def Profile.of (block : Block) : Profile :=
  let keys := (block.words.filter Word.isLexical).map (·.key)
  { count := keys.length, words := distinctSorted keys, pairs := distinctSorted (grams 2 keys) }

/-- How alike two blocks are, as the number of runs they share and the number of runs in the
block with more runs. Two blocks with at least two words each are compared by their two-word
runs; if either has only one word, they are compared by their words. A block with no words
shares nothing. -/
private def likeness (first second : Profile) : Nat × Nat :=
  if first.count == 0 || second.count == 0 then (0, 1)
  else
    let (runs, others) :=
      if min first.count second.count ≥ 2 then (first.pairs, second.pairs)
      else (first.words, second.words)
    (shared (runs.length + others.length) runs others, max runs.length others.length)

/-- Whether two blocks are alike, that is, share at least one run and at least half the runs
of the block with more runs. -/
private def isAlike (likeness : Nat × Nat) : Bool :=
  0 < likeness.1 && 2 * likeness.1 ≥ likeness.2

/-- Whether the first likeness is higher than the second, compared as fractions. -/
private def isHigher (first second : Nat × Nat) : Bool := first.1 * second.2 > second.1 * first.2

/-- Whether the new block `fresh` is the old block `old` unchanged: same kind, text and
markup. -/
private def isSame (old fresh : Block) : Bool :=
  old.kind == fresh.kind && old.text == fresh.text && old.marks == fresh.marks

/-- Pairs every new block with the first free old block that is the same. Returns the new
blocks, each with its partner's id if it has one, and the old blocks that are still free. -/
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

/-- The free old block most like a new block, if any is alike. Between two equally alike
blocks, the first one wins. -/
private def mostAlike (fresh : Profile) (free : List (Block × Profile)) : Option Block :=
  let best := free.foldl (init := (none : Option (Block × (Nat × Nat)))) fun best (old, profile) =>
    let found := likeness fresh profile
    if !isAlike found then best
    else match best with
      | some (_, score) => if isHigher found score then some (old, found) else best
      | none => some (old, found)
  best.map (·.1)

/--
Assigns an id to every new block that lacks one. `free` holds the free old
blocks, and `last` is the last id in use.

A block that already has an id is unchanged. A new block that is like a free
old block takes that block's id and is changed. Every other block gets
the next id after the last one and is new. The result also holds the old
blocks that stay free and the final last id.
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

/-- Gives the text blocks the ids `ids`, in order, and leaves the other blocks as they are. -/
private def withIds : List ParaId → List Part → List Part
  | id :: ids, .text block :: rest => .text { block with id } :: withIds ids rest
  | ids, .other block :: rest => .other block :: withIds ids rest
  | _, rest => rest

/-- Aligns the blocks `parts` of a new text with the text blocks `old` of the version before
it. `last` is the highest paragraph id used by the old version or any version before it.
The ids already on `parts` are ignored. -/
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
