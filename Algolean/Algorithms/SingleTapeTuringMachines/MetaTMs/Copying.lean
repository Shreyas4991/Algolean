/-
Copyright (c) 2026 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas
-/

module

public import Algolean.Models.SingleTapeTM.Composition.Pairing
public import Algolean.Algorithms.SingleTapeTuringMachines.MetaTMs.Scanning
public import Algolean.Models.SingleTapeTM.Composition.Branch
public import Algolean.Models.SingleTapeTM.Composition.Functions
public import Algolean.Models.SingleTapeTM.Tape

/-!
# Duplicating a Boolean word on one tape

The Turing machine program `duplicate` replaces an input word with a Boolean encoding of two copies.
For an input of length `n`, the output contains `n` true bits, a false delimiter, the original word,
and a second copy of that word. For example, `[true, false]` becomes `[true, true, false, true,
false, true, false]`. The head finishes on the first output cell, which is `n + 1` cells to the left
of its original coordinate.

The machine builds the output by repeatedly copying one source bit into a separate region to the
right and extending a unary length header to the left. During this loop, blanks separate the header,
the source word, and the copied prefix. A source bit is temporarily erased so the machine can find
and restore its position after returning from the copy region. After copying all bits, the machine
shifts the copy left to close the gap, replaces the blank between the header and source with a false
delimiter, and returns to the beginning of the header.

The tape views below describe these intermediate layouts for the correctness proofs. Their list
arguments are specification data; the running program finds its way by testing the current tape
cell. Duplication preserves the control state and uses exactly `4 * n ^ 2 + 11 * n + 5` head moves.
Previously recorded tape allocation remains part of the final space count.
-/

@[expose] public section

namespace Algolean.Algorithms.SingleTapeTuringMachines.Copying

open Cslib Cslib.Turing TMQuery
open scoped TMQuery TMQuery.Spec Std.WP

set_option experimental.vcgen true

section Generic

variable {Symbol : Type}

/--
`stackAppend bits tail` is a pure Lean function that puts the occupied cells for `bits` before the
existing stack `tail`. It preserves all cells of `tail`, including any internal blanks that separate
the regions used during copying.
-/
abbrev stackAppend : List Symbol → StackTape Symbol → StackTape Symbol := StackTape.prepend

theorem stackAppend_append (first second : List Symbol) (tail : StackTape Symbol) :
    stackAppend (first ++ second) tail = stackAppend first (stackAppend second tail) :=
  StackTape.prepend_append first second tail

theorem stackAppend_nil (bits : List Symbol) :
    stackAppend bits StackTape.nil = StackTape.mapSome bits :=
  StackTape.prepend_nil bits

/--
`segment left bits tail` is a pure Lean function that describes a tape whose head starts on the
first cell of `bits`. The stack `left` lies to the head's left, and a blank separates `bits` from
the region `tail` to its right. If `bits` is empty, the head is on that separating blank.
-/
abbrev segment (left : StackTape Symbol) (bits : List Symbol) (tail : StackTape Symbol) :
    BiTape Symbol := BiTape.segment left bits tail

theorem segment_moveRight (left : StackTape Symbol) (bit : Symbol) (bits : List Symbol)
    (tail : StackTape Symbol) :
    (segment left (bit :: bits) tail).moveRight =
      segment (StackTape.cons (some bit) left) bits tail :=
  BiTape.segment_moveRight left bit bits tail

theorem segment_moveLeft (left : StackTape Symbol) (bit : Symbol) (bits : List Symbol)
    (tail : StackTape Symbol) :
    (segment (StackTape.cons (some bit) left) bits tail).moveLeft =
      segment left (bit :: bits) tail :=
  BiTape.segment_moveLeft left bit bits tail

theorem segment_write (left : StackTape Symbol) (old bit : Symbol) (bits : List Symbol)
    (tail : StackTape Symbol) :
    (segment left (old :: bits) tail).write (some bit) = segment left (bit :: bits) tail :=
  BiTape.segment_write left old bit bits tail

theorem segment_moveLeft_gap (left : StackTape Symbol) (bits : List Symbol)
    (tail : StackTape Symbol) :
    (segment (StackTape.cons none left) bits tail).moveLeft =
      segment left [] (stackAppend bits (StackTape.cons none tail)) :=
  BiTape.segment_moveLeft_gap left bits tail

theorem segment_moveRight_gap (left : StackTape Symbol) (bits : List Symbol)
    (tail : StackTape Symbol) :
    (segment left [] (stackAppend bits (StackTape.cons none tail))).moveRight =
      segment (StackTape.cons none left) bits tail :=
  BiTape.segment_moveRight_gap left bits tail

@[simp] theorem segment_moveRight_word (left : StackTape Symbol) (bits : List Symbol) :
    (segment left [] (StackTape.mapSome bits)).moveRight =
      segment (StackTape.cons none left) bits StackTape.nil := by
  cases bits <;> simp [segment, BiTape.segment, BiTape.moveRight]

theorem segment_erase_advance (left : StackTape Symbol) (bit : Symbol) (bits : List Symbol)
    (tail : StackTape Symbol) :
    ((segment left (bit :: bits) tail).write none).moveRight =
      segment (StackTape.cons none left) bits tail :=
  BiTape.segment_erase_advance left bit bits tail

@[simp] theorem segment_write_gap (left : StackTape Symbol) (bit : Symbol) (bits : List Symbol)
    (tail : StackTape Symbol) :
    (segment left [] (stackAppend bits (StackTape.cons none tail))).write (some bit) =
      segment left (bit :: bits) tail := rfl

@[simp] theorem segment_write_end (left : StackTape Symbol) (bit : Symbol) :
    (segment left [] StackTape.nil).write (some bit) = segment left [bit] StackTape.nil := rfl

@[simp] theorem segment_write_word (left : StackTape Symbol) (bit : Symbol) (bits : List Symbol) :
    (segment left [] (StackTape.mapSome bits)).write (some bit) =
      segment left (bit :: bits) StackTape.nil := by
  simp [segment, BiTape.segment, BiTape.write]

theorem segment_start (bits : List Symbol) :
    segment StackTape.nil bits StackTape.nil = BiTape.mk₁ bits :=
  BiTape.segment_start bits

variable [Inhabited Symbol] [Fintype Symbol] [DecidableEq Symbol]
variable {tm : SingleTapeTM Symbol} [DecidableEq tm.State]

/--
`writeAdvance tm symbol` is a Turing machine program that writes `symbol` into the current cell and
moves the head one cell to the right. Passing `none` erases the current cell before moving; passing
`some symbol` writes that symbol.

This is a machine template. The containing Turing machine fixes its parameters once when
including it. The same finite program runs on every input length.
-/
def writeAdvance (tm : SingleTapeTM Symbol) (symbol : Option Symbol) : Prog (TMQuery tm) Unit :=
    do [TMQuery tm]
  tape ←ₜ symbol
  moveₜ .Right

/-- Writing and advancing changes the current cell and makes one move to the right. -/
@[spec] theorem writeAdvance_spec (symbol : Option Symbol)
    (post : Unit → TMCost → TMState tm → Prop) :
    ⦃ fun cost current =>
        post () (cost + current.moveCost .Right) ((current.write symbol).move .Right) ⦄
      writeAdvance tm symbol ⦃ post ⦄ := by
  vcgen [writeAdvance]
  rename_i initial current h
  have hcost : (current.write symbol).moveCost .Right = current.moveCost .Right := rfl
  rw [hcost]
  exact h

/--
Writing and advancing changes only the original head cell and finishes one coordinate to its right.
It preserves the control state and uses exactly one head move.
-/
theorem writeAdvance_correct (s : TMState tm) (symbol : Option Symbol) :
    Runs (writeAdvance tm symbol) s ((s.config.BiTape.write symbol).moveRight)
      (s.headPos + 1) 1 := by
  apply Spec.runs
  vcgen [writeAdvance_spec]
  all_goals simp_all [TMState.write, TMState.move, TMState.moveCost]

/--
The rightward scan crosses the displayed `bits` and stops on the blank separating them from `tail`.
It preserves the contents of both neighboring regions and uses exactly `bits.length` head moves.
-/
theorem seekRightBlank_segment (left : StackTape Symbol) (bits : List Symbol)
    (tail : StackTape Symbol)
    (s : TMState tm) (hs : s.config.BiTape = segment left bits tail) :
    Runs (seekRightBlank tm) s (segment (stackAppend bits.reverse left) [] tail)
      (s.headPos + bits.length) bits.length := by
  apply Spec.runs
  vcgen [seekRightBlank_segment_spec left tail bits s.config.state s.headPos 0]
  all_goals
    cases hcfg : s.config
    simp_all

/--
`seekLeftGap tm` is a Turing machine program that moves left at least once and then continues left
until it reaches a blank. The initial move lets it leave the current boundary even when it starts on
a blank. It never changes tape contents.

This is a machine template. The containing Turing machine fixes its parameters once when
including it. The same finite program runs on every input length.
-/
def seekLeftGap (tm : SingleTapeTM Symbol) : Prog (TMQuery tm) Unit := do [TMQuery tm]
  moveₜ .Left
  seekLeftBlank tm

/-- The scan stops on the blank before the preceding word and preserves the tape. -/
@[spec] theorem seekLeftGap_segment_spec (base : StackTape Symbol) (left bits : List Symbol)
    (tail : StackTape Symbol) (label : Option tm.State) (origin : ℤ) (elapsed : Nat) :
    ⦃ fun cost current => current.config =
        ⟨label, segment (stackAppend left (StackTape.cons none base)) bits tail⟩ ∧
        current.headPos = origin ∧ cost.steps = elapsed ⦄
      seekLeftGap tm
    ⦃ fun _ cost final => final.config =
        ⟨label, segment base [] (stackAppend (left.reverse ++ bits) (StackTape.cons none tail))⟩ ∧
        final.headPos = origin - (left.length + 1 : Nat) ∧
        cost.steps = elapsed + left.length + 1 ⦄ := by
  cases left with
  | nil =>
    vcgen [seekLeftGap, seekLeftBlank, Spec.while_false_spec]
    all_goals simp_all [TMState.move, TMState.moveCost, sub_eq_add_neg]
  | cons bit left =>
    vcgen [seekLeftGap, seekLeftBlank_segment_spec base tail left bit bits
      label (origin - 1) (elapsed + 1)]
    all_goals simp_all [TMState.move, TMState.moveCost, List.reverse_cons,
      List.append_assoc, sub_eq_add_neg, add_assoc]
    all_goals lia

/--
This leftward scan crosses the displayed left prefix and stops on its preceding blank. It preserves
the regions on both sides of that blank and uses exactly `left.length + 1` head moves, including its
required initial move.
-/
theorem seekLeftGap_segment (base : StackTape Symbol) (left bits : List Symbol)
    (tail : StackTape Symbol) (s : TMState tm)
    (hs : s.config.BiTape = segment (stackAppend left (StackTape.cons none base)) bits tail) :
    Runs (seekLeftGap tm) s
      (segment base [] (stackAppend (left.reverse ++ bits) (StackTape.cons none tail)))
      (s.headPos - (left.length + 1 : ℕ)) (left.length + 1) := by
  apply Spec.runs
  vcgen [seekLeftGap_segment_spec base left bits tail s.config.state s.headPos 0]
  all_goals
    cases hcfg : s.config
    simp_all

/--
The return-to-start program finishes on the first cell of the current region, or its ending blank if
the region is empty. It preserves the arbitrary regions beyond the separating blanks and uses
exactly `left.length + 2` head moves.
-/
theorem seekLeftEnd_segment (base : StackTape Symbol) (left bits : List Symbol)
    (tail : StackTape Symbol) (s : TMState tm)
    (hs : s.config.BiTape = segment (stackAppend left (StackTape.cons none base)) bits tail) :
    Runs (seekLeftEnd tm) s (segment (StackTape.cons none base) (left.reverse ++ bits) tail)
      (s.headPos - left.length) (left.length + 2) := by
  apply Spec.runs
  vcgen [seekLeftEnd_segment_spec base tail left bits s.config.state s.headPos 0]
  all_goals
    cases hcfg : s.config
    simp_all

end Generic

variable {tm : SingleTapeTM Bool} [DecidableEq tm.State]

/--
`shiftBitLeft tm bit` is a Turing machine program that expects the current cell to contain `bit` and
the cell to its left to be blank. It erases the current cell, writes `bit` into that left blank, and
finishes one cell to the right of its original position, ready to process the next source bit.

This is a machine template. The containing Turing machine fixes its parameters once when
including it. The same finite program runs on every input length.
-/
def shiftBitLeft (tm : SingleTapeTM Bool) (bit : Bool) : Prog (TMQuery tm) Unit := do [TMQuery tm]
  tape ←ₜ none
  moveₜ .Left
  tape ←ₜ some bit
  moveₜ .Right
  moveₜ .Right

/-- Moving one bit left preserves its neighbors and uses exactly three head moves. -/
@[spec] theorem shiftBitLeft_spec (left : StackTape Bool) (bit : Bool) (bits : List Bool)
    (tail : StackTape Bool) (label : Option tm.State) (origin : ℤ) (elapsed : Nat) :
    ⦃ fun cost current => current.config =
        ⟨label, segment (StackTape.cons none left) (bit :: bits) tail⟩ ∧
        current.headPos = origin ∧ cost.steps = elapsed ⦄
      shiftBitLeft tm bit
    ⦃ fun _ cost final => final.config =
        ⟨label, segment (StackTape.cons none (StackTape.cons (some bit) left)) bits tail⟩ ∧
        final.headPos = origin + 1 ∧ cost.steps = elapsed + 3 ⦄ := by
  vcgen [shiftBitLeft]
  all_goals cases bits <;> simp_all [TMState.write, TMState.move, TMState.moveCost,
    BiTape.segment, BiTape.write, BiTape.moveLeft, BiTape.moveRight, add_assoc]

/--
Shifting one bit fills the blank immediately to its left and leaves its former cell blank. The head
finishes on the next source cell after exactly three head moves, and the regions surrounding the
shifted bit remain unchanged.
-/
theorem shiftBitLeft_correct (left : StackTape Bool) (bit : Bool) (bits : List Bool)
    (tail : StackTape Bool) (s : TMState tm)
    (hs : s.config.BiTape = segment (StackTape.cons none left) (bit :: bits) tail) :
    Runs (shiftBitLeft tm bit) s
      (segment (StackTape.cons none (StackTape.cons (some bit) left)) bits tail)
      (s.headPos + 1) 3 := by
  apply Spec.runs
  vcgen [shiftBitLeft_spec left bit bits tail s.config.state s.headPos 0]
  all_goals
    cases hcfg : s.config
    simp_all

/--
`shiftLeft tm` is a Turing machine program that starts on the first bit of a contiguous block with a
blank immediately to its left. It moves each bit into the preceding blank, shifting the whole block
left by one cell. It stops on the blank just after the block's original location, preserving the bit
order.

This is a machine template. The containing Turing machine fixes its parameters once when
including it. The same finite program runs on every input length.
-/
def shiftLeft (tm : SingleTapeTM Bool) : Prog (TMQuery tm) Unit := do [TMQuery tm]
  whileₜ (notₜ tape =ₜ none) do
    ifₜ tape =ₜ some true then
      shiftBitLeft tm true
    else
      shiftBitLeft tm false

/-- Shifting the word left preserves its order and uses three moves per bit. -/
@[spec] theorem shiftLeft_spec (left : StackTape Bool) (bits : List Bool) (tail : StackTape Bool)
    (label : Option tm.State) (origin : ℤ) (elapsed : Nat) :
    ⦃ fun cost current => current.config = ⟨label, segment (StackTape.cons none left) bits tail⟩ ∧
        current.headPos = origin ∧ cost.steps = elapsed ⦄
      shiftLeft tm
    ⦃ fun _ cost final => final.config =
        ⟨label, segment (StackTape.cons none (stackAppend bits.reverse left)) [] tail⟩ ∧
        final.headPos = origin + bits.length ∧ cost.steps = elapsed + 3 * bits.length ⦄ := by
  induction bits generalizing left origin elapsed with
  | nil =>
    unfold shiftLeft
    vcgen [Spec.while_false_spec]
    all_goals simp_all
  | cons bit bits ih =>
    unfold shiftLeft
    vcgen [Spec.while_step_spec (loop := shiftLeft tm) (hloop := rfl),
      shiftBitLeft_spec left true bits tail label origin elapsed,
      shiftBitLeft_spec left false bits tail label origin elapsed,
      ih (StackTape.cons (some bit) left) (origin + 1) (elapsed + 3)]
    all_goals cases bit
    all_goals simp_all [List.reverse_cons, stackAppend_append, add_assoc]
    all_goals lia

/--
The block shift moves every bit of `bits` one cell left without changing its value or order. It
preserves the surrounding regions, finishes `bits.length` cells to the right of the starting
coordinate, and uses exactly `3 * bits.length` head moves.
-/
theorem shiftLeft_correct (left : StackTape Bool) (bits : List Bool) (tail : StackTape Bool)
    (s : TMState tm) (hs : s.config.BiTape = segment (StackTape.cons none left) bits tail) :
    Runs (shiftLeft tm) s
      (segment (StackTape.cons none (stackAppend bits.reverse left)) [] tail)
      (s.headPos + bits.length) (3 * bits.length) := by
  apply Spec.runs
  vcgen [shiftLeft_spec left bits tail s.config.state s.headPos 0]
  all_goals
    cases hcfg : s.config
    simp_all

/--
`header doneBits` is a pure Lean function that describes the unary length header built so far: it
contains one `true` for each bit already copied. The header is stored to the left of the original
word.
-/
def header (doneBits : List Bool) : List Bool := List.replicate doneBits.length true

/--
`sourceLeft doneBits` is a pure Lean function that describes the cells to the left of the next
source bit. Moving left from the head encounters the processed source prefix in reverse order, then
a blank, and then the unary length header.
-/
def sourceLeft (doneBits : List Bool) : StackTape Bool :=
  stackAppend doneBits.reverse (StackTape.cons none (StackTape.mapSome (header doneBits)))

/--
`layout doneBits rest` is a pure Lean function that describes the copying loop between iterations.
From left to right, the tape contains a unary header, a blank, the source word `doneBits ++ rest`,
another blank, and the copied prefix `doneBits`. The head is on the first bit of `rest`, or on the
blank after the source word when `rest` is empty.
-/
def layout (doneBits rest : List Bool) : BiTape Bool :=
  segment (sourceLeft doneBits) rest (StackTape.mapSome doneBits)

/--
`destinationLeft doneBits rest` is a pure Lean function that describes the stack to the left of a
newly appended copy bit. It records the older copy bits, the separating blank, the unprocessed
source suffix, the temporarily erased source cell, and the processed prefix and header farther to
the left.
-/
def destinationLeft (doneBits rest : List Bool) : StackTape Bool :=
  stackAppend doneBits.reverse
    (StackTape.cons none (stackAppend rest.reverse (StackTape.cons none (sourceLeft doneBits))))

/--
`headerStart doneBits rest bit` is a pure Lean function that describes the tape after copying `bit`
and returning to the blank immediately before the unary header. The copied word has gained `bit`,
while its original source cell is still blank. This is where `restoreSource` extends the header
before returning to repair that source cell.
-/
def headerStart (doneBits rest : List Bool) (bit : Bool) : BiTape Bool :=
  segment StackTape.nil [] (stackAppend (header doneBits)
    (StackTape.cons none (stackAppend doneBits (StackTape.cons none
      (stackAppend rest (StackTape.cons none (StackTape.mapSome (doneBits ++ [bit]))))))))

/--
`putCopy tm bit` is a Turing machine program that temporarily erases the current source bit, scans
right across the remaining source and the existing copy, and appends `bit` to the copy region. It
finishes on the newly written copy bit. The erased source cell marks where the bit must later be
restored.

This is a machine template. The containing Turing machine fixes its parameters once when
including it. The same finite program runs on every input length.
-/
def putCopy (tm : SingleTapeTM Bool) (bit : Bool) : Prog (TMQuery tm) Unit := do [TMQuery tm]
  writeAdvance tm none
  seekRightBlank tm
  moveₜ .Right
  seekRightBlank tm
  tape ←ₜ some bit

/--
`returnHeader tm` is a Turing machine program that starts on the newly appended copy bit and makes
four leftward scans to successive blanks. These scans cross the copy, the remaining source suffix,
the processed source prefix, and the unary header. It finishes on the blank immediately before the
header without changing any cells.

This is a machine template. The containing Turing machine fixes its parameters once when
including it. The same finite program runs on every input length.
-/
def returnHeader (tm : SingleTapeTM Bool) : Prog (TMQuery tm) Unit := do [TMQuery tm]
  seekLeftGap tm
  seekLeftGap tm
  seekLeftGap tm
  seekLeftGap tm

/--
`restoreSource tm bit` is a Turing machine program that starts on the blank before the unary header
and writes a new `true` there to extend it. It then scans right to the temporarily erased source
cell, restores `bit`, and advances to the next source cell. The source word is intact again when it
finishes.

This is a machine template. The containing Turing machine fixes its parameters once when
including it. The same finite program runs on every input length.
-/
def restoreSource (tm : SingleTapeTM Bool) (bit : Bool) : Prog (TMQuery tm) Unit := do [TMQuery tm]
  tape ←ₜ some true
  seekRightBlank tm
  moveₜ .Right
  seekRightBlank tm
  writeAdvance tm (some bit)

/-- Copying the current bit appends it to the copy and leaves its source cell blank. -/
@[spec] theorem putCopy_spec (doneBits rest : List Bool) (bit : Bool)
    (label : Option tm.State) (origin : ℤ) (elapsed : Nat) :
    ⦃ fun cost current => current.config = ⟨label, layout doneBits (bit :: rest)⟩ ∧
        current.headPos = origin ∧ cost.steps = elapsed ⦄
      putCopy tm bit
    ⦃ fun _ cost final => final.config =
        ⟨label, segment (destinationLeft doneBits rest) [bit] StackTape.nil⟩ ∧
        final.headPos = origin + (rest.length + doneBits.length + 2 : Nat) ∧
        cost.steps = elapsed + rest.length + doneBits.length + 2 ⦄ := by
  unfold putCopy
  rw [← bind_assoc]
  apply Std.WP.Triple.bind (mid := fun _ cost current => current.config =
    ⟨label, segment (stackAppend rest.reverse (StackTape.cons none (sourceLeft doneBits)))
      [] (StackTape.mapSome doneBits)⟩ ∧
    current.headPos = origin + 1 + rest.length ∧ cost.steps = elapsed + 1 + rest.length)
  · vcgen [writeAdvance_spec,
      seekRightBlank_segment_spec (StackTape.cons none (sourceLeft doneBits))
        (StackTape.mapSome doneBits) rest label (origin + 1) (elapsed + 1)]
    all_goals simp_all [layout, TMState.write, TMState.move, TMState.moveCost]
  · intro _
    vcgen [seekRightBlank_segment_spec
      (StackTape.cons none
        (stackAppend rest.reverse (StackTape.cons none (sourceLeft doneBits))))
      StackTape.nil doneBits label (origin + 1 + rest.length + 1)
      (elapsed + 1 + rest.length + 1)]
    all_goals simp_all [destinationLeft, TMState.write, TMState.move, TMState.moveCost]
    all_goals lia

/--
The append phase adds `bit` after the existing copied prefix and leaves the head on that new bit.
The source cell remains temporarily erased, and the head travels right by `rest.length +
doneBits.length + 2` cells using exactly that many head moves.
-/
theorem putCopy_correct (doneBits rest : List Bool) (bit : Bool) (s : TMState tm)
    (hs : s.config.BiTape = layout doneBits (bit :: rest)) :
    Runs (putCopy tm bit) s (segment (destinationLeft doneBits rest) [bit] StackTape.nil)
      (s.headPos + (rest.length + doneBits.length + 2 : ℕ))
      (rest.length + doneBits.length + 2) := by
  apply Spec.runs
  vcgen [putCopy_spec doneBits rest bit s.config.state s.headPos 0]
  all_goals
    cases hcfg : s.config
    simp_all [add_assoc]

/-- Restoring the source extends the header and advances to the next source cell. -/
@[spec] theorem restoreSource_spec (doneBits rest : List Bool) (bit : Bool)
    (label : Option tm.State) (origin : ℤ) (elapsed : Nat) :
    ⦃ fun cost current => current.config = ⟨label, headerStart doneBits rest bit⟩ ∧
        current.headPos = origin ∧ cost.steps = elapsed ⦄
      restoreSource tm bit
    ⦃ fun _ cost final => final.config = ⟨label, layout (doneBits ++ [bit]) rest⟩ ∧
        final.headPos = origin + (2 * doneBits.length + 3 : Nat) ∧
        cost.steps = elapsed + 2 * doneBits.length + 3 ⦄ := by
  let copied := doneBits ++ [bit]
  let remaining := stackAppend rest (StackTape.cons none (StackTape.mapSome copied))
  let source := stackAppend doneBits (StackTape.cons none remaining)
  have hheader : (true :: header doneBits).reverse = header copied := by
    simp [header, copied, ← List.replicate_succ]
  unfold restoreSource
  rw [← bind_assoc]
  apply Std.WP.Triple.bind (mid := fun _ cost current => current.config =
    ⟨label, segment (StackTape.mapSome (header copied)) [] source⟩ ∧
    current.headPos = origin + doneBits.length + 1 ∧
    cost.steps = elapsed + doneBits.length + 1)
  · vcgen [seekRightBlank_segment_spec StackTape.nil source (true :: header doneBits)
      label origin elapsed]
    all_goals simp_all [headerStart, TMState.write, header, source, remaining, copied]
    all_goals lia
  · intro _
    vcgen [seekRightBlank_segment_spec (StackTape.cons none (StackTape.mapSome (header copied)))
      remaining doneBits label (origin + doneBits.length + 1 + 1)
      (elapsed + doneBits.length + 1 + 1), writeAdvance_spec]
    all_goals simp_all [TMState.move, TMState.moveCost, TMState.write,
      layout, sourceLeft, source, remaining, copied, List.reverse_append]
    all_goals lia

/--
The restoration phase extends the header, repairs the erased source bit, and returns to the
copying-loop layout with `doneBits ++ [bit]` processed. It finishes on the next source cell and uses
exactly `2 * doneBits.length + 3` head moves.
-/
theorem restoreSource_correct (doneBits rest : List Bool) (bit : Bool) (s : TMState tm)
    (hs : s.config.BiTape = headerStart doneBits rest bit) :
    Runs (restoreSource tm bit) s (layout (doneBits ++ [bit]) rest)
      (s.headPos + (2 * doneBits.length + 3 : ℕ)) (2 * doneBits.length + 3) := by
  apply Spec.runs
  vcgen [restoreSource_spec doneBits rest bit s.config.state s.headPos 0]
  all_goals
    cases hcfg : s.config
    simp_all

/-- The four scans return to the blank before the header and preserve every tape cell. -/
@[spec] theorem returnHeader_spec (doneBits rest : List Bool) (bit : Bool)
    (label : Option tm.State) (origin : ℤ) (elapsed : Nat) :
    ⦃ fun cost current => current.config =
        ⟨label, segment (destinationLeft doneBits rest) [bit] StackTape.nil⟩ ∧
        current.headPos = origin ∧ cost.steps = elapsed ⦄
      returnHeader tm
    ⦃ fun _ cost final => final.config = ⟨label, headerStart doneBits rest bit⟩ ∧
        final.headPos = origin - (rest.length + 3 * doneBits.length + 4 : Nat) ∧
        cost.steps = elapsed + rest.length + 3 * doneBits.length + 4 ⦄ := by
  let copied := doneBits ++ [bit]
  let remaining := stackAppend rest (StackTape.cons none (StackTape.mapSome copied))
  let source := stackAppend doneBits (StackTape.cons none remaining)
  unfold returnHeader
  apply Std.WP.Triple.bind (mid := fun _ cost current => current.config = ⟨label,
    segment (stackAppend rest.reverse (StackTape.cons none (sourceLeft doneBits)))
      [] (StackTape.mapSome copied)⟩ ∧
    current.headPos = origin - (doneBits.length + 1 : Nat) ∧
    cost.steps = elapsed + doneBits.length + 1)
  · vcgen [seekLeftGap_segment_spec
      (stackAppend rest.reverse (StackTape.cons none (sourceLeft doneBits)))
      doneBits.reverse [bit] StackTape.nil label origin elapsed]
    all_goals simp_all [destinationLeft, copied]
  · intro _
    apply Std.WP.Triple.bind (mid := fun _ cost current => current.config =
      ⟨label, segment (sourceLeft doneBits) [] remaining⟩ ∧
      current.headPos = origin - (doneBits.length + 1 : Nat) - (rest.length + 1 : Nat) ∧
      cost.steps = elapsed + doneBits.length + 1 + rest.length + 1)
    · vcgen [seekLeftGap_segment_spec (sourceLeft doneBits) rest.reverse []
        (StackTape.mapSome copied) label (origin - (doneBits.length + 1 : Nat))
        (elapsed + doneBits.length + 1)]
      all_goals simp_all [remaining, add_assoc]
    · intro _
      apply Std.WP.Triple.bind (mid := fun _ cost current => current.config =
        ⟨label, segment (StackTape.mapSome (header doneBits)) [] source⟩ ∧
        current.headPos = origin - (2 * doneBits.length + rest.length + 3 : Nat) ∧
        cost.steps = elapsed + 2 * doneBits.length + rest.length + 3)
      · vcgen [seekLeftGap_segment_spec (StackTape.mapSome (header doneBits)) doneBits.reverse []
          remaining label (origin - (doneBits.length + 1 : Nat) - (rest.length + 1 : Nat))
          (elapsed + doneBits.length + 1 + rest.length + 1)]
        all_goals simp_all [sourceLeft, source]
        all_goals lia
      · intro _
        vcgen [seekLeftGap_segment_spec StackTape.nil (header doneBits) [] source label
          (origin - (2 * doneBits.length + rest.length + 3 : Nat))
          (elapsed + 2 * doneBits.length + rest.length + 3)]
        all_goals simp_all [headerStart, header, source, remaining, copied]
        all_goals lia

/--
The four leftward scans preserve the source and copy regions and finish on the blank before the
header. Their total displacement to the left and exact head-move cost are both `rest.length + 3 *
doneBits.length + 4`.
-/
theorem returnHeader_correct (doneBits rest : List Bool) (bit : Bool) (s : TMState tm)
    (hs : s.config.BiTape = segment (destinationLeft doneBits rest) [bit] StackTape.nil) :
    Runs (returnHeader tm) s (headerStart doneBits rest bit)
      (s.headPos - (rest.length + 3 * doneBits.length + 4 : ℕ))
      (rest.length + 3 * doneBits.length + 4) := by
  apply Spec.runs
  vcgen [returnHeader_spec doneBits rest bit s.config.state s.headPos 0]
  all_goals
    cases hcfg : s.config
    simp_all [add_assoc]

/--
`copyBit tm bit` is a Turing machine program that copies the current source bit into the separate
region on the right, returns left to extend the unary header, and restores the original source bit.
It finishes on the next source cell, ready for another iteration.

This is a machine template. The containing Turing machine fixes its parameters once when
including it. The same finite program runs on every input length.
-/
def copyBit (tm : SingleTapeTM Bool) (bit : Bool) : Prog (TMQuery tm) Unit := do [TMQuery tm]
  putCopy tm bit
  returnHeader tm
  restoreSource tm bit

/-- One iteration copies and restores one bit, then advances the head by one cell. -/
@[spec] theorem copyBit_spec (doneBits rest : List Bool) (bit : Bool)
    (label : Option tm.State) (origin : ℤ) (elapsed : Nat) :
    ⦃ fun cost current => current.config = ⟨label, layout doneBits (bit :: rest)⟩ ∧
        current.headPos = origin ∧ cost.steps = elapsed ⦄
      copyBit tm bit
    ⦃ fun _ cost final => final.config = ⟨label, layout (doneBits ++ [bit]) rest⟩ ∧
        final.headPos = origin + 1 ∧
        cost.steps = elapsed + 2 * rest.length + 6 * doneBits.length + 9 ⦄ := by
  vcgen [copyBit, putCopy_spec doneBits rest bit label origin elapsed,
    returnHeader_spec doneBits rest bit label
      (origin + (rest.length + doneBits.length + 2 : Nat))
      (elapsed + rest.length + doneBits.length + 2),
    restoreSource_spec doneBits rest bit label
      (origin + (rest.length + doneBits.length + 2 : Nat) -
        (rest.length + 3 * doneBits.length + 4 : Nat))
      (elapsed + rest.length + doneBits.length + 2 + rest.length + 3 * doneBits.length + 4)]
  all_goals simp_all
  all_goals lia

/--
One copying iteration preserves the source word, extends the copied prefix and unary header by one
bit, and advances the head to the next source cell. Its exact cost is `2 * rest.length + 6 *
doneBits.length + 9` head moves.
-/
theorem copyBit_correct (doneBits rest : List Bool) (bit : Bool) (s : TMState tm)
    (hs : s.config.BiTape = layout doneBits (bit :: rest)) :
    Runs (copyBit tm bit) s (layout (doneBits ++ [bit]) rest) (s.headPos + 1)
      (2 * rest.length + 6 * doneBits.length + 9) := by
  apply Spec.runs
  vcgen [copyBit_spec doneBits rest bit s.config.state s.headPos 0]
  all_goals
    cases hcfg : s.config
    simp_all [add_assoc]

/--
`copyLoop tm` is a Turing machine program that processes every remaining source bit by selecting the
corresponding `copyBit` program through a tape-symbol test. Each iteration restores the source bit,
grows the copy and header, and advances to the next source cell. The loop stops on the blank after
the source word, leaving the copy separated from it by that blank.

This is a machine template. The containing Turing machine fixes its parameters once when
including it. The same finite program runs on every input length.
-/
def copyLoop (tm : SingleTapeTM Bool) : Prog (TMQuery tm) Unit := do [TMQuery tm]
  whileₜ (notₜ tape =ₜ none) do
    ifₜ tape =ₜ some true then
      copyBit tm true
    else
      copyBit tm false

/-- The loop copies every remaining bit and records its exact quadratic move count. -/
@[spec] theorem copyLoop_spec (doneBits bits : List Bool) (label : Option tm.State)
    (origin : ℤ) (elapsed : Nat) :
    ⦃ fun cost current => current.config = ⟨label, layout doneBits bits⟩ ∧
        current.headPos = origin ∧ cost.steps = elapsed ⦄
      copyLoop tm
    ⦃ fun _ cost final => final.config = ⟨label, layout (doneBits ++ bits) []⟩ ∧
        final.headPos = origin + bits.length ∧ cost.steps =
          elapsed + 4 * bits.length ^ 2 + 6 * doneBits.length * bits.length +
            5 * bits.length ⦄ := by
  induction bits generalizing doneBits origin elapsed with
  | nil =>
    unfold copyLoop
    vcgen [Spec.while_false_spec]
    all_goals simp_all [layout]
  | cons bit bits ih =>
    unfold copyLoop
    vcgen [Spec.while_step_spec (loop := copyLoop tm) (hloop := rfl),
      copyBit_spec doneBits bits true label origin elapsed,
      copyBit_spec doneBits bits false label origin elapsed,
      ih (doneBits ++ [bit]) (origin + 1)
        (elapsed + 2 * bits.length + 6 * doneBits.length + 9)]
    all_goals cases bit
    all_goals simp_all [layout, List.append_assoc, add_assoc]
    all_goals ring_nf at *

/--
The copying loop extends the processed prefix from `doneBits` to `doneBits ++ bits` while preserving
the source and building the matching header and copy. It finishes on the blank after the source word
and uses exactly `4 * bits.length ^ 2 + 6 * doneBits.length * bits.length + 5 * bits.length` head
moves.
-/
theorem copyLoop_correct (doneBits bits : List Bool) (s : TMState tm)
    (hs : s.config.BiTape = layout doneBits bits) :
    Runs (copyLoop tm) s (layout (doneBits ++ bits) []) (s.headPos + bits.length)
      (4 * bits.length ^ 2 + 6 * doneBits.length * bits.length + 5 * bits.length) := by
  apply Spec.runs
  vcgen [copyLoop_spec doneBits bits s.config.state s.headPos 0]
  all_goals
    cases hcfg : s.config
    simp_all [add_assoc]

/--
`finishCopy tm` is a Turing machine program that starts on the blank between the completed source
and its copy. It shifts the copy one cell left to join the two words, then replaces the blank
between the unary header and source with `false`. It returns to the first header cell, producing the
contiguous Boolean pair encoding.

This is a machine template. The containing Turing machine fixes its parameters once when
including it. The same finite program runs on every input length.
-/
def finishCopy (tm : SingleTapeTM Bool) : Prog (TMQuery tm) Unit := do [TMQuery tm]
  moveₜ .Right
  shiftLeft tm
  moveₜ .Left
  seekLeftGap tm
  tape ←ₜ some false
  seekLeftEnd tm

/--
`duplicate tm` is a Turing machine program that starts on the first cell of the input and builds an
encoding of two copies on the same tape. It first runs the copying loop and then joins the regions
into a word of the form `true` repeated `input.length` times, followed by `false`, the input, and
the input again. It finishes on the first output cell, to the left of the original input.

This is a machine template. The containing Turing machine fixes its parameters once when
including it. The same finite program runs on every input length.
-/
def duplicate (tm : SingleTapeTM Bool) : Prog (TMQuery tm) Unit := do [TMQuery tm]
  copyLoop tm
  finishCopy tm

/-- Joining the two copies produces their pair encoding and returns to its first cell. -/
@[spec] theorem finishCopy_spec (input : List Bool) (label : Option tm.State)
    (origin : ℤ) (elapsed : Nat) :
    ⦃ fun cost current => current.config = ⟨label, layout input []⟩ ∧
        current.headPos = origin ∧ cost.steps = elapsed ⦄
      finishCopy tm
    ⦃ fun _ cost final => final.config =
        ⟨label, BiTape.mk₁ (Problems.BooleanTapeEncoding.pair input input)⟩ ∧
        final.headPos = origin - (2 * input.length + 1 : Nat) ∧
        cost.steps = elapsed + 6 * input.length + 5 ⦄ := by
  vcgen [finishCopy, shiftLeft_spec (sourceLeft input) input StackTape.nil
      label (origin + 1) (elapsed + 1),
    seekLeftGap_segment_spec (StackTape.mapSome (header input)) (input ++ input).reverse []
      StackTape.nil label (origin + input.length) (elapsed + 3 * input.length + 2),
    seekLeftEnd_segment_spec StackTape.nil StackTape.nil (header input)
      (false :: (input ++ input)) label (origin - (input.length + 1 : Nat))
      (elapsed + 5 * input.length + 3)]
  all_goals simp_all [layout, sourceLeft, header, TMState.move, TMState.moveCost,
    TMState.write, List.reverse_append, stackAppend_append, Problems.BooleanTapeEncoding.pair]
  all_goals lia

/--
Finishing the copy transforms the completed loop layout into
`Problems.BooleanTapeEncoding.pair input input`
and puts the head on the first output cell. From the blank after the source, the head finishes `2 *
input.length + 1` cells to the left, using exactly `6 * input.length + 5` head moves.
-/
theorem finishCopy_correct (input : List Bool) (s : TMState tm)
    (hs : s.config.BiTape = layout input []) :
    Runs (finishCopy tm) s (BiTape.mk₁ (Problems.BooleanTapeEncoding.pair input input))
      (s.headPos - (2 * input.length + 1 : ℕ)) (6 * input.length + 5) := by
  apply Spec.runs
  vcgen [finishCopy_spec input s.config.state s.headPos 0]
  all_goals
    cases hcfg : s.config
    simp_all

/-- Duplication produces the pair of two input copies and records the exact quadratic cost. -/
@[spec] theorem duplicate_spec (input : List Bool) (label : Option tm.State)
    (origin : ℤ) (elapsed : Nat) :
    ⦃ fun cost current => current.config = ⟨label, BiTape.mk₁ input⟩ ∧
        current.headPos = origin ∧ cost.steps = elapsed ⦄
      duplicate tm
    ⦃ fun _ cost final => final.config =
        ⟨label, BiTape.mk₁ (Problems.BooleanTapeEncoding.pair input input)⟩ ∧
        final.headPos = origin - (input.length + 1 : Nat) ∧
        cost.steps = elapsed + 4 * input.length ^ 2 + 11 * input.length + 5 ⦄ := by
  vcgen [duplicate, copyLoop_spec [] input label origin elapsed,
    finishCopy_spec input label (origin + input.length)
      (elapsed + 4 * input.length ^ 2 + 5 * input.length)]
  all_goals simp_all [layout, sourceLeft, header]
  all_goals lia

/--
Duplication produces the Boolean pair encoding of `(input, input)`, preserves the control state, and
finishes `input.length + 1` cells to the left of the original coordinate. Its exact cost is `4 *
input.length ^ 2 + 11 * input.length + 5` head moves. Empty input produces the one-bit word
`[false]`.
-/
theorem duplicate_correct (input : List Bool) (s : TMState tm)
    (hs : s.config.BiTape = BiTape.mk₁ input) :
    Runs (duplicate tm) s (BiTape.mk₁ (Problems.BooleanTapeEncoding.pair input input))
      (s.headPos - (input.length + 1 : ℕ)) (4 * input.length ^ 2 + 11 * input.length + 5) := by
  apply Spec.runs
  vcgen [duplicate_spec input s.config.state s.headPos 0]
  all_goals
    cases hcfg : s.config
    simp_all [add_assoc]

/--
This value packages the copying Turing machine program with its output and cost guarantees. It
produces the Boolean pair encoding of two copies, puts the head on the first output cell at `origin
- (input.length + 1)`, and obeys the quadratic bound `4 * input.length ^ 2 + 11 * input.length + 5`
on head moves.
-/
@[simps program]
def duplicateComputer : Duplicator (tm := tm)
    (fun input => 4 * input.length ^ 2 + 11 * input.length + 5)
    (fun input origin => origin - (input.length + 1 : ℕ)) where
  program := duplicate tm
  correct input s hs := by
    obtain ⟨cost, final, hc, ht, hp, htime⟩ := duplicate_correct input s hs
    exact ⟨cost, final, hc, ht, hp, htime.le⟩

/--
Duplication allocates no more new cells than its exact head-move count of `4 * input.length ^ 2 + 11
* input.length + 5`. Its final allocation count includes every cell already recorded in the initial
state, as well as any cells added during copying.
-/
theorem duplicate_space (input : List Bool) (s : TMState tm)
    (hs : s.config.BiTape = BiTape.mk₁ input) :
    ∃ cost final, Completes (duplicate tm) s cost final ∧
      cost.steps = 4 * input.length ^ 2 + 11 * input.length + 5 ∧
      cost.cellsAllocated ≤ 4 * input.length ^ 2 + 11 * input.length + 5 ∧
      final.cellsAllocated.card ≤
        s.cellsAllocated.card + (4 * input.length ^ 2 + 11 * input.length + 5) :=
  (duplicate_correct input s hs).space

/--
This value proves polynomial-time computability of producing the Boolean pair encoding of two copies
of the input. It uses the physical duplication program and its quadratic head-move bound, with the
head finishing at the beginning of the encoded output.
-/
noncomputable def duplicatePolyTimeComputable :
    TMQuery.PolyTimeComputable (fun input => Problems.BooleanTapeEncoding.pair input input) :=
  EncodedComputer.polyTimeComputable (tm := tm)
    (outputEncoding := fun p : List Bool × List Bool => Problems.BooleanTapeEncoding.pair p.1 p.2)
    (f := fun input => (input, input))
    (position := fun input origin => origin - (input.length + 1 : ℕ))
    (poly := 4 * Polynomial.X ^ 2 + 11 * Polynomial.X + 5)
    (EncodedComputer.mono (duplicateComputer (tm := tm)) (by intro input; simp))

end Algolean.Algorithms.SingleTapeTuringMachines.Copying
