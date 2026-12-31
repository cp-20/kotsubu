import Spec.JpegShortEnd
import Spec.JpegInitialChunk

/-! # Complete compact lists for a JPEG band of eight AC places

Advance by the occupied slots, including a leading end only
when needed. The physical stream is the same concatenation of
block words as for a full list with empty end slots removed. -/

namespace Kotsubu.Spec.Jpeg.ShortBand
open ACNotes InitialList ShortNotes

def items (scan : Scan) : State → List Square → List ACJoined.Slot
  | _, [] => []
  | s, x :: xs => ShortEnd.slots scan s x ++ items scan (advance s (describe scan x)) xs

theorem pending (s : State) (b : Block) : (advance s b).pending = (step s b).pending := by
  by_cases empty : b.signs = 0 <;> simp only [step, advance, empty, ↓reduceIte]

theorem same (s t : State) (bs : List Block) (start : s.pending = t.pending) :
    (finish s bs).pending = (walk t bs).pending := by
  induction bs generalizing s t with
  | nil => exact start
  | cons b bs ih =>
    rw [finish, walk]
    apply ih
    rw [pending]
    by_cases empty : b.signs = 0 <;> simp only [step, empty, start, ↓reduceIte]

theorem logical (scan : Scan) (s t : State) (x : Square) (start : s.pending = t.pending) :
    words scan s x = words scan t x := by
  simp only [words, tokens, start]

theorem fromIndex (scan : Scan) (run : Nat) (left : List Block) (xs : List Square)
    (few : (left ++ xs.map (describe scan)).length ≤ 32)
    (ok : ShortNotes.short (left ++ xs.map (describe scan))) (fits : run ≤ 32735) :
    let s := finish (beginAt run) left
    let ws := records (beginAt run) (left ++ xs.map (describe scan))
    (ACJoined.expand ws s.index (items scan s xs)).flatten =
      (InitialChunk.writtenBlocks scan (walk (beginAt run) left) xs).flatten := by
  induction xs generalizing left with
  | nil => rfl
  | cons x xs ih =>
    let b := describe scan x
    have shape : (left ++ [b]) ++ xs.map (describe scan) =
        left ++ (x :: xs).map (describe scan) := by simp [b]
    have tail := ih (left ++ [b]) (by rw [shape]; exact few) (by rw [shape]; exact ok)
    dsimp only at tail ⊢
    rw [shape, ShortNotes.append, finish, finish, after, walk, walk] at tail
    have front := ShortEnd.portionAt scan run left x (xs.map (describe scan)) few ok fits
    dsimp only at front
    rw [items, ACJoined.splitAt, List.flatten_append, InitialChunk.writtenBlocks, List.flatten_cons,
      ShortEnd.advanceBy]
    have first := front.trans (logical scan _ _ x (same (beginAt run) (beginAt run) left rfl))
    exact congr (congrArg List.append first) tail

theorem guard {scan : Scan} {xs : List Square} {run : Nat} {left right : List ACJoined.Slot}
    (parts : left ++ right = items scan (beginAt run) xs)
    (first : scan.first = 1) (last : scan.last = 8)
    (few : xs.length ≤ 32) (ok : InitialChunk.legal scan xs) (fits : run ≤ 32735) :
    ACReserve.check (records (beginAt run) (xs.map (describe scan))) left right ≤ 2 * 2392 - 140 := by
  have small : ShortNotes.short (xs.map (describe scan)) := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    have n := (InitialSlots.size (ok x hx)).1
    change x.levels.length ≤ 8
    omega
  have count : (xs.map (describe scan)).length ≤ 32 := by simpa using few
  have matchWords := fromIndex scan run [] xs count small fits
  dsimp only [List.nil_append, walk, finish] at matchWords
  rw [← parts] at matchWords
  have limit := ACReserve.against matchWords (InitialChunk.each (beginAt run) (by omega) (by omega) ok)
    (by rw [InitialChunk.blocks]; exact few)
  have notes := (ShortNotes.size (beginAt run) _ small).2.2
  omega
/-- info: 'Kotsubu.Spec.Jpeg.ShortBand.pending' depends on axioms: [propext] -/
#guard_msgs in #print axioms pending

/-- info: 'Kotsubu.Spec.Jpeg.ShortBand.same' depends on axioms: [propext] -/
#guard_msgs in #print axioms same

/-- info: 'Kotsubu.Spec.Jpeg.ShortBand.logical' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms logical

/-- info: 'Kotsubu.Spec.Jpeg.ShortBand.fromIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fromIndex

/-- info: 'Kotsubu.Spec.Jpeg.ShortBand.guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms guard

end Kotsubu.Spec.Jpeg.ShortBand
