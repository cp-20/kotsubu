import Spec.JpegInitialList

/-! # A complete initial AC chunk

The index for an end comes from all preceding levels and end
slots. Use the same physical records for each square. In the
capacity test a split can be anywhere, even inside a square. -/

namespace Kotsubu.Spec.Jpeg.InitialChunk
open ACJoined ACNotes InitialList

def writtenBlocks (scan : Scan) : State → List Square → List (List Nat)
  | _, [] => []
  | s, x :: xs => words scan s x :: writtenBlocks scan (step s (describe scan x)) xs

def legal (scan : Scan) (xs : List Square) := ∀ x ∈ xs, Sparse.allows scan scan.first x.levels

theorem blocks (scan : Scan) (s : State) (xs : List Square) :
    (writtenBlocks scan s xs).length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => rw [writtenBlocks, List.length_cons, ih, List.length_cons]

theorem each {scan : Scan} (s : State) {xs : List Square}
    (ac : 0 < scan.first) (bound : scan.last < 64) (ok : legal scan xs) :
    ACReserve.fits 128 (writtenBlocks scan s xs) := by
  induction xs generalizing s with
  | nil =>
    intro w hw
    simp [writtenBlocks] at hw
  | cons x xs ih =>
    intro w hw
    rw [writtenBlocks, List.mem_cons] at hw
    rcases hw with rfl | inside
    · exact cost _ ac bound (ok x (by simp))
    · exact ih _ (fun v hv => ok v (by simp [hv])) w inside

theorem fromIndex (scan : Scan) (run : Nat) (left : List Block) (xs : List Square)
    (few : (left ++ xs.map (describe scan)).length ≤ 32)
    (fit : ∀ b ∈ left ++ xs.map (describe scan), b.signs ≤ 63)
    (start : run ≤ 32735) :
    let s := walk (beginAt run) left
    let ws := ACRecord.notes (beginAt run) (left ++ xs.map (describe scan))
    (expand ws s.index (xs.flatMap (one scan))).flatten = (writtenBlocks scan s xs).flatten := by
  induction xs generalizing left with
  | nil => rfl
  | cons x xs ih =>
    let b := describe scan x
    have shape : (left ++ [b]) ++ xs.map (describe scan) =
        left ++ (x :: xs).map (describe scan) := by simp [b]
    have tail := ih (left ++ [b]) (by rw [shape]; exact few)
      (by rw [shape]; exact fit)
    have afterOne : walk (beginAt run) (left ++ [b]) = step (walk (beginAt run) left) b := by
      rw [after, walk, walk]
    dsimp only at tail ⊢
    rw [shape, afterOne] at tail
    have front := written scan run left x (xs.map (describe scan)) few fit start
    dsimp only at front
    rw [List.flatMap_cons, splitAt, List.flatten_append, writtenBlocks, List.flatten_cons, next]
    exact congr (congrArg List.append front) tail

theorem guard {scan : Scan} {run : Nat} {xs : List Square} {left right : List Slot}
    (parts : left ++ right = xs.flatMap (one scan))
    (few : xs.length ≤ 32) (start : run ≤ 32735)
    (ac : 0 < scan.first) (bound : scan.last < 64) (ok : legal scan xs) :
    ACReserve.check (ACRecord.notes (beginAt run) (xs.map (describe scan))) left right ≤ 2 * 2392 - 140 := by
  have fit : ∀ b ∈ xs.map (describe scan), b.signs ≤ 63 := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact levelCount ac bound (ok x hx)
  have n : (xs.map (describe scan)).length ≤ 32 := by simpa using few
  have full := fromIndex scan run [] xs n fit start
  dsimp only [List.nil_append, walk, beginAt] at full
  rw [← parts] at full
  have cost := ACReserve.against full (each (beginAt run) ac bound ok)
    (by rw [blocks]; exact few)
  have notes := ACRecord.capacity (beginAt run) (xs.map (describe scan))
  change ACReserve.check (ACRecord.notes (beginAt run) (xs.map (describe scan))) left right ≤
    32 * 128 + (ACRecord.notes (beginAt run) (xs.map (describe scan))).length at cost
  omega
/-- info: 'Kotsubu.Spec.Jpeg.InitialChunk.blocks' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms blocks

/-- info: 'Kotsubu.Spec.Jpeg.InitialChunk.each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms each

/-- info: 'Kotsubu.Spec.Jpeg.InitialChunk.fromIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fromIndex

/-- info: 'Kotsubu.Spec.Jpeg.InitialChunk.guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms guard

end Kotsubu.Spec.Jpeg.InitialChunk
