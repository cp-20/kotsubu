import Spec.JpegACJoined
import Spec.JpegACRoom
import Spec.JpegFirstRoom

/-! # The capacity tests in both JPEG joins

Split a chunk at any replacement. Count all earlier output and
one reserved word per unprocessed slot. Relate the whole list to
the words of the specified blocks. At this point the break in
either loop cannot be taken. -/

namespace Kotsubu.Spec.Jpeg.ACReserve
open ACJoined

def fits (size : Nat) (blocks : List (List Nat)) :=
  ∀ xs ∈ blocks, xs.length ≤ size

theorem chunk {blocks : List (List Nat)} {size} (ok : fits size blocks) :
    blocks.flatten.length ≤ blocks.length * size := by
  induction blocks with
  | nil => simp
  | cons b bs ih =>
    have front := ok b (by simp)
    have rest := ih (fun x hx => ok x (by simp [hx]))
    rw [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

def first (s : HeaderNames.Scan) (scan : Scan) (xs : List Nat) :=
  ∃ c ops, BandProgram.Valid s scan 0 c ops ∧ 0 < c.k ∧
    xs = (BandProgram.inputs s.mode 0 ops).map (TokenBuffer.value s.mode)

def last (scan : Scan) (xs : List Nat) :=
  ∃ a k n p, ACLayout.Fits scan a k n p ∧ 0 < k ∧
    xs = (LaterBand.words 2 p).map (TokenBuffer.value 2)

theorem earlier {s scan xs} (ok : first s scan xs) (bound : scan.last < 64) :
    xs.length ≤ 126 := by
  obtain ⟨c, ops, steps, ac, rfl⟩ := ok
  rw [List.length_map]
  have n := FirstRoom.limit steps
  omega

theorem later {scan xs} (ok : last scan xs) (bound : scan.last < 64) :
    xs.length ≤ 64 := by
  obtain ⟨a, k, n, p, steps, ac, rfl⟩ := ok
  rw [List.length_map]
  exact ACRoom.square steps ac bound

def check (ws : List Nat) (left right : List Slot) :=
  let done := left.length
  let total := (left ++ right).length
  let n := (expand ws 0 left).flatten.length
  n + total - done

theorem against {blocks : List (List Nat)} {ws : List Nat} {left right : List Slot} {size}
    (same : (expand ws 0 (left ++ right)).flatten = blocks.flatten)
    (ok : fits size blocks) (few : blocks.length ≤ 32) :
    check ws left right ≤ 32 * size + ws.length := by
  have spare := atSplit ws left right
  rw [same] at spare
  have cost := Nat.le_trans (chunk ok) (Nat.mul_le_mul_right size few)
  simp only [check, List.length_append]
  omega

theorem initial {s} {scan : Scan} {state bs left right blocks}
    (few : List.length bs ≤ 32) (bound : scan.last < 64)
    (same : (expand (ACRecord.notes state bs) 0 (left ++ right)).flatten =
      (blocks : List (List Nat)).flatten)
    (perBlock : blocks.length ≤ bs.length) (ok : ∀ x ∈ blocks, first s scan x) :
    check (ACRecord.notes state bs) left right ≤ 2 * 2392 - 140 := by
  have cost := against (size := 126) same (fun x hx => earlier (ok x hx) bound) (by omega)
  have n := ACRecord.capacity state bs
  omega

theorem refinement {scan : Scan} {state bs left right blocks}
    (few : List.length bs ≤ 32) (bound : scan.last < 64)
    (same : (expand (ACRecord.notes state bs) 0 (left ++ right)).flatten =
      (blocks : List (List Nat)).flatten)
    (perBlock : blocks.length ≤ bs.length) (ok : ∀ x ∈ blocks, last scan x) :
    check (ACRecord.notes state bs) left right ≤ 2392 - 2 * 140 := by
  have cost := against (size := 64) same (fun x hx => later (ok x hx) bound) (by omega)
  have n := ACRecord.capacity state bs
  omega
/-- info: 'Kotsubu.Spec.Jpeg.ACReserve.chunk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chunk

/-- info: 'Kotsubu.Spec.Jpeg.ACReserve.earlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms earlier

/-- info: 'Kotsubu.Spec.Jpeg.ACReserve.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms later

/-- info: 'Kotsubu.Spec.Jpeg.ACReserve.against' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms against

/-- info: 'Kotsubu.Spec.Jpeg.ACReserve.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms initial

/-- info: 'Kotsubu.Spec.Jpeg.ACReserve.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refinement

end Kotsubu.Spec.Jpeg.ACReserve
