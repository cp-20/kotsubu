import Spec.JpegShortNotes

/-! # Updating and looking up a short-band end in JPEG

The first pass changes short runs directly in the token list.
The join queries the same records for long runs. Both accesses
have to agree, also after skipping blocks without an end slot. -/

namespace Kotsubu.Spec.Jpeg.ShortLookup
open ACNotes ShortNotes ACRecord ACUpdates ACRunUpdate

def observation (k : Nat) (v : Cell) (ws : List Nat) :=
  ((query k ws).1, visit (change 1) k v ws)

theorem passed {s : State} {k : Nat} (v : Cell) (ws : List Nat)
    (earlier : s.index < k) (fit : k < 2048) :
    observation k v (word s :: ws) = observation k v ws := by
  have small := Nat.lt_trans earlier fit
  rw [observation, query, visit, sameSlot small, (fields small).1, ite_eq_left earlier,
    ite_eq_right (Nat.ne_of_lt earlier)]
  rfl

theorem skip {k : Nat} (v : Cell) (s : State) (left right : List Block)
    (past : (finish s left).index ≤ k) (small : k < 2048) :
    observation k v (records s (left ++ right)) =
      observation k v (records (finish s left) right) := by
  induction left generalizing s with
  | nil => rfl
  | cons b left ih =>
    rw [finish] at past ⊢
    rw [List.cons_append, records]
    split
    · rename_i has
      have strict := occupied (s := s) has.1
      have lower := ordered (advance s b) left
      rw [passed v _ (by omega) small]
      exact ih _ past
    · exact ih _ past

theorem ahead {k : Nat} (s : State) (xs : List Block)
    (before : k < s.index) (fit : (finish s xs).index ≤ 2048) (v : Cell) :
    observation k v (records s xs) = (1, v) := by
  induction xs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [finish] at fit
    have later := Nat.lt_of_lt_of_le before (ShortNotes.later s b)
    have tail := ih (advance s b) later fit
    rw [records]
    split
    · rename_i has
      have strict := occupied (s := s) has.1
      have lower := ordered (advance s b) bs
      have small : s.index < 2048 := by omega
      rw [observation, query, visit, (fields small).1, sameSlot small, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      have stayed := congrArg Prod.snd tail
      exact Prod.ext rfl stayed
    · exact tail

theorem here (s : State) (b : Block) (bs : List Block) (v : Cell)
    (has : front s b) (space : (finish s (b :: bs)).index ≤ 2048) :
    observation s.index v (records s (b :: bs)) =
      (s.pending, if 1 < s.pending then change 1 s.pending v else v) := by
  rw [finish] at space
  have strict := occupied (s := s) has.1
  have lower := ordered (advance s b) bs
  have small : s.index < 2048 := by omega
  have tail := ahead (advance s b) bs strict space
  rw [records]
  by_cases longer : 1 < s.pending
  · have needs : extra s b := ⟨has.1, longer⟩
    rw [ite_eq_left needs, ite_eq_left longer, observation, query, visit, (fields small).1,
      sameSlot small, (fields small).2, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl, ite_eq_left rfl]
    have updated := congrArg Prod.snd (tail (change 1 s.pending v))
    exact Prod.ext rfl updated
  · have one : s.pending = 1 := by have := has.2; omega
    rw [ite_eq_right (show ¬ extra s b from fun h => longer h.2), ite_eq_right longer, one]
    exact tail v

theorem located (run : Nat) (left : List Block) (b : Block) (right : List Block) (v : Cell)
    (few : (left ++ b :: right).length ≤ 32) (ok : ShortNotes.short (left ++ b :: right))
    (fits : run ≤ 32735) (has : front (finish (beginAt run) left) b) :
    let s := finish (beginAt run) left
    let ws := records (beginAt run) (left ++ b :: right)
    observation s.index v ws =
      (s.pending, if 1 < s.pending then change 1 s.pending v else v) := by
  have size := ShortNotes.room few ok fits
  dsimp only
  rw [ShortLookup.skip v _ _ _ (Nat.le_refl _) size.1]
  exact here _ _ _ _ has size.2.2
/-- info: 'Kotsubu.Spec.Jpeg.ShortLookup.passed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms passed

/-- info: 'Kotsubu.Spec.Jpeg.ShortLookup.skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms skip

/-- info: 'Kotsubu.Spec.Jpeg.ShortLookup.ahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ahead

/-- info: 'Kotsubu.Spec.Jpeg.ShortLookup.here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms here

/-- info: 'Kotsubu.Spec.Jpeg.ShortLookup.located' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms located

end Kotsubu.Spec.Jpeg.ShortLookup
