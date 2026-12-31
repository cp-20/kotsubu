import Spec.JpegACRecord

/-! # The space left while joining exceptional JPEG tokens

Every slot still waiting for its replacement costs one word in
the guard. A replacement can disappear only at an end whose
record gives zero blocks. Moving past its rank spends that record
even if the search cursor points at it until the next lookup. -/

namespace Kotsubu.Spec.Jpeg.JoinRoom
open ACRecord

def remaining (k : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws =>
    (if k ≤ number w ∧ blocks w = 0 then 1 else 0) + remaining k ws

theorem few (k : Nat) (ws : List Nat) : remaining k ws ≤ ws.length := by
  induction ws with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    rw [remaining, List.length_cons]
    split <;> omega

theorem later (k : Nat) (ws : List Nat) : remaining (k + 1) ws ≤ remaining k ws := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    simp only [remaining]
    split <;> split <;> omega

theorem used {k : Nat} {ws : List Nat} (empty : (query k ws).1 = 0) :
    remaining (k + 1) ws < remaining k ws := by
  induction ws with
  | nil => simp [query] at empty
  | cons w ws ih =>
    simp only [remaining]
    by_cases before : number w < k
    · rw [query, ite_eq_left before] at empty
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simpa only [Nat.zero_add] using ih empty
    · rw [query, ite_eq_right before] at empty
      have zero : number w = k ∧ blocks w = 0 := by
        by_cases eq : number w = k
        · rw [ite_eq_left eq] at empty
          exact ⟨eq, empty⟩
        · simp [eq] at empty
      have weak := later k ws
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      omega

def covered (ws : List Nat) : Nat → List (List Nat) → Prop
  | _, [] => True
  | k, xs :: rest => (xs = [] → (query k ws).1 = 0) ∧ covered ws (k + 1) rest

theorem waiting {ws k rest} (ok : covered ws k rest) :
    rest.length ≤ rest.flatten.length + remaining k ws := by
  induction rest generalizing k with
  | nil => simp
  | cons xs rest ih =>
    rw [covered] at ok
    have tail := ih ok.2
    rw [List.length_cons, List.flatten_cons, List.length_append]
    cases xs with
    | nil =>
      have spent := used (ok.1 rfl)
      rw [List.length_nil]
      omega
    | cons x xs =>
      have weak := later k ws
      rw [List.length_cons]
      omega

theorem joined {ws : List Nat} (left right : List (List Nat))
    (ok : covered ws left.length right) :
    left.flatten.length + right.length ≤ (left ++ right).flatten.length + ws.length := by
  have tail := waiting ok
  have bound := few left.length ws
  rw [List.flatten_append, List.length_append]
  omega

theorem initial {s : ACNotes.State} {bs : List ACNotes.Block}
    (left right : List (List Nat)) (small : bs.length ≤ 32)
    (ok : covered (notes s bs) left.length right)
    (output : (left ++ right).flatten.length ≤ 32 * 126) :
    left.flatten.length + right.length ≤ 2 * 2392 - 140 := by
  have bound := joined left right ok
  have space := capacity s bs
  omega

theorem refinement {s : ACNotes.State} {bs : List ACNotes.Block}
    (left right : List (List Nat)) (small : bs.length ≤ 32)
    (ok : covered (notes s bs) left.length right)
    (output : (left ++ right).flatten.length ≤ 32 * 64) :
    left.flatten.length + right.length ≤ 2392 - 2 * 140 := by
  have bound := joined left right ok
  have space := capacity s bs
  omega
/-- info: 'Kotsubu.Spec.Jpeg.JoinRoom.few' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms few

/-- info: 'Kotsubu.Spec.Jpeg.JoinRoom.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms later

/-- info: 'Kotsubu.Spec.Jpeg.JoinRoom.used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms used

/-- info: 'Kotsubu.Spec.Jpeg.JoinRoom.waiting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms waiting

/-- info: 'Kotsubu.Spec.Jpeg.JoinRoom.joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joined

/-- info: 'Kotsubu.Spec.Jpeg.JoinRoom.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms initial

/-- info: 'Kotsubu.Spec.Jpeg.JoinRoom.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refinement

end Kotsubu.Spec.Jpeg.JoinRoom
