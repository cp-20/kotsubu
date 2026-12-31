import Spec.JpegRunToken

/-! # Which blocks end at a token in a progressive JPEG list

A block contributes a leading end and one token per sign if it has
any signs. A full block uses its last coefficient and needs no end
afterwards. Earlier pending blocks belong to the next occupied block.
A single block is the default. It needs no explicit record when the
immediately preceding block had a sign and was not full. -/

namespace Kotsubu.Spec.Jpeg.ACNotes

structure Block where
  signs : Nat
  full : Bool

structure State where
  index : Nat
  pending : Nat
  plain : Bool

def beginAt (run : Nat) : State := ⟨0, run, decide (run = 1)⟩

def ok (s : State) := s.plain = true → s.pending = 1

def issued (b : Block) := if b.signs = 0 then 0 else 1 + b.signs

def step (s : State) (b : Block) : State :=
  if b.signs = 0 then ⟨s.index, s.pending + 1, false⟩
  else ⟨s.index + 1 + b.signs, if b.full then 0 else 1, !b.full⟩

def walk (s : State) : List Block → State
  | [] => s
  | b :: bs => walk (step s b) bs

def count : List Block → Nat
  | [] => 0
  | b :: bs => issued b + count bs

theorem initial (run : Nat) : ok (beginAt run) := by simp [ok, beginAt]

theorem valid (s : State) (b : Block) : ok (step s b) := by
  cases full : b.full <;> by_cases empty : b.signs = 0 <;> simp [ok, step, empty, full]

theorem index (s : State) (b : Block) : (step s b).index = s.index + issued b := by
  by_cases empty : b.signs = 0 <;> simp [step, issued, empty, Nat.add_assoc]

theorem position (s : State) (bs : List Block) : (walk s bs).index = s.index + count bs := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => rw [walk, ih, index, count, Nat.add_assoc]

theorem after (s : State) (left right : List Block) :
    walk s (left ++ right) = walk (walk s left) right := by
  induction left generalizing s with
  | nil => rfl
  | cons b bs ih => rw [List.cons_append, walk, walk, ih]

theorem state {s : State} (start : ok s) (bs : List Block) : ok (walk s bs) := by
  induction bs generalizing s with
  | nil => exact start
  | cons b bs ih => exact ih (valid _ _)

theorem empty (s : State) (bs : List Block) (none : ∀ b ∈ bs, b.signs = 0) :
    walk s bs = ⟨s.index, s.pending + bs.length, if bs.isEmpty then s.plain else false⟩ := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [walk, ih _ (fun a ha => none a (by simp [ha]))]
    have zero := none b (by simp)
    simp [step, zero, Nat.add_comm, Nat.add_left_comm]

theorem following (s : State) (b : Block) (has : 0 < b.signs)
    (bs : List Block) (none : ∀ e ∈ bs, e.signs = 0) :
    let t := walk s (b :: bs)
    t.index = s.index + 1 + b.signs ∧
      t.pending = bs.length + 1 - b.full.toNat ∧
      (t.plain = true ↔ bs = [] ∧ b.full = false) := by
  dsimp only [walk]
  rw [empty _ bs none]
  cases full : b.full <;> cases bs <;> simp [step, Nat.ne_of_gt has, full] <;> omega

theorem bounds (s : State) (bs : List Block) (fits : ∀ b ∈ bs, b.signs ≤ 63) :
    (walk s bs).index ≤ s.index + 64 * bs.length ∧
    (walk s bs).pending ≤ s.pending + bs.length := by
  induction bs generalizing s with
  | nil => simp [walk]
  | cons b bs ih =>
    have size := fits b (by simp)
    have rest : ∀ a ∈ bs, a.signs ≤ 63 := fun a ha => fits a (by simp [ha])
    have tail := ih (step s b) rest
    rw [walk, List.length_cons]
    by_cases zero : b.signs = 0 <;> cases full : b.full <;>
      simp only [step, zero, full, ↓reduceIte, Bool.false_eq_true] at * <;> omega

theorem room {run : Nat} {bs : List Block} {b : Block} (few : bs.length < 32) (fit : ∀ a ∈ bs, a.signs ≤ 63)
    (start : run ≤ 32735) (has : 0 < b.signs) :
    let t := walk (beginAt run) bs
    t.index < 2048 ∧ t.pending ≤ 32767 ∧ t.index < (step t b).index := by
  obtain ⟨size, ends⟩ := bounds (beginAt run) bs fit
  rw [show (beginAt run).index = 0 from rfl] at size
  rw [show (beginAt run).pending = run from rfl] at ends
  dsimp only
  rw [index]
  simp only [issued, Nat.ne_of_gt has, ↓reduceIte]
  omega

/-- info: 'Kotsubu.Spec.Jpeg.ACNotes.initial' depends on axioms: [propext] -/
#guard_msgs in #print axioms initial

/-- info: 'Kotsubu.Spec.Jpeg.ACNotes.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid

/-- info: 'Kotsubu.Spec.Jpeg.ACNotes.index' depends on axioms: [propext] -/
#guard_msgs in #print axioms index

/-- info: 'Kotsubu.Spec.Jpeg.ACNotes.position' depends on axioms: [propext] -/
#guard_msgs in #print axioms position

/-- info: 'Kotsubu.Spec.Jpeg.ACNotes.after' does not depend on any axioms -/
#guard_msgs in #print axioms after

/-- info: 'Kotsubu.Spec.Jpeg.ACNotes.state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms state

/-- info: 'Kotsubu.Spec.Jpeg.ACNotes.empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms empty

/-- info: 'Kotsubu.Spec.Jpeg.ACNotes.following' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms following

/-- info: 'Kotsubu.Spec.Jpeg.ACNotes.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bounds

/-- info: 'Kotsubu.Spec.Jpeg.ACNotes.room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room

end Kotsubu.Spec.Jpeg.ACNotes
