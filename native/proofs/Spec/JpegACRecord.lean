import Spec.JpegACNotes

/-! # From a block prefix to the run that blocks_of returns

The first stored end accounts for the run on entry and any leading
empty blocks. Thereafter, an adjacent non-full predecessor gives an
implicit one. A full predecessor followed by one empty block also
gives one, but in this case note_ends writes an explicit record.

The cursor stays at an equal record. This lets the writer ask for
the same token again, or skip ahead to an arbitrary later one. -/

namespace Kotsubu.Spec.Jpeg.ACRecord

open ACNotes

def word (s : State) := s.pending * 65536 + s.index

def number (w : Nat) := w % 65536

def blocks (w : Nat) := w / 65536

def needed (s : State) := if s.index = 0 then s.pending != 1 else !s.plain

def notes (s : State) : List Block → List Nat
  | [] => []
  | b :: bs =>
    let rest := notes (step s b) bs
    if b.signs > 0 ∧ needed s then word s :: rest else rest

def query (k : Nat) : List Nat → Nat × List Nat
  | [] => (1, [])
  | w :: ws =>
    if number w < k then query k ws
    else (if number w = k then blocks w else 1, w :: ws)

theorem fields {s : State} (space : s.index < 2048) :
    number (word s) = s.index ∧ blocks (word s) = s.pending := by
  unfold number blocks word
  omega

theorem initial (run : Nat) (bs : List Block) (none : ∀ b ∈ bs, b.signs = 0) :
    let t := walk (beginAt run) bs
    t.index = 0 ∧ t.pending = run + bs.length ∧ (needed t = true ↔ run + bs.length ≠ 1) := by
  rw [empty _ _ none]
  simp [beginAt, needed]

theorem later (s : State) (b : Block) (has : 0 < b.signs)
    (bs : List Block) (none : ∀ e ∈ bs, e.signs = 0) :
    let t := walk s (b :: bs)
    t.pending = bs.length + 1 - b.full.toNat ∧ (needed t = true ↔ bs ≠ [] ∨ b.full = true) := by
  obtain ⟨used, run, plain⟩ := following s b has bs none
  dsimp only
  refine ⟨run, ?_⟩
  have nz : (walk s (b :: bs)).index ≠ 0 := by omega
  cases full : b.full <;> cases h : (walk s (b :: bs)).plain <;>
    simp [needed, nz, full, h] at plain ⊢ <;> assumption

theorem omitted {s : State} (good : ok s) (skip : needed s = false) : s.pending = 1 := by
  by_cases zero : s.index = 0
  · simpa [needed, zero] using skip
  · exact good (by simpa [needed, zero] using skip)

theorem capacity (s : State) (bs : List Block) : (notes s bs).length ≤ bs.length := by
  induction bs generalizing s with
  | nil => simp [notes]
  | cons b bs ih =>
    have rest := ih (step s b)
    simp only [notes, List.length_cons]
    split
    · rw [List.length_cons]; omega
    · omega

theorem lower (s : State) (bs : List Block) (fit : s.index + count bs ≤ 2048)
    {w : Nat} (inList : w ∈ notes s bs) : s.index ≤ number w := by
  induction bs generalizing s with
  | nil => simp [notes] at inList
  | cons b bs ih =>
    rw [count] at fit
    have rest : (step s b).index + count bs ≤ 2048 := by rw [index]; omega
    have advance : s.index ≤ (step s b).index := by rw [index]; omega
    have tail := fun (h : w ∈ notes (step s b) bs) => Nat.le_trans advance (ih _ rest h)
    simp only [notes] at inList
    split at inList
    · rename_i yes
      rcases List.mem_cons.mp inList with rfl | later
      · simp only [issued, Nat.ne_of_gt yes.1, ↓reduceIte] at fit
        exact Nat.le_of_eq (fields (s := s) (by omega)).1.symm
      · exact tail later
    · exact tail inList

theorem past (s : State) (left right : List Block) (k : Nat)
    (atMost : (walk s left).index ≤ k) (fit : k < 2048) :
    query k (notes s (left ++ right)) = query k (notes (walk s left) right) := by
  induction left generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [walk] at atMost ⊢
    have rest := ih (step s b) atMost
    rw [position, index] at atMost
    simp only [List.cons_append, notes]
    split
    · rename_i yes
      simp only [issued, Nat.ne_of_gt yes.1, ↓reduceIte] at atMost
      have before : number (word s) < k := by rw [(fields (s := s) (by omega)).1]; omega
      rw [query, ite_eq_left before, rest]
    · exact rest

theorem here {s : State} (good : ok s) (b : Block) (has : 0 < b.signs)
    (right : List Block) (fits : s.index + count (b :: right) ≤ 2048) :
    query s.index (notes s (b :: right)) = (s.pending, notes s (b :: right)) := by
  simp only [count, issued, Nat.ne_of_gt has, ↓reduceIte] at fits
  have beyond : s.index < (step s b).index := by
    rw [index]
    simp only [issued, Nat.ne_of_gt has, ↓reduceIte]
    omega
  have rest : (step s b).index + count right ≤ 2048 := by
    simp only [index, issued, Nat.ne_of_gt has, ↓reduceIte]
    omega
  obtain ⟨idx, value⟩ := fields (s := s) (by omega)
  cases need : needed s
  · have one := omitted good need
    simp only [notes, need, Bool.false_eq_true, and_false, ↓reduceIte]
    cases tail : notes (step s b) right with
    | nil => simp [query, one]
    | cons w ws =>
      have higher := Nat.lt_of_lt_of_le beyond (lower _ _ rest (w := w) (by simp [tail]))
      simp [query, Nat.not_lt.mpr (Nat.le_of_lt higher), Nat.ne_of_gt higher, one]
  · simp [notes, need, has, query, idx, value]

theorem lookup (run : Nat) (left : List Block) (b : Block) (has : 0 < b.signs)
    (right : List Block) (few : (left ++ b :: right).length ≤ 32)
    (fit : ∀ a ∈ left ++ b :: right, a.signs ≤ 63) (start : run ≤ 32735) :
    let t := walk (beginAt run) left
    word t < 2 ^ 31 ∧ query t.index (notes (beginAt run) (left ++ b :: right)) =
      (t.pending, notes t (b :: right)) := by
  have small : left.length < 32 := by simp only [List.length_append, List.length_cons] at few; omega
  have prior : ∀ a ∈ left, a.signs ≤ 63 := fun a ha => fit a (by simp [ha])
  obtain ⟨space, endFits, _⟩ := room small prior start has
  have all := (bounds (beginAt run) _ fit).1
  rw [after, position] at all
  have limit : (beginAt run).index = 0 := rfl
  dsimp only
  refine ⟨?_, ?_⟩
  · unfold word
    omega
  · rw [past _ left _ _ (Nat.le_refl _) space]
    exact here (state (ACNotes.initial _) _) _ has _ (by omega)

/-- info: 'Kotsubu.Spec.Jpeg.ACRecord.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fields

/-- info: 'Kotsubu.Spec.Jpeg.ACRecord.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms initial

/-- info: 'Kotsubu.Spec.Jpeg.ACRecord.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms later

/-- info: 'Kotsubu.Spec.Jpeg.ACRecord.omitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms omitted

/-- info: 'Kotsubu.Spec.Jpeg.ACRecord.capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms capacity

/-- info: 'Kotsubu.Spec.Jpeg.ACRecord.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lower

/-- info: 'Kotsubu.Spec.Jpeg.ACRecord.past' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms past

/-- info: 'Kotsubu.Spec.Jpeg.ACRecord.here' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms here

/-- info: 'Kotsubu.Spec.Jpeg.ACRecord.lookup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lookup

end Kotsubu.Spec.Jpeg.ACRecord
