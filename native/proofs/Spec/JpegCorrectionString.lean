import Spec.JpegRefineWords

/-! # Putting correction bits into raw words

A correction string can start anywhere between two Huffman
symbols. Split it into groups of sixteen, leaving a possibly
shorter last group. There is no token for an empty group. -/

namespace Kotsubu.Spec.Jpeg.CorrectionString
open Writer Coefficient

def word : List Bool → Word
  | [] => ⟨0, 0⟩
  | b :: bs => (RefineWords.digit b).join .jpeg (word bs)

theorem size (bs : List Bool) : (word bs).size = bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [word, Word.join, RefineWords.digit, ih, Nat.add_comm]

theorem value (bs : List Bool) : (word bs).Clean ∧ (word bs).bits .jpeg = bs := by
  induction bs with
  | nil => exact ⟨by unfold Word.Clean; decide, rfl⟩
  | cons b bs ih =>
    obtain ⟨clean, first⟩ := RefineWords.single b
    rw [word, Word.join_bits .jpeg clean ih.1, first, ih.2]
    exact ⟨Word.join_clean .jpeg clean ih.1, rfl⟩

def put : Nat → List Bool → List HeaderNames.Input
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, b :: bs =>
    Fragments.raw (word (b :: bs.take 15)) :: put n (bs.drop 15)

def tokens (bs : List Bool) := put ((bs.length + 15) / 16) bs

theorem count (n : Nat) (bs : List Bool) :
    (put n bs).length = min n ((bs.length + 15) / 16) := by
  induction n generalizing bs with
  | zero => simp [put]
  | succ n ih =>
    cases bs with
    | nil => simp [put]
    | cons b bs =>
      rw [put, List.length_cons, ih, List.length_drop, List.length_cons]
      omega

theorem raw {bs : List Bool} (pos : 0 < bs.length) (small : bs.length ≤ 16) :
    Events.fits 2 [Fragments.raw (word bs)] := by
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  have n := size bs
  exact ⟨(value bs).1,
    ⟨0, Fields.Shape.raw (.inr (.inl rfl)) (by omega) (show (word bs).size ≤ 16 by omega)⟩,
    by omega⟩

theorem fits (n : Nat) (bs : List Bool) : Events.fits 2 (put n bs) := by
  induction n generalizing bs with
  | zero => simp [put, Events.fits]
  | succ n ih =>
    cases bs with
    | nil => simp [put, Events.fits]
    | cons b bs =>
      have first := raw (bs := b :: bs.take 15) (by simp) (by simp; omega)
      exact Events.append first (ih (bs.drop 15))

theorem bits {s : HeaderNames.Scan} (n : Nat) (bs : List Bool) (room : bs.length ≤ n * 16)
    (known : ready s (put n bs)) : s.stream (put n bs) = bs := by
  induction n generalizing bs with
  | zero =>
    have nil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [put, nil, HeaderNames.Scan.stream]
  | succ n ih =>
    cases bs with
    | nil => simp [put, HeaderNames.Scan.stream]
    | cons b bs =>
      rw [put] at known ⊢
      have one := PrefixField.uncoded (known _ List.mem_cons_self)
      have rest := ih (bs.drop 15) (by rw [List.length_drop]; rw [List.length_cons] at room; omega)
        (fun t ht => known t (List.mem_cons_of_mem _ ht))
      unfold HeaderNames.Scan.stream at rest ⊢
      simp only [List.map_cons, List.flatMap_cons, one, rest, (value _).2]
      rw [List.cons_append, List.take_append_drop]

theorem whole {s : HeaderNames.Scan} {bs : List Bool} (known : ready s (tokens bs)) :
    s.stream (tokens bs) = bs :=
  bits _ bs (by omega) known

/-- info: 'Kotsubu.Spec.Jpeg.CorrectionString.size' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms size

/-- info: 'Kotsubu.Spec.Jpeg.CorrectionString.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value

/-- info: 'Kotsubu.Spec.Jpeg.CorrectionString.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.CorrectionString.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms raw

/-- info: 'Kotsubu.Spec.Jpeg.CorrectionString.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fits

/-- info: 'Kotsubu.Spec.Jpeg.CorrectionString.bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bits

/-- info: 'Kotsubu.Spec.Jpeg.CorrectionString.whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms whole

end Kotsubu.Spec.Jpeg.CorrectionString
