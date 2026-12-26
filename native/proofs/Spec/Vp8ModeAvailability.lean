import Spec.Vp8StartBools

/-! # The end of the first partition

The reader asks whether it has the bits of a bool *before* that bool. The
normalization after the last one may move past the end. In that case only
another bool would need data that the partition doesn't have. -/

namespace Kotsubu.Spec.Vp8.Places

namespace Availability

/-- The condition NOTHING_LEFT of vp8/state.h, with a shift of a 64-bit word. -/
def nothingLeft (pos value stop : Nat) : Bool :=
  (value <<< 8) % 2 ^ 64 == 0 && (pos == stop || value == 0)

/-- Either all eight bits of the value are in the word, or some of them
    remain to be loaded. The initial marker alone is eight bits short. -/
def Records (data : File) (c : Coder) (b : Buffer) : Prop :=
  Holds data c b ∨
  (b.pos ≤ data.size ∧ b.range = c.range ∧
    ∃ n : Nat, 0 < n ∧ n ≤ 8 ∧ c.bit = 8 * b.pos + n ∧ Short data c n b.value)

/-- The start of the data and the end in C include the file offset.
    The position in the definition is relative to the partition. -/
def TestBeforeBool : Prop :=
  ∀ (data : File) (c : Coder) (b : Buffer) (base : Nat), Records data c b →
    nothingLeft (base + b.pos) b.value (base + data.size) = decide (8 * data.size < c.bit)

-- A byte left to load, a value with all eight bits, and one bit past the end.
-- Testing the position alone, or testing for a word of zero, would get these wrong.
#guard !nothingLeft 10 (2 ^ 63) 11
#guard !nothingLeft 18 (2 ^ 55) 18
#guard nothingLeft 18 (2 ^ 56) 18
#guard nothingLeft 10 (2 ^ 63) 10

theorem test_before_bool : TestBeforeBool := by
  intro data c b base records
  have low : (b.value <<< 8) % 2 ^ 64 = 0 ↔ b.value % 2 ^ 56 = 0 := by
    rw [Nat.shiftLeft_eq]
    omega
  apply Bool.eq_iff_iff.mpr
  simp only [nothingLeft, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, low, decide_eq_true_eq]
  rcases records with ⟨size, lo, hi, _, shape⟩ | ⟨size, _, n, pos, max, offset, short⟩
  · have present := left data c (8 * b.pos - c.bit) (by omega)
    rw [← shape] at present
    omega
  · have zero : b.value % 2 ^ 56 = 0 := by
      rw [short.2.2]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.pow_dvd_pow 2 (by omega : 56 ≤ 55 + n))
        (Nat.dvd_mul_left _ _))
    have marker : 0 < b.value := by
      rw [short.2.2]
      exact Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
    omega

/-- The input of the check is the one that the preceding bool left.
    This needs no bound on the output position of the current bool. -/
theorem available {d e : Decoder} {p : Nat} {v : Bool} {b : Buffer} (base : Nat)
    (records : Records d.data (coderOf d) b) (read : readBool p d = .ok (v, e)) :
    nothingLeft (base + b.pos) b.value (base + d.data.size) = false := by
  simp only [readBool, Decoder.complete, Plain.passed, decide_eq_true_eq] at read
  rw [test_before_bool _ _ _ _ records]
  exact decide_eq_false (Nat.not_lt_of_le read.1)

/-- The marker put into the word by start_bools. Every partition opened
    by Decoder.start has a byte for the first bool. -/
theorem initial {data : File} {d : Decoder} (base : Nat) (started : Decoder.start data = .ok d) :
    Records data (coderOf d) ⟨0, 255, 2 ^ 63⟩ ∧
      nothingLeft base (2 ^ 63) (base + data.size) = false := by
  obtain ⟨init, _, _, size, short⟩ := start_bools data d started
  have same : Records data (coderOf d) ⟨0, 255, 2 ^ 63⟩ := by
    rw [← init] at short ⊢
    exact Or.inr ⟨Nat.zero_le _, rfl, 8, by decide, Nat.le_refl _, rfl, short⟩
  refine ⟨same, ?_⟩
  have h := test_before_bool _ _ _ base same
  rw [← init] at h
  exact h.trans (decide_eq_false (by change ¬8 * data.size < 8; omega))

/-- info: 'Kotsubu.Spec.Vp8.Places.Availability.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms available

end Availability
end Kotsubu.Spec.Vp8.Places
