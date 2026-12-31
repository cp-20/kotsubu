import Spec.WriterNumbers

/-! # The prefix and extra bits of a run of WebP groups

The value returned by prefix_of selects the green code. The other
result is written through a pointer and controls both the width and
the mask of the bits between this code and the distance code. -/

namespace Kotsubu.Spec.Writer.Followed.GroupLength

theorem narrow {y : Nat} (small : y < 4096) : followBits y ≤ 10 := by
  unfold followBits
  split
  · decide
  have := (Nat.log2_lt (show y ≠ 0 by omega)).mpr (show y < 2 ^ 12 by omega)
  omega

/-- The generated function decrements its unsigned argument. Its
    output parameter may have any value on entry. -/
theorem splitRun {s : PrefixOf.State} {y : Nat} (x : s.x = y + 1) (small : y < 4096)
    (fuel : Nat) : (PrefixOf.run fuel s).result = prefixOf y ∧
    (PrefixOf.run fuel s).more 0 = followBits y := by
  have top : y < 2 ^ 20 := by omega
  have bits := narrow small
  have fits : ((followBits y : Int) % 2 ^ 32).toNat = followBits y := by omega
  simp only [PrefixOf.run, x, below_is top, bits_is top, fits, Nat.shiftRight_eq_div_pow,
    ite_true, and_true]
  have pref := prefix_length small
  by_cases short : y < 2
  · simp only [short, decide_true, ite_true, prefixOf]
  · simp only [short, decide_false, Bool.false_eq_true, ite_false, prefixOf] at pref ⊢
    generalize y / 2 ^ followBits y = q at pref ⊢
    omega

/-- The unsigned mask in write_group_image. -/
def extra (run : Int) (more : Nat) :=
  ((run - 1) % 2 ^ 32).toNat &&& ((((1 <<< more) % 2 ^ 32) + (2 ^ 32 - 1)) % 2 ^ 32)

theorem low {y : Nat} (small : y < 4096) :
    extra ((y : Int) + 1) (followBits y) = restBits y := by
  have top : 2 ^ followBits y ≤ 2 ^ 10 :=
    Nat.pow_le_pow_right (by decide) (narrow small)
  have room := Nat.two_pow_pos (followBits y)
  have mask : (((1 <<< followBits y : Nat) % 2 ^ 32) + (2 ^ 32 - 1)) % 2 ^ 32 =
      2 ^ followBits y - 1 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; omega
  have unsigned : (((y : Int) + 1 - 1) % 2 ^ 32).toNat = y := by omega
  rw [extra, mask, unsigned, Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem number {s : PrefixOf.State} {y i : Nat} {f : File} (x : s.x = y + 1)
    (small : y < 4096) (fuel : Nat)
    (bits : lowBits f i ((PrefixOf.run fuel s).more 0) =
      .ok (extra ((y : Int) + 1) ((PrefixOf.run fuel s).more 0))) :
    Vp8l.readValue (PrefixOf.run fuel s).result f i =
      .ok (y + 1, i + (PrefixOf.run fuel s).more 0) := by
  obtain ⟨first, more⟩ := splitRun x small fuel
  rw [more, low small] at bits
  rw [first, more]
  exact value_back (by omega) bits
/-- info: 'Kotsubu.Spec.Writer.Followed.GroupLength.narrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms narrow

/-- info: 'Kotsubu.Spec.Writer.Followed.GroupLength.splitRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms splitRun

/-- info: 'Kotsubu.Spec.Writer.Followed.GroupLength.low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms low

/-- info: 'Kotsubu.Spec.Writer.Followed.GroupLength.number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms number

end Kotsubu.Spec.Writer.Followed.GroupLength
