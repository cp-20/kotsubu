import Spec.JpegAmplitude
import Spec.JpegGaps

/-! # From the observed JPEG amplitude words to the table inputs

A word carries the table side, the last few zeros, a category and
the high payload. A continuation, when present, contributes the
remaining bits and is never a second table lookup. Use zero for
the absent continuation without reading the following word. -/

namespace Kotsubu.Spec.Jpeg.ObservedAC
open TokensFollowed

def kind (p a : Nat) := a / 2 ^ p
def width (p a : Nat) := kind p a % 16
def extra (p a : Nat) := width p a - p
def low (p a : Nat) := a % 2 ^ p

def runs (p a gap : Nat) :=
  jpegTokenZeros {} {} (gap / 16 : Nat) (kind p a / 16 % 16 : Nat) = gap

theorem named {p side gap n bits : Nat} (short : n < 16) (fits : bits < 2 ^ p) :
    let a := Kinds.token side (gap % 16) n * 2 ^ p + bits
    width p a = n ∧ kind p a / 256 = side ∧ runs p a gap := by
  dsimp only [width, runs, kind]
  rw [Nat.mul_comm (Kinds.token _ _ _), Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt fits, Nat.add_zero]
  unfold jpegTokenZeros Kinds.token
  omega

structure Says (p side gap a b : Nat) (v : Int) : Prop where
  positive : 0 < width p a
  small : width p a ≤ 10
  table : kind p a / 256 = side
  zeros : runs p a gap
  rest : if extra p a = 0 then b = 0
    else kind p b = 15 + 16 * (extra p a - 1) ∧ low p b < 2 ^ extra p a
  clean : low p a * 2 ^ extra p a + low p b < 2 ^ width p a
  signed : jpegTokenSign {} {} (jpegTokenField {} {} (low p a) (2 ^ extra p a : Nat) (low p b))
    (2 ^ width p a : Nat) = v

variable {p side gap a b : Nat} {v : Int}

theorem split (h : Says p side gap a b v) :
    Signed.width v = width p a ∧ Signed.payload v / 2 ^ extra p a = low p a ∧
      Signed.payload v % 2 ^ extra p a = low p b := by
  have last := h.rest
  have fit : low p b < 2 ^ extra p a := by
    split at last
    · rw [last, low, Nat.zero_mod]
      exact Nat.two_pow_pos _
    · exact last.2
  exact Amplitude.unique h.positive fit h.clean h.signed

theorem letter (h : Says p side gap a b v) :
    Kinds.token side (gap % 16) (Signed.width v) = kind p a := by
  have zeros := h.zeros
  unfold runs jpegTokenZeros at zeros
  have table := h.table
  rw [Kinds.token, (split h).1, width]
  omega

theorem fragments (h : Says p side gap a b v) :
    (Fragments.first p (Events.amplitude v)).value = low p a ∧
    (Fragments.last p (Events.amplitude v)).value = low p b := by
  obtain ⟨w, first, last⟩ := split h
  have bits : v.natAbs < 2 ^ 31 := (Signed.category v 31).mp
    (Nat.le_trans (Nat.le_of_eq w) (Nat.le_trans h.small (by decide)))
  simp only [Fragments.first, Fragments.last, Events.amplitude, Signed.c_bits bits, w,
    Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨first, last⟩

theorem joined (p a : Nat) : kind p a * 2 ^ p + low p a = a := by
  rw [kind, low, Nat.mul_comm, Nat.div_add_mod]

theorem symbol (h : Says p side gap a b v) {mode : Nat} (shift : Passes.shift mode = p) :
    TokenBuffer.value mode (Fragments.head p (Kinds.token side (gap % 16) (Signed.width v))
      (2 + side) (16 * (gap % 16) + Signed.width v) (Events.amplitude v)) = a := by
  simp only [TokenBuffer.value, Fragments.head, shift, letter h, (fragments h).1]
  exact joined p a

theorem continuation (h : Says p side gap a b v) {mode : Nat} (shift : Passes.shift mode = p)
    (long : 0 < extra p a) :
    TokenBuffer.value mode (Fragments.raw (Fragments.last p (Events.amplitude v))) = b := by
  have more := h.rest
  rw [ite_eq_right (Nat.ne_of_gt long)] at more
  have raw : (Fragments.raw (Fragments.last p (Events.amplitude v))).kind = kind p b := by
    simp only [Fragments.raw, Fragments.last, Events.amplitude, Kinds.token, (split h).1,
      more.1, extra, Nat.zero_mul, Nat.zero_add]
    omega
  rw [TokenBuffer.value, shift, raw]
  change kind p b * 2 ^ p + (Fragments.last p (Events.amplitude v)).value = b
  rw [(fragments h).2, joined]
/-- info: 'Kotsubu.Spec.Jpeg.ObservedAC.named' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms named

/-- info: 'Kotsubu.Spec.Jpeg.ObservedAC.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms split

/-- info: 'Kotsubu.Spec.Jpeg.ObservedAC.letter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms letter

/-- info: 'Kotsubu.Spec.Jpeg.ObservedAC.fragments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fragments

/-- info: 'Kotsubu.Spec.Jpeg.ObservedAC.joined' depends on axioms: [propext] -/
#guard_msgs in #print axioms joined

/-- info: 'Kotsubu.Spec.Jpeg.ObservedAC.symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms symbol

/-- info: 'Kotsubu.Spec.Jpeg.ObservedAC.continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms continuation

end Kotsubu.Spec.Jpeg.ObservedAC
