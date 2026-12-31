import Spec.JpegTokenBuffer

/-! # One or two physical tokens for a logical field

A JPEG field can straddle the token of the symbol and a raw token.
The writer keeps its high bits first and a right-aligned suffix.
Recover the whole field after the table trials. The reader does
not need to know the split point to join two such fields. -/

namespace Kotsubu.Spec.Jpeg.Fragments
open HeaderNames Writer

def first (p : Nat) (w : Word) : Word :=
  ⟨min w.size p, w.value >>> (w.size - p)⟩

def last (p : Nat) (w : Word) : Word :=
  ⟨w.size - p, w.value &&& (2 ^ (w.size - p) - 1)⟩

theorem clean (p : Nat) {w : Word} (small : w.Clean) :
    (first p w).Clean ∧ (last p w).Clean := by
  unfold Word.Clean first last
  simp only [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨?_, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
    show min w.size p + (w.size - p) = w.size by omega]
  exact small

theorem joined (p : Nat) (w : Word) : (first p w).join .jpeg (last p w) = w := by
  have low : w.value % 2 ^ (w.size - p) < 2 ^ (w.size - p) := Nat.mod_lt _ (Nat.two_pow_pos _)
  simp only [Word.join, first, last, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow,
    ite_true,
    show min w.size p + (w.size - p) = w.size by omega]
  rw [← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftLeft_eq, Nat.mul_comm, Nat.div_add_mod]

theorem whole {p : Nat} {w : Word} (fits : w.size ≤ p) : first p w = w := by
  simp [first, Nat.min_eq_left fits, Nat.sub_eq_zero_of_le fits]

def head (p kind table symbol : Nat) (w : Word) : Input :=
  ⟨kind, ⟨table, symbol, (first p w).size⟩, (first p w).value⟩

def raw (w : Word) : Input := ⟨Kinds.token 0 (w.size - 1) 15, ⟨4, 0, w.size⟩, w.value⟩

def put (p kind table symbol : Nat) (w : Word) : List Input :=
  head p kind table symbol w :: if p < w.size then [raw (last p w)] else []

def recover : List Token → Option Word
  | [t] => some t.extra
  | [t, ⟨none, x⟩] => some (t.extra.join .jpeg x)
  | _ => none

theorem field (s : Scan) (t : Input) :
    (Issued.request (s.item t)).extra = ⟨t.meaning.plain, t.payload⟩ := by
  simp [Issued.request, Issued.field, Scan.item, (Sharing.fields _ _ _).2]

theorem plain (s : Scan) (w : Word) : Issued.request (s.item (raw w)) = ⟨none, w⟩ := by
  simp [Issued.request, Issued.field, Scan.item, Sharing.chosen, raw]

theorem restored (s : Scan) (p kind table symbol : Nat) (w : Word) :
    recover ((put p kind table symbol w).map fun t => Issued.request (s.item t)) = some w := by
  have start : (Issued.request (s.item (head p kind table symbol w))).extra = first p w := by
    rw [field]
    rfl
  unfold put
  split
  next => rw [List.map_cons, List.map_singleton, plain, recover, start, joined]
  next h => rw [List.map_cons, List.map_nil, recover, start, whole (Nat.le_of_not_gt h)]

/-- The bitwise operations on both physical words, before stores. -/
theorem stored {mode p : Nat} (shift : Passes.shift mode = p)
    (kind table symbol : Nat) {w : Word} (small : w.Clean) (room : w.size ≤ p + p) :
    (put p kind table symbol w).map (TokenBuffer.value mode) =
      ((kind <<< p) ||| (w.value >>> (w.size - p))) ::
        if p < w.size then
          [(((15 ||| ((w.size - p - 1) <<< 4)) <<< p) ||| (w.value &&& (2 ^ (w.size - p) - 1)))]
        else [] := by
  have front : (first p w).value < 2 ^ p :=
    Nat.lt_of_lt_of_le (clean p small).1 (Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _))
  have back : (last p w).value < 2 ^ p :=
    Nat.lt_of_lt_of_le (clean p small).2 (Nat.pow_le_pow_right (by decide) (show w.size - p ≤ p by omega))
  have start : (kind <<< p ||| (first p w).value) = kind * 2 ^ p + (first p w).value := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt front, Nat.shiftLeft_eq]
  have name : (15 ||| ((w.size - p - 1) <<< 4)) = (raw (last p w)).kind := by
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : (15 : Nat) < 2 ^ 4),
      Nat.shiftLeft_eq, Nat.mul_comm]
    simp [raw, last, Kinds.token]
  change _ = (kind <<< p ||| (first p w).value) :: (if p < w.size then
    [((15 ||| ((w.size - p - 1) <<< 4)) <<< p ||| (last p w).value)] else [])
  rw [start, name, ← Nat.shiftLeft_add_eq_or_of_lt back, Nat.shiftLeft_eq]
  by_cases h : p < w.size <;> simp [put, h, TokenBuffer.value, shift, head, raw]
/-- info: 'Kotsubu.Spec.Jpeg.Fragments.clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clean

/-- info: 'Kotsubu.Spec.Jpeg.Fragments.joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joined

/-- info: 'Kotsubu.Spec.Jpeg.Fragments.whole' depends on axioms: [propext] -/
#guard_msgs in #print axioms whole

/-- info: 'Kotsubu.Spec.Jpeg.Fragments.field' depends on axioms: [propext] -/
#guard_msgs in #print axioms field

/-- info: 'Kotsubu.Spec.Jpeg.Fragments.plain' depends on axioms: [propext] -/
#guard_msgs in #print axioms plain

/-- info: 'Kotsubu.Spec.Jpeg.Fragments.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms restored

/-- info: 'Kotsubu.Spec.Jpeg.Fragments.stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stored

end Kotsubu.Spec.Jpeg.Fragments
