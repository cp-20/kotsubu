import Spec.JpegConstruction

/-! # Fields in each kind of JPEG token

Two refinement tokens can share their symbol even when they carry
different numbers of correction bits. Separate the part whose
length follows from the decoded symbol from the part whose length
comes from the positions of earlier nonzero coefficients. The
choice between the original and shared table changes neither. -/

namespace Kotsubu.Spec.Jpeg.Fields
open KindsFollowed HeaderNames

/-- Bits in the same token as the prefix, excluding corrections.
    Further bits of a wide value are issued as raw tokens. -/
def more (mode table symbol : Nat) : Nat :=
  if table < 2 then
    if mode = 3 then min symbol 7 else symbol
  else if symbol % 16 = 0 then
    if mode = 3 ∨ symbol = 240 then 0
    else if mode = 1 then min (symbol / 16) 8 else symbol / 16
  else if mode = 2 then 1 else min (symbol % 16) (if mode = 3 then 7 else 8)

def initial (mode : Nat) (m : Meaning) :=
  if m.code = 4 then m.plain else more mode m.code m.symbol

theorem shared (mode : Nat) (dc ac : Bool) (m : Meaning) :
    initial mode (Sharing.chosen dc ac m) = initial mode m := by
  unfold Sharing.chosen
  split
  next h =>
    have eq : m.code = 1 := by simpa using (Bool.and_eq_true _ _).mp h |>.2
    simp [initial, more, eq]
  next =>
    split
    next h =>
      have eq : m.code = 3 := by simpa using (Bool.and_eq_true _ _).mp h |>.2
      simp [initial, more, eq]
    next => rfl

/-- Mode, packed kind, meaning and the number of correction bits
    following the first field in the same token. -/
inductive Shape : Nat → Nat → Meaning → Nat → Prop where
  | dc {side n} : side < 2 → n ≤ 11 →
      Shape 0 (side * 16 + n) ⟨side, n, n⟩ 0
  | mean {side n} : side < 2 → n ≤ 11 →
      Shape 3 (Kinds.token side n 11) ⟨side, n, min n 7⟩ 0
  | first {side z n} : side < 2 → z < 16 → 0 < n → n ≤ 10 →
      Shape 1 (Kinds.token side z n) ⟨2 + side, 16 * z + n, min n 8⟩ 0
  | whole {side z n} : side < 2 → z < 16 → 0 < n → n ≤ 10 →
      Shape 3 (Kinds.token side z n) ⟨2 + side, 16 * z + n, min n 7⟩ 0
  | sign {z extra} : z < 16 → extra ≤ 13 →
      Shape 2 (Kinds.token 0 z (1 + extra)) ⟨2, 16 * z + 1, 1 + extra⟩ extra
  | last {extra} : extra ≤ 13 → Shape 2 (256 + extra) ⟨2, 0, extra⟩ extra
  | raw {scan n} : (scan = 1 ∨ scan = 2 ∨ scan = 3) → 0 < n →
      n ≤ (if scan = 1 then 8 else if scan = 2 then 16 else 7) →
      Shape scan (Kinds.token 0 (n - 1) 15) ⟨4, 0, n⟩ 0
  | zeros {scan side} : side < 2 → (scan = 1 ∨ scan = 2 ∧ side = 0 ∨ scan = 3) →
      Shape scan (Kinds.token side 15 0) ⟨2 + side, 240, 0⟩ 0
  | run {scan side n} : side < 2 → n < 15 → (scan = 1 ∨ scan = 2 ∧ side = 0) →
      Shape scan (Kinds.token side n 0) ⟨2 + side, 16 * n, min n (if scan = 1 then 8 else 16)⟩ 0
  | stop {side} : side < 2 → Shape 3 (Kinds.token side 0 0) ⟨2 + side, 0, 0⟩ 0

/-- Compare the integer kind before unfolding the C formula. -/
private theorem at_kind {mode k table symbol plain actual}
    (h : Kinds.means mode k table symbol plain) (same : actual = k) :
    Kinds.means mode actual table symbol plain := same.symm ▸ h

theorem specified {mode k m n} (shape : Shape mode k m n) :
    Kinds.means mode k m.code m.symbol m.plain := by
  cases shape with
  | @dc side n a b => exact at_kind (Kinds.dc side n a b) rfl
  | @mean side n _ b =>
    apply at_kind (Kinds.sequential_dc side n b)
    unfold Kinds.token
    omega
  | first a b c d => exact Kinds.first_ac _ _ _ a b c d
  | whole a b c d => exact Kinds.sequential_ac _ _ _ a b c d
  | sign a b => exact Kinds.refinement _ _ a b
  | last h => exact Kinds.last_end _ h
  | raw a b c => exact at_kind (Kinds.raw _ _ a b c) rfl
  | zeros a b => exact Kinds.zeros _ _ a b
  | run a b c => exact Kinds.run _ _ _ a b c
  | stop a => exact Kinds.sequential_end _ a

theorem room {mode k m n} (shape : Shape mode k m n) :
    k < 512 ∧ m.code < 5 ∧ m.symbol < 256 ∧ m.plain ≤ Passes.shift mode ∧
    m.plain ≤ (if m.code = 4 then 16 else 14) := by
  cases shape
  case raw =>
    have which : mode = 1 ∨ mode = 2 ∨ mode = 3 := by assumption
    rcases which with rfl | rfl | rfl <;> simp_all [Kinds.token, Passes.shift] <;> omega
  all_goals simp [Kinds.token, Passes.shift] <;> (repeat' split) <;> omega

theorem size {mode k m n} (shape : Shape mode k m n) :
    initial mode m + n = m.plain := by
  cases shape with
  | @dc side n a b | @mean side n a b => simp [initial, more, a, show side ≠ 4 by omega]
  | @first side z n a b c d | @whole side z n a b c d =>
    have low : (16 * z + n) % 16 = n := by omega
    simp [initial, more, low, Nat.ne_of_gt c, show 2 + side ≠ 4 by omega] <;> omega
  | @sign z extra a b =>
    simp [initial, more, show (16 * z + 1) % 16 = 1 by omega]
  | last => simp [initial, more]
  | raw => simp [initial]
  | @zeros scan side a b =>
    simp [initial, more, show 2 + side ≠ 4 by omega] <;> omega
  | @stop side a =>
    simp [initial, more, show 2 + side ≠ 4 by omega] <;> omega
  | @run scan side n a b c =>
    have same : (16 * n) / 16 = n := by omega
    have low : (16 * n) % 16 = 0 := by omega
    have other : 16 * n ≠ 240 := by omega
    have code : 2 + side ≠ 4 := by omega
    rcases c with rfl | ⟨rfl, rfl⟩ <;> simp [initial, more, same, low, other, code] <;> omega

theorem described {s : Scan} {t : Input} {n} (shape : Shape s.mode t.kind t.meaning n)
    (clean : t.payload < 2 ^ t.meaning.plain) :
    Construction.layout s t ∧ initial s.mode (s.item t).meaning + n = (s.item t).meaning.plain := by
  obtain ⟨bound, table, symbol, width, limit⟩ := room shape
  refine ⟨⟨bound, table, symbol, width, clean, limit, specified shape⟩, ?_⟩
  change initial s.mode (Sharing.chosen s.dc s.ac t.meaning) + n =
    (Sharing.chosen s.dc s.ac t.meaning).plain
  rw [shared, size shape, (Sharing.fields _ _ _).2]
/-- info: 'Kotsubu.Spec.Jpeg.Fields.shared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shared

/-- info: 'Kotsubu.Spec.Jpeg.Fields.specified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms specified

/-- info: 'Kotsubu.Spec.Jpeg.Fields.room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room

/-- info: 'Kotsubu.Spec.Jpeg.Fields.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms size

/-- info: 'Kotsubu.Spec.Jpeg.Fields.described' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms described

end Kotsubu.Spec.Jpeg.Fields
