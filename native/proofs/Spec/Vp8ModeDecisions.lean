import Spec.Vp8ModeAvailability
import Spec.Vp8ModeBuffer

/-! # The checked decisions of the first partition

The test for missing data is after the load and before normalization.
Show that the output of one successful decision is a state for the next
one, even if the last decision left some of the eight bits unloaded. -/

namespace Kotsubu.Spec.Vp8.Places.Availability

open Jpeg.Places (bitsAt)

/-- One iteration of the loop at the end of a partition. -/
def anotherByte (data : File) (b : Buffer) : Buffer :=
  if b.pos ≥ data.size ∨ b.value % 2 ^ 32 ≠ 0 then b else
  let zeros := if b.value = 0 then 64 else (b.value &&& (2 ^ 64 - b.value)).log2
  let byte := bitsAt data (8 * b.pos) 8
  { b with pos := b.pos + 1, value := b.value + (2 * byte + 1) * 2 ^ (zeros - 8) - 2 ^ zeros }

/-- `fill` takes four bytes together or up to three singly. -/
def fill (data : File) (b : Buffer) : Buffer :=
  if b.pos + 4 ≤ data.size then moreBits data b
  else anotherByte data (anotherByte data (anotherByte data b))

/-- The second result is the bit that `checked_bool` adds to `missing`. -/
def checked (data : File) (p : Nat) (b : Buffer) : Bool × Bool × Buffer :=
  let full := fill data b
  let (one, last) := bufferedBool p full
  (one, (full.value <<< 8) % 2 ^ 64 == 0, last)

/-- Every successful read sees enough data, and leaves the word for a
    following read. If four or more bytes are left, the fast path can
    use the word as it is. -/
def CheckedDecision : Prop :=
  ∀ (d e : Decoder) (p : Nat) (one : Bool) (b : Buffer),
    p < 256 → (coderOf d).good → Records d.data (coderOf d) b → readBool p d = .ok (one, e) →
    ∃ last, checked d.data p b = (one, false, last) ∧ (coderOf e).good ∧ e.data = d.data ∧
      Records e.data (coderOf e) last ∧
      (last.pos < e.data.size ∨ e.used ≤ 8 * e.data.size → Holds e.data (coderOf e) last)

-- The initial marker, a decision exactly at the end and then one seven
-- bits past it. Checking after normalization would reject the second one.
private def first : Buffer := ⟨0, 255, 2 ^ 63⟩
private def here : Buffer := ⟨1, 128, 2 ^ 55⟩
private def past : Buffer := ⟨1, 128, 2 ^ 62⟩

#guard checked ⟨#[0]⟩ 128 first == (false, false, here)
#guard checked ⟨#[0]⟩ 1 here == (false, false, past)
#guard (checked ⟨#[0]⟩ 1 past).2.1
#guard !((checked ⟨#[0]⟩ 1 here).2.1 == nothingLeft 1 past.value 1)

-- A shift by one extra bit changes the word, for every number of bytes loaded.
#guard (List.range 5).all fun i =>
  let data := (⟨#[0x64, 0xfe, 0xca, 0, 0xff]⟩ : File).extract 0 (i + 1)
  let pos := min 4 (i + 1)
  let expected := Buffer.mk pos 255 (word data (start data) (8 * pos - 8))
  let wrong := (2 * bitsAt data 0 (8 * pos) + 1) * 2 ^ (64 - 8 * pos)
  decide (fill data first = expected) && expected.value != wrong

variable {data : File} {c : Coder} {b : Buffer}

theorem load_byte {k y : Nat} (space : b.pos < data.size)
    (shape : b.value = (2 * y + 1) * 2 ^ k)
    (hk : k < 64) (lo : 32 ≤ k) (lt : b.value < 2 ^ 64) :
    anotherByte data b = ⟨b.pos + 1, b.range,
      b.value + (2 * bitsAt data (8 * b.pos) 8 + 1) * 2 ^ (k - 8) - 2 ^ k⟩ := by
  obtain ⟨nz, zero, count⟩ := Fast.marker shape hk lt
  simp [anotherByte, Nat.not_le.mpr space, zero.mpr lo, nz, count]

theorem one_byte (g : c.good) (h : Records data c b) (inside : c.bit ≤ 8 * data.size) :
    let next := anotherByte data b
    Holds data c next ∧ b.pos ≤ next.pos ∧
      (b.pos < next.pos ∨ next.pos = data.size ∨ c.bit + 24 ≤ 8 * next.pos) := by
  rcases h with full | ⟨sz, r, d, pos, hd, atBit, short⟩
  · obtain ⟨sz, lo, hi, r, w⟩ := full
    by_cases space : b.pos < data.size
    case neg =>
      rw [show anotherByte data b = b by simp [anotherByte, Nat.le_of_not_lt space]]
      exact ⟨⟨sz, lo, hi, r, w⟩, Nat.le_refl _, Or.inr (Or.inl (by omega))⟩
    have lt : b.value < 2 ^ 64 := w ▸ Fast.word_lt data g (by omega)
    have shape := w
    unfold word at shape
    by_cases many : c.bit + 24 ≤ 8 * b.pos
    · have nz : b.value % 2 ^ 32 ≠ 0 := by
        intro zero
        have := (Fast.marker shape (by omega) lt).2.1.mp zero
        omega
      rw [show anotherByte data b = b by simp [anotherByte, nz]]
      exact ⟨⟨sz, lo, hi, r, w⟩, Nat.le_refl _, Or.inr (Or.inr many)⟩
    rw [load_byte space shape (by omega) (by omega) lt]
    refine ⟨⟨space, by dsimp; omega, by dsimp; omega, r, ?_⟩, Nat.le_succ _, Or.inl (Nat.lt_succ_self _)⟩
    have eq := filled data c (8 * b.pos - c.bit) 8 (by omega)
    rw [show c.bit + (8 * b.pos - c.bit) = 8 * b.pos by omega,
      show 8 * b.pos - c.bit + 8 = 8 * (b.pos + 1) - c.bit by omega, ← w] at eq
    dsimp
    rw [eq, Nat.add_sub_cancel]
  · have space : b.pos < data.size := by omega
    rw [load_byte space short.2.2 (by omega) (by omega) (Fast.short_lt g hd short.2.2)]
    refine ⟨⟨space, by dsimp; omega, by dsimp; omega, r, ?_⟩, Nat.le_succ _, Or.inl (Nat.lt_succ_self _)⟩
    have eq := filled_short data c d 8 b.value short hd (by decide)
    rw [show c.bit - d = 8 * b.pos by omega, show 8 - d = 8 * (b.pos + 1) - c.bit by omega] at eq
    dsimp
    rw [eq, Nat.add_sub_cancel]

/-- Starting with the marker is eight bits short. One byte already
    restores it, and four bytes leave space for four decisions. -/
theorem loaded (g : c.good) (h : Records data c b) (inside : c.bit ≤ 8 * data.size) :
    let full := fill data b
    Holds data c full ∧ (full.pos = data.size ∨ c.bit + 24 ≤ 8 * full.pos) := by
  unfold fill
  split
  next space =>
    rcases h with full | ⟨_, r, _, _, hd, atBit, short⟩
    · obtain ⟨holds, left, _⟩ := Fast.more g full space
      exact ⟨holds, Or.inr left⟩
    · obtain ⟨holds, left, _⟩ := Fast.restore g r atBit hd short space
      exact ⟨holds, Or.inr left⟩
  next few =>
    obtain ⟨a, _, first⟩ := one_byte g h inside
    obtain ⟨s, l, second⟩ := one_byte g (Or.inl a) inside
    obtain ⟨t, m, third⟩ := one_byte g (Or.inl s) inside
    have := t.1
    exact ⟨t, by omega⟩

/-- With no bit behind the eight bits of the value, the decision
    is still defined. Its normalization can consume up to seven zeroes. -/
theorem no_more (p : Nat) (hp : p < 256) (g : c.good) :
    let next := (bool data p c).2
    Short data next (next.bit - c.bit) (wordBool p c.range (word data c 0)).2.2 := by
  have key (v r : Nat) (good : (Coder.mk (c.bit + moves r) (r * 2 ^ moves r)
      (v * 2 ^ moves r + bitsAt data c.bit (moves r))).good) :
      Short data ⟨c.bit + moves r, r * 2 ^ moves r, v * 2 ^ moves r + bitsAt data c.bit (moves r)⟩
        (moves r) ((2 * v + 1) * 2 ^ 55 * 2 ^ moves r % 2 ^ 64) := by
    have lt := bitsAt_less data c.bit (moves r)
    have eq : (v * 2 ^ moves r + bitsAt data c.bit (moves r)) / 2 ^ moves r = v := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt lt, Nat.zero_add]
    have sz : (2 * v + 1) * 2 ^ (55 + moves r) < 2 ^ 64 := by
      have limit : v * 2 ^ moves r < r * 2 ^ moves r := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) good.2.2
      have high : r * 2 ^ moves r ≤ 255 := good.2.1
      have bound := Nat.mul_le_mul_right (2 ^ moves r) (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_right limit))
      rw [Nat.succ_mul] at bound
      rw [Nat.add_comm 55, Nat.pow_add, ← Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_assoc 2 v]
      omega
    refine ⟨Nat.le_add_left _ _, ?_, ?_⟩
    · dsimp
      rw [Nat.add_sub_cancel, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lt]
    · dsimp only
      rw [eq, Nat.mul_assoc, ← Nat.pow_add, Nat.mod_eq_of_lt sz]
  have good := bool_good data p c hp g
  have marker : word data c 0 = (2 * c.value + 1) * 2 ^ 55 := by simp [word, bitsAt]
  rw [marker]
  by_cases one : split c.range p ≤ c.value
  · have yes : split c.range p * 2 ^ 56 ≤ (2 * c.value + 1) * 2 ^ 55 := by omega
    have sub : (2 * c.value + 1) * 2 ^ 55 - split c.range p * 2 ^ 56 =
        (2 * (c.value - split c.range p) + 1) * 2 ^ 55 := by omega
    simp only [bool, wordBool, one, yes, ite_true, sub, Nat.add_sub_cancel_left] at good ⊢
    exact key _ _ good
  · have no : ¬split c.range p * 2 ^ 56 ≤ (2 * c.value + 1) * 2 ^ 55 := by omega
    simp only [bool, wordBool, one, no, ite_false, Nat.add_sub_cancel_left] at good ⊢
    exact key _ _ good

theorem normalized (p : Nat) (hp : p < 256) (g : c.good)
    (full : Holds data c b) (enough : b.pos = data.size ∨ c.bit + 24 ≤ 8 * b.pos) :
    let (one, next) := bool data p c
    let (bit, last) := bufferedBool p b
    bit = one ∧ Records data next last ∧
      (last.pos < data.size ∨ next.bit ≤ 8 * data.size → Holds data next last) := by
  obtain ⟨sz, lo, hi, r, w⟩ := full
  have rn : 8 * b.pos - c.bit ≤ 55 := by omega
  have endPos : c.bit + (8 * b.pos - c.bit) = 8 * b.pos := by omega
  have ok := words data c p (8 * b.pos - c.bit) hp g rn
  dsimp only at ok
  rw [endPos] at ok
  have over : 8 * b.pos < (bool data p c).2.bit →
      Short data (bool data p c).2 ((bool data p c).2.bit - 8 * b.pos)
        (wordBool p c.range (word data c (8 * b.pos - c.bit))).2.2 := by
    intro far
    by_cases zero : c.bit = 8 * b.pos
    · rw [← zero, Nat.sub_self]
      exact no_more p hp g
    have last := last_bools data c p (8 * b.pos - c.bit) hp g (by omega) rn
    dsimp only at last
    rw [endPos] at last
    exact (last (Nat.le_of_lt far)).1
  have limits := Fast.advance data p c
  simp only [bufferedBool, r, w]
  generalize bool data p c = plain at ok limits over ⊢
  generalize wordBool p c.range (word data c (8 * b.pos - c.bit)) = actual at ok over ⊢
  obtain ⟨one, next⟩ := plain
  obtain ⟨bit, range, value⟩ := actual
  dsimp only at ok limits over ⊢
  obtain ⟨rfl, rfl, same⟩ := ok
  by_cases fits : next.bit ≤ 8 * b.pos
  · have holds : Holds data next ⟨b.pos, next.range, value⟩ := ⟨sz, fits, by dsimp; omega, rfl, same fits⟩
    exact ⟨rfl, Or.inl holds, fun _ => holds⟩
  exact ⟨rfl, Or.inr ⟨sz, rfl, next.bit - 8 * b.pos, by omega, by omega, by dsimp; omega,
    over (by omega)⟩, by omega⟩

theorem checked_decision : CheckedDecision := by
  intro d e p one b hp g recs read
  have inside : (coderOf d).bit ≤ 8 * d.data.size := by
    simp only [readBool, Decoder.complete, Plain.passed, decide_eq_true_eq] at read
    exact read.1
  obtain ⟨holds, enough⟩ := loaded g recs inside
  have present := left d.data (coderOf d) (8 * (fill d.data b).pos - (coderOf d).bit)
    (Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact holds.2.2.1))
  rw [← holds.2.2.2.2] at present
  have notMissing : ((fill d.data b).value <<< 8) % 2 ^ 64 ≠ 0 := by rw [Nat.shiftLeft_eq]; omega
  obtain ⟨same, good, bytes⟩ := bools d e p one hp g read
  have result := normalized p hp g holds enough
  rw [same] at result
  simp only [checked, beq_eq_false_iff_ne.mpr notMissing]
  generalize bufferedBool p (fill d.data b) = out at result ⊢
  obtain ⟨bit, last⟩ := out
  obtain ⟨rfl, recorded, follows⟩ := result
  exact ⟨last, rfl, good, bytes, by rw [bytes]; exact recorded, by rw [bytes]; exact follows⟩

/-- info: 'Kotsubu.Spec.Vp8.Places.Availability.checked_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checked_decision

end Kotsubu.Spec.Vp8.Places.Availability
