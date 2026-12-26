import Spec.Vp8ModeBuffer

/-! # One load for one VP8 small square

The probabilities of the format are never so small that a mode takes more than
17 bits, even if each of its decisions has the range that is the worst for it. -/

namespace Kotsubu.Spec.Vp8.Places

namespace Fast

/-- The most bits that a decision with this probability can take -/
def most (p : Nat) (one : Bool) : Nat :=
  moves (if one then 128 - split 128 p else split 128 p)

theorem moves_less {a b : Nat} (h : a ≤ b) (pos : 1 ≤ a) : moves b ≤ moves a := by
  have : a.log2 ≤ b.log2 := (Nat.le_log2 (by omega)).2 (Nat.le_trans (Nat.log2_self_le (by omega)) h)
  unfold moves
  omega

/-- A larger range makes both parts of the interval larger, or leaves them alone. -/
theorem parts_grow {r p : Nat} (h : 128 ≤ r) (hp : p < 256) :
    split 128 p ≤ split r p ∧ 128 - split 128 p ≤ r - split r p := by
  have less := split_less 128 p (by decide) hp
  have product : (r - 1) * p = 127 * p + (r - 128) * p := by
    rw [← Nat.add_mul, show 127 + (r - 128) = r - 1 by omega]
  have low : 127 * p / 256 ≤ (r - 1) * p / 256 := Nat.div_le_div_right (by omega)
  have high : (r - 1) * p / 256 ≤ 127 * p / 256 + (r - 128) := by
    have : (r - 1) * p ≤ 127 * p + 256 * (r - 128) := by
      rw [product, Nat.mul_comm 256]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    calc (r - 1) * p / 256 ≤ (127 * p + 256 * (r - 128)) / 256 := Nat.div_le_div_right this
      _ = _ := Nat.add_mul_div_left _ _ (by decide)
  simp only [split] at less ⊢
  omega

theorem takes (data : File) {p : Nat} {c : Coder} (hp : p < 256) (g : c.good) :
    (bool data p c).2.bit ≤ c.bit + most p (bool data p c).1 := by
  obtain ⟨low, _, _⟩ := g
  have less := split_less 128 p (by decide) hp
  have grow := parts_grow low hp
  simp only [bool, most, decide_eq_true_eq]
  split
  · exact Nat.add_le_add_left (moves_less grow.2 (by omega)) _
  · exact Nat.add_le_add_left (moves_less grow.1 less.1) _

/-- Question i takes at most `left` bits, and so do those behind each of its answers with the bits that are left then. -/
def fits (p : Array Nat) (i : Nat) (zero one : Nat → Bool) (left : Nat) : Bool :=
  ((most p[i]! false).ble left && zero (left - most p[i]! false)) &&
    ((most p[i]! true).ble left && one (left - most p[i]! true))

/-- Nothing follows behind a mode. -/
def mode (_ : Nat) : Bool := true

/-- The questions of `nextSmall` -/
def allFit (p : Array Nat) : Nat → Bool :=
  fits p 0 mode <| fits p 1 mode <| fits p 2 mode <|
    fits p 3 (fits p 4 mode (fits p 5 mode mode)) (fits p 6 mode (fits p 7 mode (fits p 8 mode mode)))

theorem table_fits : Sized 10 (Sized 10 fun p => allFit p 17 = true) kfBmodeProbs := by
  simp only [Sized]
  decide +kernel

theorem few {up side : Nat} (hu : up < 10) (hs : side < 10) : allFit (modeProbs up side) 17 = true := by
  have index : ∀ i, i < 10 → #[0, 1, 2, 3, 5, 6, 4, 7, 8, 9][i % 16]! < 10 := by decide
  have get {α : Type} {xs : Array α} [Inhabited α] {P : α → Prop} {i : Nat} (h : Sized 10 P xs) (hi : i < 10) : P xs[i]! := by
    have lt : i < xs.size := by rw [h.1]; exact hi
    rw [getElem!_pos xs i lt]
    exact h.2 _ (Array.mem_iff_getElem.mpr ⟨i, lt, rfl⟩)
  exact get (get table_fits (index up hu)) (index side hs)

variable {data : File} {pos last : Nat}

/-- Between two questions. `last` is where the bits of the mode end at the latest, and `rest` says which questions can follow. -/
structure Ready (data : File) (pos last : Nat) (rest : Nat → Bool) (c : Coder) (b : Buffer) : Prop where
  good : c.good
  holds : Holds data c b
  same : b.pos = pos
  room : last < 8 * pos
  bits : ∃ left, c.bit + left ≤ last ∧ rest left = true

theorem Ready.next {p : Array Nat} {i : Nat} {zero one : Nat → Bool} {c : Coder} {b : Buffer}
    (ok : Ready data pos last (fits p i zero one) c b) (hp : p[i]! < 256) :
    ∃ v after word, bool data p[i]! c = (v, after) ∧ bufferedBool p[i]! b = (v, word) ∧
      Ready data pos last (if v then one else zero) after word := by
  obtain ⟨g, h, same, room, left, bits, enough⟩ := ok
  simp only [fits, Bool.and_eq_true, Nat.ble_eq] at enough
  have few := takes data hp g
  have some : c.bit + 1 ≤ 8 * b.pos := by omega
  obtain ⟨v, after, word, ref, act, gn, _, _, there, _, holds, _⟩ := decision p[i]! hp g h some
  rw [ref] at few
  refine ⟨v, after, word, ref, act, ?_⟩
  cases v
  · obtain ⟨⟨less, rest⟩, _⟩ := enough
    simp only at few
    exact ⟨gn, holds (by omega), by omega, room, _, by omega, rest⟩
  · obtain ⟨_, less, rest⟩ := enough
    simp only at few
    exact ⟨gn, holds (by omega), by omega, room, _, by omega, rest⟩

/-- Both readers follow the same branch of the tree. -/
theorem tree {p : Array Nat} {c : Coder} {b : Buffer} (hp : ∀ i : Nat, p[i]! < 256) (ok : Ready data pos last (allFit p) c b) :
    ∃ v after word, nextSmall (bool data) (p[·]!) c = (v, after) ∧ nextSmall bufferedBool (p[·]!) b = (v, word) ∧
      Ready data pos last mode after word := by
  unfold allFit at ok
  unfold nextSmall
  dsimp only
  obtain ⟨v, a, w, ref, act, ok⟩ := ok.next (hp 0)
  rw [ref, act]
  cases v
  · exact ⟨_, _, _, rfl, rfl, ok⟩
  obtain ⟨v, a, w, ref, act, ok⟩ := Ready.next ok (hp 1)
  dsimp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [ref, act]
  cases v
  · exact ⟨_, _, _, rfl, rfl, ok⟩
  obtain ⟨v, a, w, ref, act, ok⟩ := Ready.next ok (hp 2)
  dsimp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [ref, act]
  cases v
  · exact ⟨_, _, _, rfl, rfl, ok⟩
  obtain ⟨v, a, w, ref, act, ok⟩ := Ready.next ok (hp 3)
  dsimp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [ref, act]
  cases v
  · obtain ⟨v, a, w, ref, act, ok⟩ := Ready.next ok (hp 4)
    dsimp only [Bool.not_false, ite_true]
    rw [ref, act]
    cases v
    · exact ⟨_, _, _, rfl, rfl, ok⟩
    obtain ⟨v, a, w, ref, act, ok⟩ := Ready.next ok (hp 5)
    dsimp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [ref, act]
    cases v <;> exact ⟨_, _, _, rfl, rfl, ok⟩
  · obtain ⟨v, a, w, ref, act, ok⟩ := Ready.next ok (hp 6)
    dsimp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [ref, act]
    cases v
    · exact ⟨_, _, _, rfl, rfl, ok⟩
    obtain ⟨v, a, w, ref, act, ok⟩ := Ready.next ok (hp 7)
    dsimp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [ref, act]
    cases v
    · exact ⟨_, _, _, rfl, rfl, ok⟩
    obtain ⟨v, a, w, ref, act, ok⟩ := Ready.next ok (hp 8)
    dsimp only [Bool.not_true, Bool.false_eq_true, ite_false]
    rw [ref, act]
    cases v <;> exact ⟨_, _, _, rfl, rfl, ok⟩

/-- One square with any probabilities that fit -/
theorem square {p : Array Nat} (hp : ∀ i : Nat, p[i]! < 256) (enough : allFit p 17 = true) {c : Coder} {b : Buffer}
    (g : c.good) (h : Holds data c b) (room : b.pos + 4 ≤ data.size) :
    let (v, next) := nextSmall (bool data) (p[·]!) c
    let (m, last) := nextSmall bufferedBool (p[·]!) (moreBits data b)
    m = v ∧ Holds data next last ∧ b.pos ≤ last.pos ∧ last.pos ≤ b.pos + 4 ∧ next.bit ≤ c.bit + 17 := by
  obtain ⟨holds, left, low, high⟩ := more g h room
  obtain ⟨v, after, word, ref, act, ok⟩ := tree hp
    (⟨g, holds, rfl, by omega, 17, Nat.le_refl _, enough⟩ : Ready data (moreBits data b).pos (c.bit + 17) _ c (moreBits data b))
  have same := ok.same
  obtain ⟨_, bits, _⟩ := ok.bits
  rw [ref, act]
  exact ⟨rfl, ok.holds, by omega, by omega, by omega⟩

end Fast

theorem fast_square : FastSquare := fun _ _ _ _ _ hu hs g h room =>
  Fast.square (Updates.entry (Small.row hu hs).2 (by decide)) (Fast.few hu hs) g h room

/-- info: 'Kotsubu.Spec.Vp8.Places.fast_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fast_square

end Kotsubu.Spec.Vp8.Places
