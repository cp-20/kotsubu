import Spec.BmpHeader

/-! # The bytes of an uncompressed bitmap row -/

namespace Kotsubu.Spec.Bmp.Places

open ReadFacts

theorem place {w h x y : Nat} (hx : x < w) (hy : y < h) : y * w + x < w * h := by
  have enough := Nat.mul_le_mul_right w hy
  rw [Nat.succ_mul] at enough
  rw [Nat.mul_comm w h]
  omega

/-- File offset and signed destination offset before each call to read_row.
    Only a call advances these two numbers in the proof of the C loop. -/
def walk (w h start stride : Nat) (down : Bool) : Nat → Nat × Int
  | 0 => (start, if down then 0 else (w : Int) * h - w)
  | i + 1 =>
    let (pos, line) := walk w h start stride down i
    (pos + stride, line + (if down then (w : Int) else -(w : Int)))

theorem walk_row (w h start stride : Nat) (down : Bool) (i : Nat) :
    walk w h start stride down i = (start + i * stride,
      (if down then (i : Int) else (h : Int) - 1 - i) * w) := by
  induction i with
  | zero => cases down <;> simp [walk, Int.mul_sub, Int.mul_comm]
  | succ i ih =>
    cases down <;> simp [walk, ih, Nat.succ_mul, Nat.add_assoc, Int.add_mul, Int.sub_mul] <;> omega

theorem walk_at (w h start stride : Nat) (down : Bool) {y : Nat} (hy : y < h) :
    let i := if down then y else h - 1 - y
    i < h ∧ walk w h start stride down i = (start + i * stride, (y : Int) * w) := by
  dsimp
  rw [walk_row]
  cases down <;> simp [hy]
  exact ⟨by omega, congrArg (· * (w : Int)) (by omega)⟩

theorem walk_end (w h start stride : Nat) (down : Bool) :
    (walk w h start stride down h).2 = (if down then (w : Int) * h else -(w : Int)) := by
  rw [walk_row]
  cases down <;> simp [Int.mul_comm] <;> omega

theorem grid_at [Inhabited α] {w h x y : Nat} (g : Nat → Nat → α) (hx : x < w) (hy : y < h) :
    (Grid.make w h g).at x y = g x y := by
  simp only [Grid.at, Grid.get?, Grid.make, Array.getElem?_ofFn, hx, hy, and_self, place hx hy, ↓reduceIte]
  rw [Nat.mul_comm y, Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt hx, Nat.add_zero, dite_eq_left trivial, Option.getD_some]

/-- A little-endian word agrees with taking the highest byte first and
    successively making room for a lower one. -/
theorem folded (f : File) (i n : Nat) (inside : i + n ≤ f.size) :
    little f i n = .ok ((List.range n).foldr (fun k higher => (f.get! (i + k)).toNat + 256 * higher) 0) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have here : byte f i = .ok (f.get! i).toNat := by
      have hi : i < f.size := by omega
      simp [byte, hi, get_at hi]
    rw [little, here, List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    simp only [Bind.bind, Except.bind, ih (i + 1) (by omega), Nat.add_zero]
    have eq (j : Nat) : i + 1 + j = i + j.succ := by omega
    simp only [eq]
    rfl

theorem value_number {f : File} {i bits x w : Nat}
    (depth : bits ≤ 8 ∨ bits = 16 ∨ bits = 24 ∨ bits = 32)
    (hx : x < w) (size : i + (w * bits + 7) / 8 ≤ f.size) :
    value f i bits x = number f i bits x := by
  by_cases small : bits ≤ 8
  · simp only [value, number, small, ite_true]
  have bytes : i + x * (bits / 8) + bits / 8 ≤ f.size := by
    rcases depth with _ | rfl | rfl | rfl <;> omega
  simp only [value, number, small, ite_false, word, folded _ _ _ bytes, Except.toOption, Option.getD_some,
    Nat.add_assoc]

def RightPixel (f : File) (h : Header) (g : Grid Light) (x y : Nat) : Prop :=
  ∃ c, pixel f h x y = some c ∧ c.same (g.at x y).color

theorem rows {f : File} {h : Header} {colors : Colors} {g : Grid Light}
    (k : Known f h) (same : SameColors f h colors) (plain : ¬(h.compression = 1 || h.compression = 2) = true)
    (ok : h.rows f colors = .ok g) (x y : Nat) (hx : x < h.w) (hy : y < h.h) :
    RightPixel f h g x y := by
  simp only [Header.rows, rule_ok, decide_eq_true_eq, pure_ok] at ok
  obtain ⟨fits, rfl⟩ := ok
  let stride := (h.w * h.bits + 31) / 32 * 4
  let line := if h.down then y else h.h - 1 - y
  have sameStride : ((h.w * h.bits + 7) / 8 + 3) / 4 * 4 = stride := by unfold stride; omega
  have before : line ≤ h.h - 1 := by unfold line; split <;> omega
  have space := Nat.mul_le_mul_left stride before
  have enough : h.start + stride * line + (h.w * h.bits + 7) / 8 ≤ f.size := by
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left space _) _) fits
  simp only [RightPixel, pixel, plain, row, sameStride]
  rw [Nat.mul_comm _ stride, grid_at _ hx hy]
  change ∃ c, (if h.start + stride * line + _ ≤ f.size then _ else _) = some c ∧ _
  rw [ite_eq_left enough, value_number (depths k).1 hx enough]
  exact ⟨_, rfl, same.2 _⟩

end Kotsubu.Spec.Bmp.Places
