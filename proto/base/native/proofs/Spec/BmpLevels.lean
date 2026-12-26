import Spec.BmpPlaces

/-! # The nearest of 256 levels for a bitmap field -/

namespace Kotsubu.Spec.Bmp.Places

theorem rounded {v m : Nat} (pos : 0 < m) (fits : v ≤ m) :
    nearest ((v : Rat) * 255 / m) = ((v * 255 + m / 2) / m).toUInt8 := by
  let q := (v * 255 + m / 2) / m
  have low : q * m ≤ v * 255 + m / 2 := Nat.div_mul_le_self ..
  have high : v * 255 + m / 2 < (q + 1) * m := by
    rw [Nat.mul_comm (q + 1)]
    exact Nat.lt_mul_div_succ _ pos
  have a := Rat.natCast_le_natCast.mpr (show 2 * (q * m) ≤ 2 * (v * 255) + m by omega)
  have b := Rat.natCast_lt_natCast.mpr (show 2 * (v * 255) + m < 2 * ((q + 1) * m) by omega)
  simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] at a b
  have positive := Rat.natCast_pos.mpr pos
  have product := Rat.div_mul_cancel (a := (v : Rat) * 255) (b := (m : Rat)) (by grind)
  have v0 := Rat.natCast_nonneg (a := v)
  have vm := Rat.natCast_le_natCast.mpr fits
  have lo : 0 ≤ (v : Rat) * 255 / m := Rat.le_of_mul_le_mul_right (by grind) positive
  have hi : (v : Rat) * 255 / m ≤ 255 := Rat.le_of_mul_le_mul_right (by grind) positive
  have left : (q : Int) ≤ ((v : Rat) * 255 / m + 1 / 2).floor := by
    rw [Rat.le_floor_iff, Rat.intCast_natCast]
    exact Rat.le_of_mul_le_mul_right (by grind) positive
  have right : ((v : Rat) * 255 / m + 1 / 2).floor < (q : Int) + 1 := by
    rw [Rat.floor_lt_iff, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one]
    exact Rat.lt_of_mul_lt_mul_right (by grind) (Rat.le_of_lt positive)
  have eq : ((v : Rat) * 255 / m + 1 / 2).floor = (q : Int) := by omega
  have inside : clamp 0 255 ((v : Rat) * 255 / m) = (v : Rat) * 255 / m := by
    rw [clamp, Rat.max_def, Rat.min_def]
    grind
  rw [nearest, inside, eq, Int.toNat_natCast]

theorem nearest_byte (b : UInt8) : nearest b.toNat = b := by
  have fits := UInt8.toNat_lt b
  have h := rounded (v := b.toNat) (m := 255) (by decide) (by omega)
  rw [Rat.natCast_ofNat, Rat.mul_div_cancel (by decide),
    show (b.toNat * 255 + 255 / 2) / 255 = b.toNat by omega] at h
  exact h.trans UInt8.ofNat_toNat

theorem transparent : nearest 0 = 0 := nearest_byte 0
theorem full : nearest 255 = 255 := nearest_byte 255

theorem field_level (c : Channel) (v : Nat) (bits : 0 < c.bits) :
    level c v = nearest (c.value v) := by
  have one := Nat.one_lt_two_pow (Nat.ne_of_gt bits)
  have inside := Nat.mod_lt (v / 2 ^ c.low) (show 0 < 2 ^ c.bits by omega)
  unfold level Channel.value
  rw [ite_eq_right (Nat.ne_of_gt bits), rounded (by omega) (by omega)]

theorem faded (r g b a : Rat) :
    Color.same ⟨nearest r, nearest g, nearest b, nearest a⟩ ((Light.solid r g b).fade a).color := by
  have alpha : 255 * a / 255 = a := by rw [Rat.mul_comm, Rat.mul_div_cancel (by decide)]
  simp only [Light.color, Light.solid, Light.fade, alpha, Color.same, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  by_cases h : a = 0
  · exact .inr ⟨by rw [h, transparent], by rw [h, transparent]⟩
  · have undo (c : Rat) : c * a / 255 * 255 / a = c := by
      rw [Rat.div_mul_cancel (by decide), Rat.mul_div_cancel h]
    exact .inl (by rw [undo, undo, undo])

theorem channels (r g b a : Channel) (v : Nat) (hr : 0 < r.bits) (hg : 0 < g.bits) (hb : 0 < b.bits) :
    Color.same ⟨level r v, level g v, level b v, level a v⟩ ((Colors.channels r g b a).light v).color := by
  have alpha : level a v = nearest (if a.bits = 0 then 255 else a.value v) := by
    by_cases h : a.bits = 0
    · rw [ite_eq_left h, level, ite_eq_left h, full]
    · rw [ite_eq_right h, field_level a v (by omega)]
  rw [field_level r v hr, field_level g v hg, field_level b v hb, alpha]
  exact faded ..

theorem solid (r g b : UInt8) : (Light.solid r.toNat g.toNat b.toNat).color = ⟨r, g, b, 255⟩ := by
  simp only [Light.solid, Light.color, Rat.mul_div_cancel (by decide : (255 : Rat) ≠ 0), nearest_byte, full]

/- ---- The two shifts in level() ---- -/

/-- Repeating the bits multiplies both the value and its maximum by k. -/
theorem copies (v m k : Nat) (hm : 0 < m) (hk : 0 < k) :
    (v * (255 * k) + m * k / 2) / (m * k) = (v * 255 + m / 2) / m := by
  let q := (v * 255 + m / 2) / m
  have low : q * m ≤ v * 255 + m / 2 := Nat.div_mul_le_self ..
  have high : v * 255 + m / 2 < (q + 1) * m := by
    rw [Nat.mul_comm (q + 1)]
    exact Nat.lt_mul_div_succ _ hm
  have a := Nat.mul_le_mul_right k (show 2 * (q * m) ≤ 2 * (v * 255) + m by omega)
  have b := Nat.mul_lt_mul_of_pos_right (show 2 * (v * 255) + m < 2 * ((q + 1) * m) by omega) hk
  simp only [Nat.add_mul _ m, Nat.mul_assoc] at a b
  exact Nat.div_eq_of_lt_le (k := q) (by omega) (by omega)

/-- For this range the quotient by m is at most m, so the quotient by
    m + 1 is either the same or one less. Adding it and 1 compensates
    exactly for dividing by the power of two instead of m. -/
theorem shifts (n m : Nat) (hm : 255 ≤ m) (hn : n ≤ 255 * m + m / 2) :
    (n + n / (m + 1) + 1) / (m + 1) = n / m := by
  let q := n / m
  let t := n / (m + 1)
  have qsmall : q < 256 := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by omega)
  have low : q * m ≤ n := Nat.div_mul_le_self ..
  have high : n < (q + 1) * m := by
    rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ _ (by omega)
  have small : t ≤ q := Nat.div_le_div_left (by omega) (by omega)
  have large : q ≤ t + 1 := by
    have lower : n < (m + 1) * (t + 1) := Nat.lt_mul_div_succ _ (by omega)
    rw [Nat.mul_comm (m + 1), Nat.mul_add, Nat.mul_one] at lower
    by_cases less : t + 1 < q
    · have more := Nat.mul_le_mul_right m less
      rw [Nat.succ_mul] at more
      omega
    · omega
  apply Nat.div_eq_of_lt_le (k := q)
  · rw [Nat.mul_add, Nat.mul_one]; omega
  · rw [Nat.mul_add (q + 1), Nat.mul_one]; omega

/-- The total field width and multiplier computed by read_field. -/
def expand : Nat → Nat × Nat
  | 0 => (8, 0)
  | 1 => (8, 255)
  | 2 => (8, 85)
  | 3 => (12, 585)
  | 4 => (8, 17)
  | 5 => (10, 33)
  | 6 => (12, 65)
  | 7 => (14, 129)
  | n => (n, 1)

theorem expanded (bits : Nat) (pos : 0 < bits) :
    255 ≤ 2 ^ (expand bits).1 - 1 ∧ 0 < (expand bits).2 ∧
      2 ^ (expand bits).1 - 1 = (2 ^ bits - 1) * (expand bits).2 := by
  match bits with
  | 0 => omega
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
  | n + 8 =>
    have enough := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8 ≤ n + 8 by omega)
    change 255 ≤ 2 ^ (n + 8) - 1 ∧ 0 < 1 ∧ 2 ^ (n + 8) - 1 = (2 ^ (n + 8) - 1) * 1
    omega

/-- The formula in the C reader, including the special field for opaque alpha. -/
def shifted (c : Channel) (v : Nat) : Nat :=
  let (bits, k) := expand c.bits
  let add := if c.bits = 0 then 255 * 255 else (2 ^ bits - 1) / 2
  let n := (v / 2 ^ c.low % 2 ^ c.bits) * (255 * k) + add
  (n + n / 2 ^ bits + 1) / 2 ^ bits

theorem shifted_level (c : Channel) (v : Nat) :
    shifted c v = (level c v).toNat := by
  by_cases zero : c.bits = 0
  · simp [shifted, level, zero, expand]
  have hm := Nat.one_lt_two_pow zero
  have fits := Nat.mod_lt (v / 2 ^ c.low) (show 0 < 2 ^ c.bits by omega)
  let a := v / 2 ^ c.low % 2 ^ c.bits
  let m := 2 ^ c.bits - 1
  let width := (expand c.bits).1
  let k := (expand c.bits).2
  obtain ⟨large, pos, product⟩ := expanded c.bits (by omega)
  have ha : a ≤ m := by omega
  change 2 ^ width - 1 = m * k at product
  change 255 ≤ 2 ^ width - 1 at large
  have toPower : m * k + 1 = 2 ^ width := by omega
  have small : (a * 255 + m / 2) / m < 256 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by omega)
  have bound : a * (255 * k) ≤ 255 * (m * k) := by
    rw [← Nat.mul_assoc, Nat.mul_comm a, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)
  simp only [shifted, level, zero, ite_false]
  change (a * (255 * k) + (2 ^ width - 1) / 2 +
    (a * (255 * k) + (2 ^ width - 1) / 2) / 2 ^ width + 1) / 2 ^ width =
    ((a * 255 + m / 2) / m) % 256
  rw [product, ← toPower, shifts _ _ (by omega) (by omega), copies _ _ _ (by omega) pos, Nat.mod_eq_of_lt small]

end Kotsubu.Spec.Bmp.Places
