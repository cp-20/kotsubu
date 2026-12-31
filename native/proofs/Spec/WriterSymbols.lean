import Spec.WriterItems

/-! # The numbers of the colors in their new order

The colors of a table change their order, so that the differences are small. A byte of the image can have the numbers of several colors.
`parts_join` says that the C function sorted_symbol() gives a byte with the new number of each of them, and `counts` that count_items()
counts each item. -/

namespace Kotsubu.Spec.Writer.Followed

/-- The new numbers of the colors in the lowest i bits of a byte, each with b bits -/
def Joined (ranks : Nat → Nat) (b symbol i x : Nat) : Prop := ∀ j, x.testBit j = (decide (j < i) && (ranks (symbol / 2 ^ (b * (j / b)) % 2 ^ b)).testBit (j % b))

theorem Joined.next {ranks : Nat → Nat} {b symbol k x : Nat} (which : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (small : ∀ i < 2 ^ b, ranks i < 2 ^ b) (h : Joined ranks b symbol (b * k) x) :
    Joined ranks b symbol (b * (k + 1)) (x ||| ranks (symbol / 2 ^ (b * k) % 2 ^ b) <<< (b * k)) := by
  intro j
  have some : 0 < b := by omega
  have low := small (symbol / 2 ^ (b * k) % 2 ^ b) (Nat.mod_lt _ (Nat.two_pow_pos b))
  have next : b * (k + 1) = b * k + b := Nat.mul_succ b k
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, h j]
  by_cases a : j < b * k
  · rw [show decide (j ≥ b * k) = false from decide_eq_false (by omega), show decide (j < b * (k + 1)) = true from decide_eq_true (by omega), show decide (j < b * k) = true from decide_eq_true a, Bool.false_and, Bool.or_false]
  · rw [show decide (j < b * k) = false from decide_eq_false a, show decide (j ≥ b * k) = true from decide_eq_true (by omega), Bool.false_and, Bool.false_or, Bool.true_and]
    by_cases c : j < b * k + b
    · have part : j / b = k := by
        rw [show j = b * k + (j - b * k) by omega, Nat.mul_add_div some, Nat.div_eq_of_lt (show j - b * k < b by omega), Nat.add_zero]
      have place : j % b = j - b * k := by
        rw [show j = b * k + (j - b * k) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (show j - b * k < b by omega)]; omega
      rw [part, place, next, decide_eq_true c, Bool.true_and]
    · rw [next, decide_eq_false c, Bool.false_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) (by omega)))

/-- **Each part of the byte has the new number of its color.** -/
theorem parts_join {ranks : Nat → Nat} {b symbol x k : Nat} (which : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (small : ∀ i < 2 ^ b, ranks i < 2 ^ b) (h : Joined ranks b symbol 8 x) (inside : k < 8 / b) :
    x % 256 / 2 ^ (b * k) % 2 ^ b = ranks (symbol / 2 ^ (b * k) % 2 ^ b) := by
  have some : 0 < b := by omega
  have low := small (symbol / 2 ^ (b * k) % 2 ^ b) (Nat.mod_lt _ (Nat.two_pow_pos b))
  have room : b * k + b ≤ 8 := by
    have := Nat.mul_le_mul_left b (show k + 1 ≤ 8 / b from inside)
    rw [Nat.mul_succ] at this
    exact Nat.le_trans this (Nat.mul_div_le 8 b)
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, h]
  by_cases a : j < b
  · have part : (j + b * k) / b = k := by rw [Nat.add_comm, Nat.mul_add_div some, Nat.div_eq_of_lt a, Nat.add_zero]
    have place : (j + b * k) % b = j := by rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt a]
    rw [part, place, decide_eq_true a, show decide (j + b * k < 8) = true from decide_eq_true (by omega), Bool.true_and, Bool.true_and, Bool.true_and]
  · rw [decide_eq_false a, Bool.false_and]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- How many of the first n numbers are j -/
def timesOf (key : Nat → Nat) (n j : Nat) : Nat := sumTo (fun i => if key i = j then 1 else 0) n

theorem times_some {key : Nat → Nat} {n i : Nat} (h : i < n) : 1 ≤ timesOf key n (key i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    show 1 ≤ timesOf key n (key i) + (if key n = key i then 1 else 0)
    by_cases e : i = n
    · subst e; rw [if_pos rfl]; omega
    · have := ih (by omega); omega

/-- All numbers together are counted at most once for each item. -/
theorem times_sum (key : Nat → Nat) (n m : Nat) : sumTo (timesOf key n) m ≤ n := by
  have one : ∀ (x m : Nat), sumTo (fun j => if x = j then 1 else 0) m ≤ 1 ∧ (m ≤ x → sumTo (fun j => if x = j then 1 else 0) m = 0) := by
    intro x m
    induction m with
    | zero => exact ⟨Nat.zero_le _, fun _ => rfl⟩
    | succ m ih =>
      have next : sumTo (fun j => if x = j then 1 else 0) (m + 1) = sumTo (fun j => if x = j then 1 else 0) m + (if x = m then 1 else 0) := rfl
      rw [next]
      by_cases e : x = m
      · rw [if_pos e, ih.2 (by omega)]; exact ⟨by omega, fun h => by omega⟩
      · rw [if_neg e]; exact ⟨by have := ih.1; omega, fun h => by rw [ih.2 (by omega)]⟩
  have add : ∀ (f g : Nat → Nat) m, sumTo (fun j => f j + g j) m = sumTo f m + sumTo g m := by
    intro f g m
    induction m with
    | zero => rfl
    | succ m ih => show sumTo (fun j => f j + g j) m + (f m + g m) = sumTo f m + f m + (sumTo g m + g m); rw [ih]; omega
  induction n with
  | zero =>
    have : sumTo (timesOf key 0) m = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => show sumTo (timesOf key 0) m + 0 = 0; rw [ih]
    omega
  | succ n ih =>
    have : sumTo (timesOf key (n + 1)) m = sumTo (timesOf key n) m + sumTo (fun j => if key n = j then 1 else 0) m := add _ _ m
    have := (one (key n) m).1
    omega

/-- **sorted_symbol() joins the new numbers of all colors in a byte.** -/
theorem SortedSymbol.joined {a : SortedSymbol.State} {b fuel : Nat} (bits : a.bits = b) (which : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (small : ∀ i < 2 ^ b, a.ranks i < 2 ^ b) (low : a.symbol < 256) (enough : 8 ≤ fuel) :
    ∃ x, Joined a.ranks b a.symbol 8 x ∧ (SortedSymbol.run fuel a).result = x % 256 := by
  have run : SortedSymbol.run fuel a = { loop fuel SortedSymbol.more1 (SortedSymbol.step1 fuel) { a with x := 0, i := 0 } with result := (loop fuel SortedSymbol.more1 (SortedSymbol.step1 fuel) { a with x := 0, i := 0 }).x % 256 } :=
    if_neg (by rw [decide_eq_false (by omega)]; decide)
  have all := loop_keeps (more := SortedSymbol.more1) (step := SortedSymbol.step1 fuel)
    (fun s => (s.ranks = a.ranks ∧ s.symbol = a.symbol ∧ s.bits = a.bits) ∧ ∃ k : Nat, s.i = ((b * k : Nat) : Int) ∧ b * k ≤ 8 ∧ Joined a.ranks b a.symbol (b * k) s.x) (fun s => (8 - s.i).toNat) (by
    rintro s ⟨⟨r, y, t⟩, k, now, less, joined⟩ m
    simp only [SortedSymbol.more1, decide_eq_true_eq] at m
    have fits : b * k + b ≤ 8 := by rcases which with e | e | e | e <;> subst e <;> omega
    have mask : ((((1 : Int) * 2 ^ b) - 1) % 2 ^ 32).toNat = 2 ^ b - 1 := by rcases which with e | e | e | e <;> subst e <;> decide
    have rank := small (a.symbol / 2 ^ (b * k) % 2 ^ b) (Nat.mod_lt _ (Nat.two_pow_pos b))
    have x : (SortedSymbol.step1 fuel s).x = s.x ||| a.ranks (a.symbol / 2 ^ (b * k) % 2 ^ b) <<< (b * k) := by
      show s.x ||| ((((s.ranks ((s.symbol >>> s.i.toNat) &&& ((((1 : Int) * 2 ^ s.bits.toNat) - 1) % 2 ^ 32).toNat) : Nat) : Int) * 2 ^ s.i.toNat) % 2 ^ 32).toNat = _
      rw [r, y, t, bits, now, Int.toNat_natCast, Int.toNat_natCast, mask, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      generalize a.ranks (a.symbol / 2 ^ (b * k) % 2 ^ b) = R at rank ⊢
      have word : R * 2 ^ (b * k) < 2 ^ 32 := by
        have h1 : R * 2 ^ (b * k) < 2 ^ b * 2 ^ (b * k) := Nat.mul_lt_mul_of_pos_right rank (Nat.two_pow_pos _)
        rw [← Nat.pow_add] at h1
        exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
      have cast : (R : Int) * 2 ^ (b * k) = ((R * 2 ^ (b * k) : Nat) : Int) := by rw [Int.natCast_mul, Int.natCast_pow]; rfl
      rw [cast]
      generalize R * 2 ^ (b * k) = Z at word ⊢
      congr 1; omega
    have next : b * (k + 1) = b * k + b := Nat.mul_succ b k
    refine ⟨⟨⟨r, y, t⟩, k + 1, ?_, by omega, ?_⟩, ?_⟩
    · show s.i + s.bits = _
      rw [now, t, bits, next]; omega
    · rw [x]; exact joined.next which small
    · show (8 - (s.i + s.bits)).toNat < _
      rw [t, bits]; omega)
    fuel { a with x := 0, i := 0 } ⟨⟨rfl, rfl, rfl⟩, 0, rfl, Nat.zero_le _, fun j => by
      rw [show decide (j < b * 0) = false from decide_eq_false (by omega), Bool.false_and]; exact Nat.zero_testBit j⟩ (by show (8 - (0 : Int)).toNat ≤ _; omega)
  rw [run]
  generalize loop fuel SortedSymbol.more1 (SortedSymbol.step1 fuel) { a with x := 0, i := 0 } = s at all ⊢
  obtain ⟨⟨-, k, now, less, joined⟩, stop⟩ := all
  simp only [SortedSymbol.more1, decide_eq_false_iff_not] at stop
  rw [show b * k = 8 by omega] at joined
  exact ⟨s.x, joined, rfl⟩

/-! ## count_items() -/

namespace CountItems

/-- One more for this number -/
def bump (uses : Nat → Nat) (k : Nat) : Nat → Nat := fun j => if j = k then (uses k + 1) % 2 ^ 32 else uses j

theorem small_place {k : Nat} (h : k < 4096) : (Int.bmod ((k : Nat) : Int) (2 ^ 64)).toNat = k ∧ (Int.bmod ((k : Nat) : Int) (2 ^ 32)).toNat = k := by
  constructor
  · rw [Int.bmod_def]; split <;> omega
  · rw [Int.bmod_def]; split <;> omega

theorem bump_is {uses base key : Nat → Nat} {i n : Nat} (h : ∀ j, uses j = base j + timesOf key i j) (room : ∀ j < 4096, base j + n < 2 ^ 32) (low : i < n) (inside : key i < 4096) :
    ∀ j, bump uses (key i) j = base j + timesOf key (i + 1) j := by
  have most : ∀ i j, timesOf key i j ≤ i := by
    intro i j
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => show timesOf key i j + (if key i = j then 1 else 0) ≤ i + 1; split <;> omega
  intro j
  show (if j = key i then (uses (key i) + 1) % 2 ^ 32 else uses j) = base j + (timesOf key i j + (if key i = j then 1 else 0))
  by_cases e : j = key i
  · subst e
    rw [if_pos rfl, if_pos rfl, h]
    have := most i (key i); have := room (key i) inside; omega
  · rw [if_neg e, if_neg (Ne.symm e), h]; omega

theorem four_keys (g : Nat → Nat) (small : ∀ j < 4, g j < 2 ^ 16) : (partsOf 16 4 g >>> 3) &&& 4095 = g 0 / 8 % 4096 ∧ (partsOf 16 4 g >>> 19) &&& 4095 = g 1 / 8 % 4096 ∧
    (partsOf 16 4 g >>> 35) &&& 4095 = g 2 / 8 % 4096 ∧ (partsOf 16 4 g >>> 51) &&& 4095 = g 3 / 8 % 4096 := by
  have mask : ∀ y, y &&& 4095 = y % 4096 := fun y => Nat.and_two_pow_sub_one_eq_mod y 12
  have h0 := small 0 (by omega); have h1 := small 1 (by omega); have h2 := small 2 (by omega); have h3 := small 3 (by omega)
  simp only [mask, WriteItems.parts_is, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3]
  generalize g 0 = A at *; generalize g 1 = B at *; generalize g 2 = C at *; generalize g 3 = D at *
  simp only [Nat.reducePow] at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The place that an item counts at. Its number is used as a signed one. -/
def placeOf (k from' : Nat) : Nat := (Int.bmod (((k >>> from') &&& 4095 : Nat) : Int) (2 ^ 64)).toNat

/-- One of the four items in `k` -/
def one (from' : Nat) (s : State) : State :=
  { s with uses := fun «array index» => if «array index» = (Int.bmod ((((s.k >>> from') &&& 4095) : Nat) : Int) (2 ^ 64)).toNat then (((s.uses (Int.bmod ((((s.k >>> from') &&& 4095) : Nat) : Int) (2 ^ 64)).toNat) + 1) % 2 ^ 32) else s.uses «array index» }

theorem one_uses (from' : Nat) (s : State) : (one from' s).uses = bump s.uses (placeOf s.k from') := rfl

theorem one_same (from' : Nat) (s : State) : (one from' s).k = s.k ∧ (one from' s).i = s.i := ⟨rfl, rfl⟩

/-- The next four items -/
def loaded (s : State) : State :=
  let s := { s with k := unknown "count_items.k" }
  { s with k := partsOf 16 4 (fun «array index» => s.items (s.i + «array index»)) }

theorem step1_is (fuel : Nat) (s : State) : step1 fuel s =
    let s := one 51 (one 35 (one 19 (one 3 (loaded s))))
    { s with i := ((s.i + 4) % 2 ^ 32) } := rfl

theorem step1_uses (fuel : Nat) (s : State) : (step1 fuel s).uses = bump (bump (bump (bump s.uses (placeOf (partsOf 16 4 fun j => s.items (s.i + j)) 3)) (placeOf (partsOf 16 4 fun j => s.items (s.i + j)) 19))
    (placeOf (partsOf 16 4 fun j => s.items (s.i + j)) 35)) (placeOf (partsOf 16 4 fun j => s.items (s.i + j)) 51) := by
  rw [step1_is]
  have k : (loaded s).k = partsOf 16 4 fun j => s.items (s.i + j) := rfl
  have u : (loaded s).uses = s.uses := rfl
  simp only [one_uses, (one_same _ _).1, k, u]

theorem step1_i (fuel : Nat) (s : State) : (step1 fuel s).i = (s.i + 4) % 2 ^ 32 := by
  rw [step1_is]
  simp only [(one_same _ _).2]
  rfl

/-- **count_items() counts each item once.** -/
theorem counts {a : State} {fuel : Nat} (small : ∀ i < a.n, a.items i < 2 ^ 16) (room : ∀ j < 4096, a.uses j + a.n < 2 ^ 32) (few : a.n + 4 < 2 ^ 32) (enough : a.n ≤ fuel) :
    ∀ j, (run fuel a).uses j = a.uses j + timesOf (fun i => a.items i / 8 % 4096) a.n j := by
  have first := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => s.items = a.items ∧ s.n = a.n ∧ s.i ≤ a.n ∧ ∀ j, s.uses j = a.uses j + timesOf (fun i => a.items i / 8 % 4096) s.i j) (fun s => a.n - s.i) (by
    rintro s ⟨items, n, less, now⟩ m
    simp only [more1, decide_eq_true_eq, n] at m
    have fits : s.i + 4 ≤ a.n := by omega
    have uses := step1_uses fuel s
    obtain ⟨k0, k1, k2, k3⟩ := four_keys (fun j => s.items (s.i + j)) fun j hj => by show s.items (s.i + j) < _; rw [items]; exact small _ (by omega)
    have low : ∀ y, y % 4096 < 4096 := fun y => Nat.mod_lt _ (by decide)
    unfold placeOf at uses
    rw [k0, k1, k2, k3, (small_place (low _)).1, (small_place (low _)).1, (small_place (low _)).1, (small_place (low _)).1, items] at uses
    have b1 := bump_is now room (show s.i < a.n by omega) (Nat.mod_lt _ (by decide))
    have b2 := bump_is b1 room (show s.i + 1 < a.n by omega) (Nat.mod_lt _ (by decide))
    have b3 := bump_is b2 room (show s.i + 1 + 1 < a.n by omega) (Nat.mod_lt _ (by decide))
    have b4 := bump_is b3 room (show s.i + 1 + 1 + 1 < a.n by omega) (Nat.mod_lt _ (by decide))
    have step : (step1 fuel s).i = s.i + 4 := by rw [step1_i]; omega
    refine ⟨⟨items, n, by omega, fun j => ?_⟩, by omega⟩
    rw [step, uses]; exact b4 j)
    fuel { a with i := 0 } ⟨rfl, rfl, Nat.zero_le _, fun j => rfl⟩ (Nat.le_trans (Nat.sub_le _ _) enough)
  have last := loop_keeps (more := more2) (step := step2 fuel)
    (fun s => s.items = a.items ∧ s.n = a.n ∧ s.i ≤ a.n ∧ ∀ j, s.uses j = a.uses j + timesOf (fun i => a.items i / 8 % 4096) s.i j) (fun s => a.n - s.i) (by
    rintro s ⟨items, n, less, now⟩ m
    simp only [more2, decide_eq_true_eq, n] at m
    have uses : (step2 fuel s).uses = bump s.uses (Int.bmod (((((((s.items s.i : Nat) : Int) >>> 3) % 2 ^ 32).toNat &&& 4095 : Nat)) : Int) (2 ^ 32)).toNat := rfl
    have key : ((((s.items s.i : Nat) : Int) >>> 3) % 2 ^ 32).toNat &&& 4095 = a.items s.i / 8 % 4096 := by
      have h := small s.i m
      rw [show (4095 : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, items, Int.shiftRight_eq_div_pow]; omega
    rw [key, (small_place (Nat.mod_lt _ (by decide))).2] at uses
    have step : (step2 fuel s).i = s.i + 1 := by show (s.i + 1) % 2 ^ 32 = _; omega
    refine ⟨⟨items, n, by omega, fun j => ?_⟩, by omega⟩
    rw [step, uses]; exact bump_is now room m (Nat.mod_lt _ (by decide)) j)
    fuel _ first.1 (Nat.le_trans (Nat.sub_le _ _) enough)
  intro j
  show (loop fuel more2 (step2 fuel) (loop fuel more1 (step1 fuel) { a with i := 0 })).uses j = _
  generalize loop fuel more2 (step2 fuel) (loop fuel more1 (step1 fuel) { a with i := 0 }) = s at last ⊢
  obtain ⟨⟨-, n, less, now⟩, stop⟩ := last
  simp only [more2, decide_eq_false_iff_not, n] at stop
  rw [now j, show s.i = a.n by omega]

end CountItems

end Kotsubu.Spec.Writer.Followed
