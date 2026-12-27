import Spec.WriterWeighed

/-! # The code of a channel takes as many bits as the writer says

`WriteByteCode.run` is the C function write_byte_code() in native/vp8l-writer.c, with everything that it calls: the list of the
used symbols, their lengths, and the numbers of their codes. The result is the number of bits for all uses, with the lengths in
the table that the writer looks at for each pixel. A symbol without a code of its own takes no bits there, and has no uses. -/

namespace Kotsubu.Spec.Writer.Followed

namespace FindSymbols

/-- The list has all used symbols below m, in their order, with their uses. -/
structure Listed (uses symbols some : Nat → Nat) (n m : Nat) : Prop where
  inside : ∀ p < n, symbols p < m ∧ some p = uses (symbols p) ∧ uses (symbols p) ≠ 0
  order : ∀ p q, p < q → q < n → symbols p < symbols q
  all : ∀ v < m, uses v ≠ 0 → ∃ p < n, symbols p = v
  sum : ∀ long : Nat → Nat, sumTo (fun v => uses v * long v) m = sumTo (fun p => some p * long (symbols p)) n

theorem Listed.skip {uses symbols some : Nat → Nat} {n m k : Nat} (h : Listed uses symbols some n m) (le : m ≤ k)
    (none : ∀ v, m ≤ v → v < k → uses v = 0) : Listed uses symbols some n k := by
  induction k with
  | zero => have : m = 0 := by omega
            subst this; exact h
  | succ k ih =>
    by_cases e : m = k + 1
    · subst e; exact h
    · obtain ⟨inside, order, all, sum⟩ := ih (by omega) fun v hv hk => none v hv (by omega)
      have z := none k (by omega) (by omega)
      refine ⟨fun p hp => ⟨by have := (inside p hp).1; omega, (inside p hp).2⟩, order, fun v hv u => ?_, fun long => ?_⟩
      · by_cases q : v = k
        · subst q; exact absurd z u
        · exact all v (by omega) u
      · simp only [sumTo]; rw [sum, z]; omega

theorem Listed.add {uses symbols some : Nat → Nat} {n m : Nat} (h : Listed uses symbols some n m) (used : uses m ≠ 0) :
    Listed uses (fun j => if j = n then m else symbols j) (fun j => if j = n then uses m else some j) (n + 1) (m + 1) := by
  obtain ⟨inside, order, all, sum⟩ := h
  refine ⟨fun p hp => ?_, fun p q pq hq => ?_, fun v hv u => ?_, fun long => ?_⟩
  · by_cases e : p = n
    · simp only [e, ite_true]; exact ⟨by omega, trivial, used⟩
    · have := inside p (by omega)
      simp only [e, ite_false]; exact ⟨by omega, this.2⟩
  · by_cases e : q = n
    · have := (inside p (by omega)).1
      simp only [e, show p ≠ n by omega, ite_true, ite_false]; exact this
    · simp only [e, show p ≠ n by omega, ite_false]; exact order p q pq (by omega)
  · by_cases e : v = m
    · exact ⟨n, by omega, by simp only [ite_true, e]⟩
    · obtain ⟨p, hp, is⟩ := all v (by omega) u
      exact ⟨p, by omega, by simp only [show p ≠ n by omega, ite_false, is]⟩
  · simp only [sumTo, ite_true]
    rw [sum, sumTo_same (f := fun p => (if p = n then uses m else some p) * long (if p = n then m else symbols p)) (g := fun p => some p * long (symbols p))
      fun p hp => by simp only [show p ≠ n by omega, ite_false]]

theorem Listed.many {uses symbols some : Nat → Nat} {n m : Nat} (h : Listed uses symbols some n m) : n ≤ m := by
  have grow : ∀ p, p < n → p ≤ symbols p := by
    intro p
    induction p with
    | zero => intro _; exact Nat.zero_le _
    | succ p ih => intro hp; have := ih (by omega); have := h.order p (p + 1) (by omega) hp; omega
  rcases Nat.eq_zero_or_pos n with e | e
  · omega
  · have := grow (n - 1) (by omega); have := (h.inside (n - 1) (by omega)).1; omega

/-- The bits for the used ones of four symbols, from the one with number q on -/
def lanes (b0 b1 b2 b3 : Bool) (q : Nat) : Nat :=
  (if q ≤ 0 ∧ b0 then 1 else 0) + (if q ≤ 1 ∧ b1 then 2 else 0) + (if q ≤ 2 ∧ b2 then 4 else 0) + (if q ≤ 3 ∧ b3 then 8 else 0)

def lane (b0 b1 b2 b3 : Bool) : Nat → Bool
  | 0 => b0
  | 1 => b1
  | 2 => b2
  | _ => b3

theorem lanes_none : ∀ b0 b1 b2 b3 : Bool, ∀ q < 5, lanes b0 b1 b2 b3 q = 0 → ∀ k < 4, q ≤ k → lane b0 b1 b2 b3 k = false := by decide +kernel

theorem lanes_next : ∀ b0 b1 b2 b3 : Bool, ∀ q < 5, lanes b0 b1 b2 b3 q ≠ 0 → ∃ t < 4, q ≤ t ∧ lane b0 b1 b2 b3 t = true ∧
    (∀ k < t, q ≤ k → lane b0 b1 b2 b3 k = false) ∧ trailingZeros 32 (lanes b0 b1 b2 b3 q) = t ∧
    lanes b0 b1 b2 b3 q &&& ((lanes b0 b1 b2 b3 q + (2 ^ 32 - 1)) % 2 ^ 32) = lanes b0 b1 b2 b3 (t + 1) ∧
    lanes b0 b1 b2 b3 (t + 1) < lanes b0 b1 b2 b3 q := by decide +kernel

theorem lanes_small : ∀ b0 b1 b2 b3 : Bool, ∀ q < 5, lanes b0 b1 b2 b3 q < 16 := by decide +kernel

theorem lanes_mask (uses : Nat → Nat) : Four.mask (Four.differ uses fun _ => 0) =
    lanes (uses 0 != 0) (uses 1 != 0) (uses 2 != 0) (uses 3 != 0) 0 := by
  simp only [Four.mask, Four.differ, lanes]
  by_cases h0 : uses 0 = 0 <;> by_cases h1 : uses 1 = 0 <;> by_cases h2 : uses 2 = 0 <;> by_cases h3 : uses 3 = 0 <;> simp [h0, h1, h2, h3]

theorem listed {a : State} {size fuel : Nat} (is : a.size = size) (four : size % 4 = 0) (most : size ≤ 2048) (enough : 2000 ≤ fuel) :
    ∃ n : Nat, (run fuel a).result = n ∧ Listed a.uses (run fuel a).symbols (run fuel a).some n size := by
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => s.uses = a.uses ∧ s.size = size ∧ ∃ k n : Nat, s.i = k ∧ k % 4 = 0 ∧ k ≤ size ∧ s.n = n ∧ Listed a.uses s.symbols s.some n k)
    (fun s => (s.size - s.i).toNat / 4) (by
    rintro s ⟨su, ss, k, n, si, k4, ks, sn, list⟩ m
    simp only [more1, decide_eq_true_eq] at m
    have room : k + 4 ≤ size := by omega
    have start : Four.mask (Four.differ (fun «array index» => s.uses (s.i.toNat + «array index»)) fun _ => 0) =
        lanes (a.uses k != 0) (a.uses (k + 1) != 0) (a.uses (k + 2) != 0) (a.uses (k + 3) != 0) 0 := by
      rw [lanes_mask, su, si]; rfl
    generalize e0 : (a.uses k != 0) = b0 at start
    generalize e1 : (a.uses (k + 1) != 0) = b1 at start
    generalize e2 : (a.uses (k + 2) != 0) = b2 at start
    generalize e3 : (a.uses (k + 3) != 0) = b3 at start
    have one : ∀ t < 4, lane b0 b1 b2 b3 t = (a.uses (k + t) != 0) := by
      intro t ht
      rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
      · exact e0.symm
      · exact e1.symm
      · exact e2.symm
      · exact e3.symm
    have inner := loop_keeps (more := more2) (step := step2 fuel)
      (fun t => t.uses = a.uses ∧ t.size = size ∧ t.i = s.i ∧ ∃ q n : Nat, q < 5 ∧ t.hits = lanes b0 b1 b2 b3 q ∧ t.n = n ∧ Listed a.uses t.symbols t.some n (k + q))
      (fun t => t.hits) (by
      rintro t ⟨tu, ts, ti, q, n, q5, th, tn, list⟩ m
      simp only [more2, bne_iff_ne, ne_eq] at m
      obtain ⟨x, x4, qx, on, off, zeros, rest, less⟩ := lanes_next b0 b1 b2 b3 q q5 (by rw [← th]; exact m)
      have used : a.uses (k + x) ≠ 0 := by have := one x x4; rw [on] at this; simpa using this.symm
      have list' := (list.skip (k := k + x) (by omega) fun v hv hx => by
        have o := one (v - k) (by omega)
        rw [off (v - k) (by omega) (by omega), show k + (v - k) = v by omega] at o
        simpa using o.symm).add used
      have sym : t.i + (trailingZeros 32 t.hits : Int) = ((k + x : Nat) : Int) := by rw [ti, si, th, zeros]; omega
      have sym16 : (((k + x : Nat) : Int) % 2 ^ 16).toNat = k + x := by omega
      have at' : t.n.toNat = n := by omega
      refine ⟨⟨tu, ts, ti, x + 1, n + 1, by omega, ?_, ?_, ?_⟩, ?_⟩
      · show t.hits &&& ((t.hits + (2 ^ 32 - 1)) % 2 ^ 32) = _
        rw [th]; exact rest
      · show t.n + 1 = _
        omega
      · show Listed a.uses (fun «array index» => if «array index» = t.n.toNat then ((t.i + (trailingZeros 32 t.hits : Int)) % 2 ^ 16).toNat else t.symbols «array index»)
          (fun «array index» => if «array index» = t.n.toNat then t.uses (t.i + (trailingZeros 32 t.hits : Int)).toNat else t.some «array index») (n + 1) (k + (x + 1))
        rw [sym, sym16, at', tu, Int.toNat_natCast]; exact list'
      · show t.hits &&& ((t.hits + (2 ^ 32 - 1)) % 2 ^ 32) < t.hits
        rw [th, rest]; exact less) fuel
      { s with zero := fun _ => 0, hits := lanes b0 b1 b2 b3 0 }
      ⟨su, ss, rfl, 0, n, by omega, rfl, sn, list⟩ (by have := lanes_small b0 b1 b2 b3 0 (by omega); (try simp only); omega)
    simp only [step1, start]
    generalize loop fuel more2 (step2 fuel) _ = t at inner ⊢
    obtain ⟨⟨tu, ts, ti, q, n', q5, th, tn, list'⟩, stop⟩ := inner
    have none : lanes b0 b1 b2 b3 q = 0 := by simpa [more2, th] using stop
    refine ⟨⟨tu, ts, k + 4, n', by (try simp only); omega, by omega, room, tn, list'.skip (by omega) fun v hv hk => ?_⟩, by (try simp only); omega⟩
    have o := one (v - k) (by omega)
    rw [lanes_none b0 b1 b2 b3 q q5 none (v - k) (by omega) (by omega), show k + (v - k) = v by omega] at o
    simpa using o.symm) fuel
    { a with n := 0, i := 0 }
    ⟨rfl, is, 0, 0, rfl, rfl, Nat.zero_le _, rfl, ⟨fun p hp => by omega, fun p q _ hq => by omega, fun v hv => by omega, fun long => rfl⟩⟩ (by (try simp only); omega)
  simp only [run]
  generalize loop fuel more1 (step1 fuel) _ = d at all ⊢
  obtain ⟨⟨-, ds, k, n, di, -, ks, dn, list⟩, stop⟩ := all
  simp only [more1, decide_eq_false_iff_not] at stop
  have e : k = size := by omega
  subst e
  exact ⟨n, dn, list⟩

end FindSymbols

/-- The table has the length of a code from bit 16. -/
theorem ordered_length {x length : Nat} (h : length < 2 ^ 16) : ordered x length >>> 16 = length := by
  have low : ∀ w, ((((w &&& 3855) <<< 4) % 2 ^ 32) ||| ((w >>> 4) &&& 3855)) < 2 ^ 16 := by
    intro w
    have a : w &&& 3855 ≤ 3855 := Nat.and_le_right
    have b : (w >>> 4) &&& 3855 ≤ 3855 := Nat.and_le_right
    exact Nat.or_lt_two_pow (by rw [Nat.shiftLeft_eq]; omega) (by omega)
  have last : ∀ z, z < 2 ^ 16 → ((((z &&& 255) <<< 8) % 2 ^ 32) ||| (z >>> 8)) < 2 ^ 16 := by
    intro z hz
    have a : z &&& 255 ≤ 255 := Nat.and_le_right
    exact Nat.or_lt_two_pow (by rw [Nat.shiftLeft_eq]; omega) (by rw [Nat.shiftRight_eq_div_pow]; omega)
  have top : ∀ y, y < 2 ^ 16 → (y ||| ((length <<< 16) % 2 ^ 32)) >>> 16 = length := by
    intro y hy
    rw [Nat.shiftRight_or_distrib, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hy, Nat.zero_or, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  simp only [ordered]
  exact top _ (last _ (low _))

namespace NumberCodes

theorem low_length {x : Nat} (h : x ≤ 15) : ((Int.bmod ((((((x : Nat) : Int) % 2 ^ 32).toNat &&& ((15 : Int) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)) % 2 ^ 32).toNat = x := by
  have a : ((x : Int) % 2 ^ 32).toNat = x := by omega
  have b : x &&& ((15 : Int) % 2 ^ 32).toNat = x := (Nat.and_two_pow_sub_one_eq_mod x 4).trans (Nat.mod_eq_of_lt (by omega))
  rw [a, b, Int.bmod_def]
  split <;> omega

theorem low_symbol {x : Nat} (h : x < 256) : (Int.bmod ((((((x : Nat) : Int) % 2 ^ 32).toNat &&& (((256 : Int) - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)).toNat = x := by
  have a : ((x : Int) % 2 ^ 32).toNat = x := by omega
  have b : x &&& (((256 : Int) - 1) % 2 ^ 32).toNat = x := (Nat.and_two_pow_sub_one_eq_mod x 8).trans (Nat.mod_eq_of_lt (by omega))
  rw [a, b, Int.bmod_def]
  split <;> omega

/-- Each symbol of the list gets a code with its length, and the others keep theirs. -/
theorem numbered {a : State} {n fuel : Nat} (number : a.n = n) (limit : a.limit = 15) (size : a.size = 256) (many : n ≤ 256)
    (order : ∀ p q, p < q → q < n → a.symbols p < a.symbols q) (inside : ∀ p < n, a.symbols p < 256) (long : ∀ p < n, a.lengths p ≤ 15) (enough : 2000 ≤ fuel) :
    (∀ p < n, (run fuel a).codes (a.symbols p) >>> 16 = a.lengths p) ∧ ∀ v, (∀ p < n, a.symbols p ≠ v) → (run fuel a).codes v = a.codes v := by
  let Same := fun s : State => s.symbols = a.symbols ∧ s.lengths = a.lengths ∧ s.n = n ∧ s.limit = 15 ∧ s.size = 256
  have one := loop_keeps (more := more1) (step := step1 fuel) (fun s => Same s ∧ s.codes = a.codes ∧ 2 ≤ s.i) (fun s => (16 - s.i).toNat) (by
    rintro s ⟨⟨h1, h2, h3, h4, h5⟩, c, low⟩ m
    simp only [more1, decide_eq_true_eq] at m
    have up : (step1 fuel s).i = s.i + 1 := rfl
    exact ⟨⟨⟨h1, h2, h3, h4, h5⟩, c, by rw [up]; omega⟩, by rw [up]; omega⟩) fuel
    { a with next := fun _ => 0, i := 2 } ⟨⟨rfl, rfl, number, limit, size⟩, rfl, by (try simp only); omega⟩ (by (try simp only); omega)
  simp only [run]
  generalize loop fuel more1 (step1 fuel) _ = b at one ⊢
  obtain ⟨⟨same, c, -⟩, -⟩ := one
  have two := loop_keeps (more := more2) (step := step2 fuel)
    (fun s => Same s ∧ ∃ k : Nat, s.i = k ∧ k ≤ n ∧ (∀ p < k, s.codes (a.symbols p) >>> 16 = a.lengths p) ∧ ∀ v, (∀ p < k, a.symbols p ≠ v) → s.codes v = a.codes v)
    (fun s => (s.n - s.i).toNat) (by
    rintro s ⟨⟨h1, h2, h3, h4, h5⟩, k, now, low, done, others⟩ m
    simp only [more2, decide_eq_true_eq] at m
    have lt : k < n := by omega
    have at' : s.i.toNat = k := by omega
    have up : (step2 fuel s).i = s.i + 1 := rfl
    have new : (step2 fuel s).codes = fun v => if v = a.symbols k then ordered (s.next (a.lengths k)) (a.lengths k) else s.codes v := by
      funext v
      simp only [step2, h1, h2, h4, h5, at', low_length (long k lt), low_symbol (inside k lt)]
    refine ⟨⟨⟨h1, h2, h3, h4, h5⟩, k + 1, by rw [up]; omega, lt, fun p hp => ?_, fun v hv => ?_⟩, by rw [up]; show (s.n - (s.i + 1)).toNat < _; omega⟩
    · rw [new]
      by_cases e : p = k
      · subst e; simp only [ite_true]; exact ordered_length (by have := long p lt; omega)
      · have ne := order p k (by omega) lt
        simp only [show a.symbols p ≠ a.symbols k by omega, ite_false]; exact done p (by omega)
    · rw [new]
      simp only [show v ≠ a.symbols k from fun e => hv k (by omega) e.symm, ite_false]
      exact others v fun p hp => hv p (by omega)) fuel
    { b with i := 0 } ⟨same, 0, rfl, Nat.zero_le _, fun p hp => by omega, fun v _ => by (try simp only); rw [c]⟩ (by have := same.2.2.1; (try simp only); omega)
  generalize loop fuel more2 (step2 fuel) _ = d at two ⊢
  obtain ⟨⟨⟨-, -, h3, -, -⟩, k, now, low, done, others⟩, stop⟩ := two
  simp only [more2, decide_eq_false_iff_not] at stop
  have e : k = n := by omega
  subst e
  exact ⟨done, others⟩

end NumberCodes

end Kotsubu.Spec.Writer.Followed
