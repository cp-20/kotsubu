import Spec.WriterTableFile

/-! # What the search for copies says about any token

The search in native/vp8l-any.c records the token at item number `any_item`
and whether a token begins at `any_behind`. The two records are made at
the same place. Neither the search nor the output depends on those item
numbers or on the pixel and item chosen for checking a copy. In `Said`,
`there i` means that a token starts at i. The remaining fields describe
the token, as in TOKENS_SAY(), SAID() and WORD_KEPT() in vp8l-copies.c.

CBMC knows the distance of a code from native/proofs/memory/distances.h. native/test/distances.mjs compares that with `distanceOf`. -/

namespace Kotsubu.Spec.Writer.Followed

/-- What a run has noted for each item, with n items for `all` pixels. The names are those of the C code. -/
structure Said (item value : Nat → Nat) (w n all : Nat) (there : Nat → Prop) (first behind count distance code : Nat → Nat) : Prop where
  /-- The first token begins with the first pixel. -/
  start : there 0 ∧ first 0 = 0
  inside : ∀ i, there i → first i < behind i ∧ i + count i ≤ n
  /-- A new pixel has one item, the index. -/
  new : ∀ i, there i → distance i = 0 → behind i = first i + 1 ∧ count i = 1 ∧ item i = value (first i)
  /-- A copy has those of its length and its code, and each of its pixels is the same as the one so far in front of it. -/
  copy : ∀ i, there i → distance i ≠ 0 → behind i - first i ≤ 4096 ∧ (1 ≤ code i ∧ code i ≤ 2 ^ 20) ∧ Vp8l.distanceOf w (code i) = distance i ∧
    count i = countOf (behind i - first i) + countOf (code i) ∧
    (∀ k < count i, item (i + k) = if k < countOf (behind i - first i) then itemOf (behind i - first i) 256 k else itemOf (code i) 2072 (k - countOf (behind i - first i))) ∧
    ∀ p, first i ≤ p → p < behind i → distance i ≤ p ∧ value p = value (p - distance i)
  /-- The last token ends behind the last pixel, and otherwise the next one begins there. -/
  next : ∀ i, there i → if i + count i = n then behind i = all else there (i + count i) ∧ first (i + count i) = behind i

theorem Said.nonempty {item value : Nat → Nat} {w n all : Nat} {there : Nat → Prop}
    {first behind count distance code : Nat → Nat}
    (said : Said item value w n all there first behind count distance code)
    (i : Nat) (here : there i) : 0 < count i := by
  by_cases plain : distance i = 0
  · rw [(said.new i here plain).2.1]
    decide
  · obtain ⟨_, far, _, length, _⟩ := said.copy i here plain
    have within : code i - 1 < 2 ^ 20 := by omega
    have positive : countOf (code i - 1 + 1) = _ := count_is ⟨⟩ ⟨⟩ within
    rw [Nat.sub_add_cancel far.1] at positive
    omega

/-- Every recorded token reaches the end of the same rectangle.
    The number of items left strictly decreases along the chain. -/
theorem Said.bound {item value : Nat → Nat} {w n all : Nat} {there : Nat → Prop}
    {first behind count distance code : Nat → Nat}
    (said : Said item value w n all there first behind count distance code)
    (i : Nat) (here : there i) : behind i ≤ all := by
  have finish : ∀ left j, n - j ≤ left → there j → behind j ≤ all := by
    intro left
    induction left with
    | zero =>
      intro j few token
      have := said.nonempty j token
      have := (said.inside j token).2
      omega
    | succ left ih =>
      intro j few token
      have more := said.nonempty j token
      have following := said.next j token
      split at following
      · exact Nat.le_of_eq following
      · obtain ⟨later, start⟩ := following
        have := ih _ (by omega) later
        have := (said.inside _ later).1
        omega
  exact finish n i (by omega) here

/-- **What is said about any token is enough**: the items stand for all pixels. -/
theorem Said.goes {item value : Nat → Nat} {w n all : Nat} {there : Nat → Prop} {first behind count distance code : Nat → Nat} (said : Said item value w n all there first behind count distance code)
    (some : 0 < n) (small : ∀ p < all, value p < 256) : Goes item value w n all := by
  refine goes_of_steps (start := there) (pixel := first) some said.start fun i _ is => ⟨i + count i, behind i, ?_, ?_⟩
  · have more := (said.inside i is).1
    by_cases z : distance i = 0
    · obtain ⟨one, few, same⟩ := said.new i is z
      exact Or.inl ⟨same, small _ (Nat.lt_of_lt_of_le more (said.bound i is)), by rw [few], one⟩
    · obtain ⟨long, far, far', many, items, pixels⟩ := said.copy i is z
      refine Or.inr ⟨behind i - first i, code i, ⟨by omega, long⟩, far, fun k hk => ?_, fun k hk => ?_, ?_, fun k hk => ?_, by omega, by omega⟩
      · rw [items k (by omega), ite_eq_left hk]
      · rw [Nat.add_assoc, items _ (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]
      · rw [far']; exact (pixels (first i) (Nat.le_refl _) more).1
      · rw [far']; exact (pixels (first i + k) (by omega) (by omega)).2
  · have next := said.next i is
    have fits := (said.inside i is).2
    by_cases last : i + count i = n
    · rw [ite_eq_left last] at next; exact Or.inl ⟨last, next⟩
    · rw [ite_eq_right last] at next; exact Or.inr ⟨by omega, next.1, next.2⟩

/-! ## The counts

For a fixed symbol, `after k` counts its occurrences in the first k
items. The C proof of count_items checks the increment and the transfer
of the last count to the frequency table. A packed word is compared
through the same twelve-bit mask as the four-at-a-time loop. -/

theorem counted_symbol {word k : Nat} (encoded : word = 8 * k) (kind : Kind k) :
    ((word >>> 3) &&& 4095) = k := by
  have low : k < 2 ^ 12 := by rcases kind with h | h | h <;> omega
  rw [encoded, Nat.shiftRight_eq_div_pow, show (4095 : Nat) = 2 ^ 12 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mul_div_cancel_left _ (by decide : 0 < 8), Nat.mod_eq_of_lt low]

/-- **So each number is counted as often as it is there.** -/
theorem counted_all {item uses : Nat → Nat} {after : Nat → Nat → Nat} {n : Nat} (fits : n < 2 ^ 32)
    (none : ∀ s < 4096, after 0 s = 0)
    (one : ∀ s < 4096, ∀ k < n, after (k + 1) s = (after k s + if item k = s then 1 else 0) % 2 ^ 32)
    (last : ∀ s < 4096, uses s = after n s) : ∀ s < 4096, uses s = timesOf item n s := by
  intro s small
  rw [last s small]
  have go : ∀ k ≤ n, after k s = timesOf item k s ∧ after k s ≤ k := by
    intro k
    induction k with
    | zero => intro _; rw [none s small]; exact ⟨rfl, Nat.le_refl _⟩
    | succ k ih =>
      intro h
      obtain ⟨same, low⟩ := ih (by omega)
      rw [one s small k (by omega), Nat.mod_eq_of_lt (by split <;> omega)]
      constructor
      · rw [same]; rfl
      · split <;> omega
  exact (go n (Nat.le_refl _)).1

end Kotsubu.Spec.Writer.Followed
