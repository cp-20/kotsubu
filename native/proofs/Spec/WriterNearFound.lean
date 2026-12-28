import Spec.WriterNearWhole

/-! # What parse_pixels() finds is what the tokens have to say

CBMC proves a fact about any token of parse_pixels() in native/vp8l.c, see `SPOT_SAYS` there: it is the index of one new pixel, or it stands
for some pixels that are the same as those above them or on their left. `Found` says that about all tokens. Here is that each pixel gets an
index with its color then, and that the tokens stand for these indices. -/

namespace Kotsubu.Spec.Writer.Followed

/-- The token of a copy, as parse() makes it: the prefix of the length, how many bits follow the codeword, and these -/
def copyToken (length : Nat) (left : Bool) : Nat :=
  ((256 + prefixOf (length - 1)) ||| ((followBits (length - 1) + 1) <<< 9)) ||| ((restBits (length - 1) ||| left.toNat <<< followBits (length - 1)) <<< 13)

theorem copyToken_says {length : Nat} (long : 3 ≤ length ∧ length ≤ 4096) (left : Bool) : TokenSays (copyToken length left) length left := by
  refine ⟨fun no => absurd no (by omega), fun _ => ?_⟩
  obtain ⟨-, low, high⟩ := highest (y := length - 1) (by omega) (by omega)
  have few : followBits (length - 1) ≤ 10 := by
    by_cases h : followBits (length - 1) ≤ 10
    · exact h
    · have : 2 ^ 11 ≤ 2 ^ followBits (length - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have small := prefix_length (y := length - 1) (by omega)
  unfold copyToken symbolOf moreOf valueOf
  rw [WriteItems.low_or (show 256 + prefixOf (length - 1) < 2 ^ 9 by omega), WriteItems.low_or (show (followBits (length - 1) + 1) * 2 ^ 9 + (256 + prefixOf (length - 1)) < 2 ^ 13 by omega)]
  generalize restBits (length - 1) ||| left.toNat <<< followBits (length - 1) = C
  generalize followBits (length - 1) = B at few ⊢
  generalize prefixOf (length - 1) = A at small ⊢
  rw [show (511 : Nat) = 2 ^ 9 - 1 from rfl, show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact ⟨by omega, by omega, by omega⟩

/-- A small token has no other bits than its symbol. -/
theorem small_says {token : Nat} (small : token < 256) (left : Bool) : TokenSays token 0 left := by
  refine ⟨fun _ => ?_, fun no => absurd no (by omega)⟩
  unfold symbolOf moreOf valueOf
  rw [show (511 : Nat) = 2 ^ 9 - 1 from rfl, show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  exact ⟨by omega, by omega, by omega⟩

/-- Token t begins with pixel `first t`, and the next one with pixel `first (t + 1)`. It is an index with the color of its pixel, or a copy. -/
structure Found (tokens first colors pixel : Nat → Nat) (w count n : Nat) : Prop where
  start : first 0 = 0
  stop : first count = n
  each : ∀ t < count, (first (t + 1) = first t + 1 ∧ tokens t < 256 ∧ colors (tokens t) = pixel (first t)) ∨
    ∃ length left, first (t + 1) = first t + length ∧ (3 ≤ length ∧ length ≤ 4096) ∧ tokens t = copyToken length left ∧
      ∀ k < length, (if left then 1 else w) ≤ first t + k ∧ pixel (first t + k) = pixel (first t + k - if left then 1 else w)

/-- The index of a pixel: that of its token, or that of the pixel which it is a copy of -/
def follow (back index : Nat → Nat) : Nat → Nat → Nat
  | 0, j => index j
  | fuel + 1, j => if back j = 0 then index j else follow back index fuel (j - back j)

theorem follow_more {back index : Nat → Nat} (inside : ∀ j, back j ≤ j) : ∀ fuel j, j ≤ fuel → follow back index fuel j = follow back index (fuel + 1) j := by
  intro fuel
  induction fuel with
  | zero =>
    intro j h
    have := inside j
    show index j = if back j = 0 then index j else _
    rw [if_pos (by omega)]
  | succ fuel ih =>
    intro j h
    show (if back j = 0 then index j else follow back index fuel (j - back j)) = if back j = 0 then index j else follow back index (fuel + 1) (j - back j)
    by_cases z : back j = 0
    · rw [if_pos z, if_pos z]
    · rw [if_neg z, if_neg z]; exact ih _ (by omega)

theorem follow_enough {back index : Nat → Nat} (inside : ∀ j, back j ≤ j) (j : Nat) : ∀ d, follow back index (j + d) j = follow back index j j := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih => rw [← ih]; exact (follow_more inside (j + d) j (by omega)).symm

theorem follow_copy {back index : Nat → Nat} (inside : ∀ j, back j ≤ j) {j : Nat} (copy : back j ≠ 0) : follow back index j j = follow back index (j - back j) (j - back j) := by
  have := inside j
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  show (if back (i + 1) = 0 then index (i + 1) else follow back index i (i + 1 - back (i + 1))) = _
  rw [if_neg copy, show i = i + 1 - back (i + 1) + (back (i + 1) - 1) by omega]
  rw [show i + 1 - back (i + 1) + (back (i + 1) - 1) + 1 - back (i + 1 - back (i + 1) + (back (i + 1) - 1) + 1) = i + 1 - back (i + 1) by rw [show i + 1 - back (i + 1) + (back (i + 1) - 1) + 1 = i + 1 by omega]]
  exact follow_enough inside _ _

section
variable {tokens first colors pixel : Nat → Nat} {w count n : Nat}

theorem Found.grows (found : Found tokens first colors pixel w count n) {t : Nat} (h : t < count) : first t < first (t + 1) := by
  rcases found.each t h with ⟨next, -⟩ | ⟨length, left, next, long, -⟩ <;> omega

theorem Found.up (found : Found tokens first colors pixel w count n) {s t : Nat} (h : s ≤ t) (few : t ≤ count) : first s ≤ first t := by
  induction t with
  | zero => have : s = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ t ih =>
    by_cases e : s = t + 1
    · subst e; exact Nat.le_refl _
    · have := ih (by omega) (by omega); have := found.grows (show t < count by omega); omega

/-- Each pixel has a token. -/
theorem Found.has (found : Found tokens first colors pixel w count n) {j : Nat} : ∀ t ≤ count, j < first t → ∃ s < t, first s ≤ j ∧ j < first (s + 1) := by
  intro t
  induction t with
  | zero => intro _ h; rw [found.start] at h; omega
  | succ t ih =>
    intro few h
    by_cases before : j < first t
    · obtain ⟨s, h1, h2⟩ := ih (by omega) before; exact ⟨s, by omega, h2⟩
    · exact ⟨t, by omega, by omega, h⟩

theorem Found.one (found : Found tokens first colors pixel w count n) {s t j : Nat} (hs : s < count) (ht : t < count) (h1 : first s ≤ j ∧ j < first (s + 1)) (h2 : first t ≤ j ∧ j < first (t + 1)) : s = t := by
  by_cases a : s < t
  · have := found.up (show s + 1 ≤ t by omega) (by omega); omega
  · by_cases b : t < s
    · have := found.up (show t + 1 ≤ s by omega) (by omega); omega
    · omega

/-- **Each pixel has an index with its color, and the tokens stand for these indices.** -/
theorem Found.near (found : Found tokens first colors pixel w count n) (wide : 1 ≤ w) :
    ∃ (length value : Nat → Nat) (left : Nat → Bool), Near length left value w count n ∧ (∀ t < count, TokenSays (tokens t) (length t) (left t)) ∧
      (∀ t < count, length t = 0 → symbolOf (tokens t) = value (firstOf length t)) ∧ (∀ k, value k < 256) ∧ ∀ j < n, colors (value j) = pixel j := by
  -- The length and the direction of each token
  have kinds : ∀ t, ∃ p : Nat × Bool, t < count → (p.1 = 0 ∧ first (t + 1) = first t + 1 ∧ tokens t < 256 ∧ colors (tokens t) = pixel (first t)) ∨
      (first (t + 1) = first t + p.1 ∧ (3 ≤ p.1 ∧ p.1 ≤ 4096) ∧ tokens t = copyToken p.1 p.2 ∧ ∀ k < p.1, (if p.2 then 1 else w) ≤ first t + k ∧ pixel (first t + k) = pixel (first t + k - if p.2 then 1 else w)) := fun t => by
    by_cases h : t < count
    · rcases found.each t h with new | ⟨length, left, copy⟩
      · exact ⟨(0, false), fun _ => Or.inl ⟨rfl, new⟩⟩
      · exact ⟨(length, left), fun _ => Or.inr copy⟩
    · exact ⟨(0, false), fun no => absurd no h⟩
  obtain ⟨kind, kinds⟩ := Classical.skolem.mp kinds
  -- How far each pixel has to look back, and the index of a new one
  have pasts : ∀ j, ∃ p : Nat × Nat, p.1 ≤ j ∧ p.2 < 256 ∧ (p.1 = 0 → j < n → colors p.2 = pixel j) ∧ (p.1 ≠ 0 → pixel j = pixel (j - p.1)) ∧
      ∀ t < count, first t ≤ j → j < first (t + 1) → ((kind t).1 = 0 → p.1 = 0 ∧ p.2 = tokens t) ∧ ((kind t).1 ≠ 0 → p.1 = if (kind t).2 then 1 else w) := fun j => by
    by_cases h : j < n
    · obtain ⟨t, ht, low, high⟩ := found.has count (Nat.le_refl _) (show j < first count by rw [found.stop]; exact h)
      rcases kinds t ht with ⟨none, next, small, color⟩ | ⟨next, long, token, same⟩
      · have here : j = first t := by omega
        refine ⟨(0, tokens t), Nat.zero_le _, small, fun _ _ => by rw [here]; exact color, fun no => absurd rfl no, fun s hs h1 h2 => ?_⟩
        obtain rfl := found.one hs ht ⟨h1, h2⟩ ⟨low, high⟩
        exact ⟨fun _ => ⟨rfl, rfl⟩, fun no => absurd none no⟩
      · obtain ⟨inside, equal⟩ := same (j - first t) (by omega)
        rw [show first t + (j - first t) = j by omega] at inside equal
        have some : 1 ≤ if (kind t).2 then 1 else w := by split <;> omega
        refine ⟨(if (kind t).2 then 1 else w, 0), inside, (by show (0 : Nat) < 256; decide), fun no => absurd no (by show (if (kind t).2 then 1 else w) ≠ 0; omega), fun _ => equal, fun s hs h1 h2 => ?_⟩
        obtain rfl := found.one hs ht ⟨h1, h2⟩ ⟨low, high⟩
        exact ⟨fun no => absurd no (by omega), fun _ => rfl⟩
    · refine ⟨(0, 0), Nat.zero_le _, by decide, fun _ no => absurd no h, fun no => absurd rfl no, fun t ht _ h2 => ?_⟩
      have := found.up (show t + 1 ≤ count by omega) (Nat.le_refl _)
      rw [found.stop] at this
      omega
  obtain ⟨past, pasts⟩ := Classical.skolem.mp pasts
  have inside : ∀ j, (past j).1 ≤ j := fun j => (pasts j).1
  have small : ∀ fuel j, follow (fun j => (past j).1) (fun j => (past j).2) fuel j < 256 := by
    intro fuel
    induction fuel with
    | zero => exact fun j => (pasts j).2.1
    | succ fuel ih =>
      intro j
      show (if (past j).1 = 0 then (past j).2 else follow _ _ fuel _) < 256
      split
      · exact (pasts j).2.1
      · exact ih _
  have new : ∀ j, (past j).1 = 0 → follow (fun j => (past j).1) (fun j => (past j).2) j j = (past j).2 := fun j z => by
    cases j with
    | zero => rfl
    | succ j => exact if_pos z
  have copy : ∀ j, (past j).1 ≠ 0 → follow (fun j => (past j).1) (fun j => (past j).2) j j = follow (fun j => (past j).1) (fun j => (past j).2) (j - (past j).1) (j - (past j).1) := fun j z =>
    follow_copy (back := fun j => (past j).1) (index := fun j => (past j).2) inside z
  have right : ∀ m j, j < m → j < n → colors (follow (fun j => (past j).1) (fun j => (past j).2) j j) = pixel j := by
    intro m
    induction m with
    | zero => exact fun j h => absurd h (Nat.not_lt_zero j)
    | succ m ih =>
      intro j h less
      by_cases z : (past j).1 = 0
      · rw [new j z]; exact (pasts j).2.2.1 z less
      · rw [copy j z, (pasts j).2.2.2.1 z]
        have := inside j
        exact ih _ (by omega) (by omega)
  have chain : ∀ t ≤ count, Near (fun t => (kind t).1) (fun t => (kind t).2) (fun j => follow (fun j => (past j).1) (fun j => (past j).2) j j) w t (first t) := by
    intro t
    induction t with
    | zero => intro _; rw [found.start]; exact .start
    | succ t ih =>
      intro few
      have before := ih (by omega)
      rcases kinds t (by omega) with ⟨none, next, -⟩ | ⟨next, long, token, same⟩
      · rw [next]; exact .one before none
      · rw [next]
        refine .copy before (by show 1 ≤ (kind t).1 ∧ (kind t).1 ≤ 4096; omega) (same 0 (by omega)).1 fun k hk => ?_
        have hk : k < (kind t).1 := hk
        have back := ((pasts (first t + k)).2.2.2.2 t (by omega) (by omega) (by omega)).2 (by omega)
        have some : 1 ≤ if (kind t).2 then 1 else w := by split <;> omega
        have := copy (first t + k) (by omega)
        rw [back] at this
        exact this
  refine ⟨fun t => (kind t).1, fun j => follow (fun j => (past j).1) (fun j => (past j).2) j j, fun t => (kind t).2, ?_, fun t ht => ?_, fun t ht none => ?_, fun k => small k k, fun j hj => right (j + 1) j (by omega) hj⟩
  · have := chain count (Nat.le_refl _); rw [found.stop] at this; exact this
  · rcases kinds t ht with ⟨none, -, less, -⟩ | ⟨-, long, token, -⟩
    · show TokenSays (tokens t) (kind t).1 _; rw [none]; exact small_says less _
    · show TokenSays (tokens t) (kind t).1 _; rw [token]; exact copyToken_says long _
  · rw [← (chain t (by omega)).first]
    have grow := found.grows ht
    obtain ⟨z, is⟩ := ((pasts (first t)).2.2.2.2 t ht (Nat.le_refl _) grow).1 none
    show symbolOf (tokens t) = follow _ _ (first t) (first t)
    rw [new _ z, is]
    rcases kinds t ht with ⟨-, -, less, -⟩ | ⟨-, long, -⟩
    · unfold symbolOf
      rw [show (511 : Nat) = 2 ^ 9 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
    · have none : (kind t).1 = 0 := none
      omega
end

end Kotsubu.Spec.Writer.Followed
