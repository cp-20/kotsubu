import Spec.WriterPuts
import Spec.WriterHead

/-! # write_lengths() writes the codeword and the additional bits of each run

This is about the last loop of write_lengths() in native/vp8l-writer.c. `placeOf` says where each run begins. After the loop, the
codeword of each run is at its place, its additional bits are behind it, and nothing in front of the first one has changed. -/

namespace Kotsubu.Spec.Writer.Followed

/-- The number x with c bits is at place p. -/
def Holds (v : Nat → Bool) (p c x : Nat) : Prop := ∀ j < c, v (p + j) = x.testBit j

theorem Holds.keep {v : Nat → Bool} {p c x n : Nat} (h : Holds v p c x) (inside : p + c ≤ n) (y : Nat) : Holds (behind n v y) p c x := fun j hj => by
  simp only [behind, show p + j < n by omega, if_true]; exact h j hj

theorem Holds.new (v : Nat → Bool) (n c x : Nat) : Holds (behind n v x) n c x := fun j _ => by
  simp only [behind, show ¬ n + j < n by omega, if_false, show n + j - n = j by omega]

/-- The additional bits are enough for the number. -/
theorem fits_bits {s x : Nat} (fits : Fits s x) : x < 2 ^ moreBits s := by
  have small := fits.2
  by_cases a : s = 16
  · subst a; rw [show 2 ^ moreBits 16 = 4 by decide]; simpa using small
  by_cases b : s = 17
  · subst b; rw [show 2 ^ moreBits 17 = 8 by decide]; simpa using small
  by_cases c : s = 18
  · subst c; rw [show 2 ^ moreBits 18 = 128 by decide]; simpa using small
  · simp only [a, b, c, if_false] at small
    simp only [moreBits, a, b, c, if_false, Nat.pow_zero]; exact small

/-- `& 31` changes no number of a run. -/
theorem cut {x : Nat} (small : x ≤ 18) : Int.bmod (((((x : Nat) : Int) % 2 ^ 32).toNat &&& 31 : Nat) : Int) (2 ^ 32) = (x : Int) := by
  have one : (((x : Nat) : Int) % 2 ^ 32).toNat = x := by omega
  rw [one, show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  simp only [Int.bmod]; split <;> omega

namespace WriteLengths

/-- How many bits the codeword of run j has. The upper half of an entry has this number, and the lower one the codeword. -/
def wordBits (r : Runs) (codes : Nat → Nat) (j : Nat) : Nat := codes (r.symbol j) >>> 16

/-- Where run j begins, if the first one is at place n -/
def placeOf (r : Runs) (codes : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => n
  | j + 1 => placeOf r codes n j + wordBits r codes j + moreBits (r.symbol j)

theorem place_grows (r : Runs) (codes : Nat → Nat) (n : Nat) {i j : Nat} (h : i ≤ j) : placeOf r codes n i ≤ placeOf r codes n j := by
  induction j with
  | zero => have : i = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ j ih =>
    by_cases e : i = j + 1
    · subst e; exact Nat.le_refl _
    · have := ih (by omega); simp only [placeOf]; omega

/-- Run j is in these bits. -/
def There (r : Runs) (codes : Nat → Nat) (n : Nat) (v : Nat → Bool) (j : Nat) : Prop :=
  Holds v (placeOf r codes n j) (wordBits r codes j) (codes (r.symbol j) &&& 65535) ∧
    Holds v (placeOf r codes n j + wordBits r codes j) (moreBits (r.symbol j)) (r.extra j)

/-- **All runs are written, one behind the other.** -/
theorem runs_written {a : State} {start : Pointer} {n m fuel : Nat} {v : Nat → Bool} (before : Wrote start a.memory a.t n v) (used : a.t.used ≤ 60) (begin : a.i = 0)
    (number : a.r.n = m) (known : ∀ j < m, Fits (a.r.symbol j) (a.r.extra j)) (short : ∀ j < m, a.codes (a.r.symbol j) >>> 16 ≤ 7 ∧ a.codes (a.r.symbol j) &&& 65535 < 2 ^ (a.codes (a.r.symbol j) >>> 16))
    (enough : m ≤ fuel) :
    ∃ v', Wrote start (loop fuel more6 (step6 fuel) a).memory (loop fuel more6 (step6 fuel) a).t (placeOf a.r a.codes n m) v' ∧
      (loop fuel more6 (step6 fuel) a).t.used ≤ 60 ∧ (∀ i < n, v' i = v i) ∧ ∀ j < m, There a.r a.codes n v' j := by
  have all := loop_keeps (more := more6) (step := step6 fuel)
    (fun s => s.r = a.r ∧ s.codes = a.codes ∧ s.t.used ≤ 60 ∧ ∃ k : Nat, s.i = k ∧ k ≤ m ∧ ∃ v', Wrote start s.memory s.t (placeOf a.r a.codes n k) v' ∧
      (∀ i < n, v' i = v i) ∧ ∀ j < k, There a.r a.codes n v' j) (fun s => (s.r.n - s.i).toNat) (by
    rintro s ⟨r, codes, used, k, now, low, w, wrote, old, runs⟩ go
    simp only [more6, decide_eq_true_eq, r] at go
    have lt : k < m := by omega
    have fits := known k lt
    have small := fits.1
    have sym : Int.bmod (((((((s.r.symbol s.i.toNat) : Nat) : Int) % 2 ^ 32).toNat &&& 31) : Nat) : Int) (2 ^ 32) = (a.r.symbol k : Int) := by
      rw [r, now, Int.toNat_natCast]; exact cut small
    have place : ((a.r.symbol k : Int) % 2 ^ 32).toNat = a.r.symbol k := by omega
    have extra : lengthExtra[a.r.symbol k]! = moreBits (a.r.symbol k) := (by decide : ∀ x ≤ 18, lengthExtra[x]! = moreBits x) _ small
    have value : a.r.extra k < 2 ^ moreBits (a.r.symbol k) := fits_bits fits
    have most : moreBits (a.r.symbol k) ≤ 7 := (by decide : ∀ x ≤ 18, moreBits x ≤ 7) _ small
    obtain ⟨c1, c2⟩ := short k lt
    have clear := wrote.spill (by omega)
    have waits : (spill s.memory s.t).2.used ≤ 7 := by
      show s.t.used &&& 7 ≤ 7; exact Nat.and_le_right
    have first := clear.put c2 (by omega)
    have u1 : (put (spill s.memory s.t).2 (a.codes (a.r.symbol k) &&& 65535) (a.codes (a.r.symbol k) >>> 16)).used = (spill s.memory s.t).2.used + a.codes (a.r.symbol k) >>> 16 := by
      show ((spill s.memory s.t).2.used + _) % 2 ^ 32 = _; exact Nat.mod_eq_of_lt (by omega)
    have second := first.put value (by omega)
    have u2 : (put (put (spill s.memory s.t).2 (a.codes (a.r.symbol k) &&& 65535) (a.codes (a.r.symbol k) >>> 16)) (a.r.extra k) (moreBits (a.r.symbol k))).used =
        (spill s.memory s.t).2.used + a.codes (a.r.symbol k) >>> 16 + moreBits (a.r.symbol k) := by
      show (_ + _) % 2 ^ 32 = _; rw [u1]; exact Nat.mod_eq_of_lt (by omega)
    have same : (step6 fuel s).r = s.r ∧ (step6 fuel s).codes = s.codes ∧ (step6 fuel s).i = s.i + 1 ∧ (step6 fuel s).memory = (spill s.memory s.t).1 := ⟨rfl, rfl, rfl, rfl⟩
    have word : (step6 fuel s).t = put (put (spill s.memory s.t).2 (a.codes (a.r.symbol k) &&& 65535) (a.codes (a.r.symbol k) >>> 16)) (a.r.extra k) (moreBits (a.r.symbol k)) := by
      simp only [step6, codeAt, extraAt, sym, place, Int.toNat_natCast, extra]
      rw [codes, r, now, Int.toNat_natCast]
    obtain ⟨s1, s2, s3, s4⟩ := same
    have grows := place_grows a.r a.codes n (Nat.zero_le k)
    refine ⟨⟨s1.trans r, s2.trans codes, by rw [word, u2]; omega, k + 1, by rw [s3, now]; rfl, by omega, _, by rw [s4, word]; exact second, fun i h => ?_, fun j h => ?_⟩, by rw [s1, s3, r]; omega⟩
    · simp only [placeOf] at grows
      simp only [behind, show i < placeOf a.r a.codes n k by omega, show i < placeOf a.r a.codes n k + a.codes (a.r.symbol k) >>> 16 by omega, if_true]
      exact old i h
    · by_cases e : j = k
      · subst e
        exact ⟨(Holds.new _ _ _ _).keep (Nat.le_refl _) _, Holds.new _ _ _ _⟩
      · have up := place_grows a.r a.codes n (show j + 1 ≤ k by omega)
        simp only [placeOf] at up
        obtain ⟨h1, h2⟩ := runs j (by omega)
        exact ⟨(h1.keep (by omega) _).keep (by omega) _, (h2.keep (by omega) _).keep (by omega) _⟩) fuel a
    ⟨rfl, rfl, used, 0, begin, Nat.zero_le _, v, before, fun _ _ => rfl, fun j h => absurd h (Nat.not_lt_zero j)⟩ (by rw [number, begin]; omega)
  obtain ⟨⟨r, -, used', k, now, low, w, wrote, old, runs⟩, over⟩ := all
  simp only [more6, decide_eq_false_iff_not, r] at over
  obtain rfl : k = m := by omega
  exact ⟨w, wrote, used', old, runs⟩

end WriteLengths

end Kotsubu.Spec.Writer.Followed
