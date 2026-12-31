import Spec.JpegACRank

/-! # A long interval of corrections cannot look like a short one

last_kinds subtracts entry indices modulo 256. mark_gaps also
marks a token for which a complete aligned group was empty.
Together they catch every excess over thirteen corrections, even
when a difference of 256 or more has lost its high bits. -/

namespace Kotsubu.Spec.Jpeg.ACWrap
open ACRank

def gap (own : Mask) (words k : Nat) :=
  ∃ w, w < words ∧ population own (16 * w) 16 = 0 ∧ rank own (16 * w) = k

def distance (start stop : Nat) := (stop % 256 + 256 - ((start + 255) % 256)) % 256

def odd (own : Mask) (words start stop : Nat) :=
  14 < distance start stop ∨ gap own words (rank own stop)

theorem residue {start stop : Nat} (le : start ≤ stop) :
    distance start stop = (stop - start + 1) % 256 := by
  unfold distance
  omega

theorem whole {own : Mask} {start stop words : Nat}
    (long : start + 31 ≤ stop) (same : rank own start = rank own stop)
    (fits : stop < 16 * words) : gap own words (rank own stop) := by
  let w := (start + 15) / 16
  have lo : start ≤ 16 * w := by unfold w; omega
  have hi : 16 * w + 16 ≤ stop := by unfold w; omega
  have lower := sorted (own := own) lo
  have upper := sorted (own := own) hi
  rw [portions] at upper
  exact ⟨w, by omega, by omega, by omega⟩

theorem small {own : Mask} {start stop words : Nat}
    (le : start ≤ stop) (same : rank own start = rank own stop)
    (fits : stop < 16 * words) (plain : ¬ odd own words start stop) :
    stop - start ≤ 13 ∧ distance start stop = stop - start + 1 := by
  have short : stop < start + 31 := by
    apply Nat.lt_of_not_ge
    intro longer
    exact plain (.inr (whole (by omega) same fits))
  have low : distance start stop ≤ 14 := Nat.le_of_not_gt fun h => plain (.inl h)
  have value := residue le
  omega

theorem noEarlier {own : Mask} {start stop : Nat} (same : rank own start = rank own stop)
    {i : Nat} (lo : start ≤ i) (hi : i < stop) : own i = false := by
  cases h : own i with
  | false => rfl
  | true =>
    have lower := sorted (own := own) lo
    have higher := different h hi
    omega

theorem marked {own : Mask} {start stop words : Nat}
    (long : 13 < stop - start) (same : rank own start = rank own stop)
    (fits : stop < 16 * words) : odd own words start stop := by
  apply Classical.byContradiction
  intro plain
  have := (small (by omega) same fits plain).1
  omega

theorem noExtra {own : Mask} {start stop words : Nat}
    (first : start = 0 ∨ own (start - 1) = true) (yes : own stop = true)
    (le : start ≤ stop) (short : stop - start ≤ 13) :
    ¬ odd own words start stop := by
  rintro (over | ⟨w, _, empty, same⟩)
  · rw [residue le] at over
    omega
  · have top : 16 * w + 16 ≤ stop := by
      apply Nat.le_of_not_gt
      intro later
      have inc := different yes (show stop < 16 * w + 16 by omega)
      rw [portions, empty] at inc
      omega
    rcases first with zero | bit
    · omega
    · have inc := different bit (show start - 1 < stop by omega)
      have order := sorted (own := own) (show 16 * w ≤ start - 1 by omega)
      omega

theorem exactMark {own : Mask} {start stop words : Nat}
    (first : start = 0 ∨ own (start - 1) = true) (yes : own stop = true)
    (le : start ≤ stop) (same : rank own start = rank own stop)
    (fits : stop < 16 * words) : odd own words start stop ↔ 13 < stop - start := by
  constructor
  · intro flag
    exact Nat.lt_of_not_ge fun short => noExtra first yes le short flag
  · exact fun long => marked long same fits

/-- info: 'Kotsubu.Spec.Jpeg.ACWrap.residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms residue

/-- info: 'Kotsubu.Spec.Jpeg.ACWrap.whole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms whole

/-- info: 'Kotsubu.Spec.Jpeg.ACWrap.small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms small

/-- info: 'Kotsubu.Spec.Jpeg.ACWrap.noEarlier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms noEarlier

/-- info: 'Kotsubu.Spec.Jpeg.ACWrap.marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms marked

/-- info: 'Kotsubu.Spec.Jpeg.ACWrap.noExtra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms noExtra

/-- info: 'Kotsubu.Spec.Jpeg.ACWrap.exactMark' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exactMark

end Kotsubu.Spec.Jpeg.ACWrap
