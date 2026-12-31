import Spec.JpegRefinementPlaced

/-! # Flushing or carrying the last run of a JPEG batch

Both the decision to flush and the number of physical words
come from the source levels. Flushing writes one run word
and one raw word per group of up to sixteen correction bits.
Otherwise the next batch inherits the entire pending run. -/

namespace Kotsubu.Spec.Jpeg.RefinementFlush
open RefinementMatch RefinementPairs RefinementPlaced

def bits (scan : Scan) (src : List Source) := RefinementFold.pending (levels scan src) []

def run (scan : Scan) (src : List Source) (before : Nat) := (state scan src before).pending

def wanted (scan : Scan) (src : List Source) (before : Nat) : List HeaderNames.Input × Nat :=
  if bits scan src = [] then ([], run scan src before)
  else (ACTailWords.wanted 2 (run scan src before) (bits scan src), 0)

variable {scan : Scan} {src : List Source} {xs : Nat → ACChange.Cell}
  {n before : Nat} {string t : Nat → Nat}

theorem same (ac : ACBytes.later scan) (seen : stored scan src xs n) :
    ACTailWords.corrections xs n = bits scan src := by
  obtain ⟨dst, paired⟩ := existsList ac src
  rw [suffix ac seen paired, bits, tail paired]

theorem decision (ac : ACBytes.later scan) (seen : stored scan src xs n) :
    (0 < n ∧ ACWindow.flags xs (n - 1) = false) ↔ bits scan src ≠ [] := by
  rw [← same ac seen, ne_eq, (ACTailWords.empty (bound ac seen)).2]
  exact Classical.not_not.symm

theorem limit (ac : ACBytes.later scan) (seen : stored scan src xs n)
    (start : before ≤ 32735) (live : bits scan src ≠ []) :
    0 < run scan src before ∧ run scan src before ≤ 32767 := by
  obtain ⟨dst, paired⟩ := existsList ac src
  rw [bits, tail paired] at live
  rw [run, endAt ac paired]
  exact RefinementChunk.run (by rw [size paired]; exact seen.1) ac.1.2.1 (active ac paired) start live

attribute [local irreducible] ACTailWords.send ACTailWords.wanted

theorem result (ac : ACBytes.later scan) (seen : stored scan src xs n) (start : before ≤ 32735)
    (known : bits scan src ≠ [] → ACTailWords.saved xs string t n) :
    ACTailWords.send (ACWindow.flags xs) n (run scan src before) t =
      ((wanted scan src before).1.map (TokenBuffer.value 2), (wanted scan src before).2) := by
  unfold wanted
  split
  · rename_i no
    exact ACTailWords.kept (bound ac seen) ((same ac seen).trans no)
  · rename_i some
    obtain ⟨pos, max⟩ := limit ac seen start some
    rw [ACTailWords.sent (bound ac seen) (known some) (by rwa [same ac seen]) pos max,
      same ac seen]

theorem words (ac : ACBytes.later scan) (seen : stored scan src xs n)
    (before : Nat) (t : Nat → Nat) :
    (ACTailWords.send (ACWindow.flags xs) n (run scan src before) t).1.length =
      (if bits scan src = [] then 0 else 1 + ((bits scan src).length + 15) / 16) := by
  rw [ACTailWords.length _ _ _ _ (bound ac seen), same ac seen]

theorem space (ac : ACBytes.later scan) (seen : stored scan src xs n)
    (before : Nat) (t : Nat → Nat) :
    (ACTailWords.send (ACWindow.flags xs) n (run scan src before) t).1.length ≤ 129 := by
  have max := bound ac seen
  rw [words ac seen, ← same ac seen, (ACTailWords.empty max).1]
  split <;> omega
/-- info: 'Kotsubu.Spec.Jpeg.RefinementFlush.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFlush.decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decision

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFlush.limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms limit

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFlush.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms result

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFlush.words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms words

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFlush.space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms space

end Kotsubu.Spec.Jpeg.RefinementFlush
