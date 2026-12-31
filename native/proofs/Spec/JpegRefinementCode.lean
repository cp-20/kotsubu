import Spec.JpegRefinementLong
import Spec.JpegRefinementSteps

/-! # Identifying a refinement slot by its two byte counters

Both counters can wrap at 256. The difference of their low
bytes is sufficient because even the largest sign and all of
its skips fit in a single square. An ordinary slot holds its
word directly. A marked slot refers to the replacement list. -/

namespace Kotsubu.Spec.Jpeg.RefinementCode
open RefinementSlots RefinementShort RefinementSteps

def distance (previous current : Nat) := (current % 256 + 256 - previous % 256) % 256

def number (x : Sign) := corrections x + 1

structure Counters where
  basePlace : Nat
  baseEntry : Nat
  place : Nat
  entry : Nat

def located (x : Sign) (c : Counters) :=
  c.place % 256 = (c.basePlace + size (ops x)) % 256 ∧
  c.entry % 256 = (c.baseEntry + number x) % 256

def places (c : Counters) := distance c.basePlace c.place
def entries (c : Counters) := distance c.baseEntry c.entry

inductive Observed (x : Sign) (c : Counters) (xs : List Nat) : Prop where
  | plain (direct : ¬ odd (places c) (entries c))
      (got : xs = [ordinary (places c) (entries c) x.positive
        (CorrectionString.word (Refine.bits x.path)).value]) : Observed x c xs
  | joined (long : odd (places c) (entries c))
      (checked : RefinementLong.ListOf (places c - entries c) x.positive x.path 0 x.skips xs) :
      Observed x c xs

variable {x : Sign} {c : Counters} {xs : List Nat}

theorem delta {a b n : Nat} (same : b % 256 = (a + n) % 256) (small : n < 256) :
    distance a b = n := by
  unfold distance
  omega

theorem both (ok : allowed x) (short : size (ops x) < 64) (seen : located x c) :
    steps x (places c) (entries c) := by
  have h := RefinementSteps.width ok
  have n : number x < 256 := by unfold number; omega
  rw [places, entries, delta seen.1 (by omega), delta seen.2 n]
  exact ⟨rfl, h⟩

theorem code (ok : allowed x) (short : size (ops x) < 64) (pack : RefinementOrder.compact x)
    (whereAt : located x c) (got : Observed x c xs) : xs = bytes x := by
  have seen := both ok short whereAt
  cases got with
  | plain direct got =>
    rw [got, packed ok.2 pack seen direct]
  | joined long checked =>
    have marked : x.together = false := by
      have no : x.together ≠ true := fun h => (classifies ok.2 pack seen).mp h long
      simpa using no
    rw [seen.2, Nat.add_sub_cancel] at checked
    exact RefinementLong.joined ok.2 marked checked
/-- info: 'Kotsubu.Spec.Jpeg.RefinementCode.delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms delta

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCode.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms both

/-- info: 'Kotsubu.Spec.Jpeg.RefinementCode.code' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms code

end Kotsubu.Spec.Jpeg.RefinementCode
