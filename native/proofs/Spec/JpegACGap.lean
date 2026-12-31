import Spec.JpegACState

/-! # A gap before a new JPEG coefficient

A gap visits blank frequencies and old coefficients in their
original order. Each old one contributes its own correction.
No sign can be hidden in the gap. -/

namespace Kotsubu.Spec.Jpeg.ACGap
open ACChange ACState Refine

def follows (xs : Nat → Cell) : Nat → Path → Prop
  | _, [] => True
  | k, none :: path => xs k = .blank ∧ follows xs (k + 1) path
  | k, some b :: path => (∃ v, xs k = .old v b) ∧ follows xs (k + 1) path

def sound (xs : Nat → Cell) := ∀ i, good (xs i)

theorem append {xs k path rest}
    (h : follows xs k path) (tail : follows xs (k + path.length) rest) :
    follows xs k (path ++ rest) := by
  induction path generalizing k with
  | nil => exact tail
  | cons x path ih =>
    rw [List.length_cons, show k + (path.length + 1) = k + 1 + path.length by omega] at tail
    cases x <;> exact ⟨h.1, ih h.2 tail⟩

theorem zeroCount (path : Path) :
    zeros (path ++ [none]) = zeros path + 1 := by
  induction path with
  | nil => rfl
  | cons x path ih => cases x <;> simp [zeros, ih]

theorem knownCount (path : Path) (b : Bool) :
    zeros (path ++ [some b]) = zeros path := by
  induction path with
  | nil => rfl
  | cons x path ih => cases x <;> simp [zeros, ih]

theorem zero {xs k path} (h : follows xs k path) (empty : xs (k + path.length) = .blank) :
    follows xs k (path ++ [none]) ∧ zeros (path ++ [none]) = zeros path + 1 ∧
      bits (path ++ [none]) = bits path := by
  exact ⟨append h ⟨empty, trivial⟩, zeroCount path, by simp [bits]⟩

theorem known {xs k path v b} (h : follows xs k path) (oldAt : xs (k + path.length) = .old v b) :
    follows xs k (path ++ [some b]) ∧ zeros (path ++ [some b]) = zeros path ∧
      bits (path ++ [some b]) = bits path ++ [b] := by
  exact ⟨append h ⟨⟨v, oldAt⟩, trivial⟩, knownCount path b, by simp [bits]⟩

theorem walkTo {scan : Scan} {xs c path} (legal : sound xs) (ok : Through scan.low xs c)
    (h : follows xs c.k path) (small : scan.last < 64) (room : c.k + path.length ≤ scan.last + 1) :
    Valid scan c path ∧ Through scan.low xs (walk scan c path) := by
  induction path generalizing c with
  | nil => exact ⟨.nil, ok⟩
  | cons x path ih =>
    rw [List.length_cons] at room
    have inside : c.k ≤ scan.last := by omega
    have value := ACState.current ok (by omega)
    cases x with
    | none =>
      obtain ⟨empty, rest⟩ := h
      rw [empty, before] at value
      have next : Through scan.low xs (step scan c none) := ACState.blank ok empty
      obtain ⟨valid, output⟩ := ih next rest (by change c.k + 1 + path.length ≤ _; omega)
      exact ⟨.empty inside value valid, output⟩
    | some b =>
      obtain ⟨⟨v, cell⟩, rest⟩ := h
      have live := legal c.k
      rw [cell, good] at live
      rw [cell, before] at value
      have next := ACState.old (scan := scan) ok (by omega) cell
      obtain ⟨valid, output⟩ := ih next rest (by change c.k + 1 + path.length ≤ _; omega)
      exact ⟨.known inside (by rw [value]; exact live) valid, output⟩

/-- info: 'Kotsubu.Spec.Jpeg.ACGap.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms append

/-- info: 'Kotsubu.Spec.Jpeg.ACGap.zeroCount' depends on axioms: [propext] -/
#guard_msgs in #print axioms zeroCount

/-- info: 'Kotsubu.Spec.Jpeg.ACGap.knownCount' depends on axioms: [propext] -/
#guard_msgs in #print axioms knownCount

/-- info: 'Kotsubu.Spec.Jpeg.ACGap.zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zero

/-- info: 'Kotsubu.Spec.Jpeg.ACGap.known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms known

/-- info: 'Kotsubu.Spec.Jpeg.ACGap.walkTo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walkTo

end Kotsubu.Spec.Jpeg.ACGap
