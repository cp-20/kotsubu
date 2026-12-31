import Spec.Vp8lGreenRun

/-! # A green lookup crossing a group boundary

The table was built for one group. Only the pixels up to the
boundary have to use this group in the image. Rewinding drops
the speculative codewords as well as their pixels. -/

namespace Kotsubu.Spec.Vp8l.GreenSegment
open GreenLookup GreenFile

inductive Lookup (g : Group) (f : File) : Nat → List Nat → Nat → Prop where
  | nil {i} : Lookup g f i [] i
  | cons {i k j ks last} : g.green.read f i = .ok (280 + k, j) →
      Lookup g f j ks last → Lookup g f i (k :: ks) last

def SameGroup (c : Coding) (g : Group) (pos n : Nat) : Prop :=
  ∀ off < n, code c (pos + off) = g.green

def first (out tag : Nat) := out - count tag
def fromBit (last tag : Nat) := last - used tag

variable {c : Coding} {g : Group} {f : File} {ks : List Nat}
  {i j last out n pos bits v : Nat}

theorem rewind (small : bits < 16) :
    first (out + ks.length) (entry ks.length bits) = out ∧
    fromBit (i + bits) (entry ks.length bits) = i := by
  obtain ⟨counted, seen⟩ := GreenLookup.tag ks.length bits small
  rw [first, fromBit, counted, seen]
  simp

theorem splitAt (hit : Lookup g f i ks last) (live : n ≤ ks.length)
    (same : SameGroup c g pos n) :
    ∃ j, Symbols c f pos i (ks.take n) j ∧ Lookup g f j (ks.drop n) last := by
  induction hit generalizing pos n with
  | nil =>
    have : n = 0 := by simpa using live
    subst n
    exact ⟨_, .nil, .nil⟩
  | @cons i k j ks last h tail ih =>
    cases n with
    | zero => exact ⟨_, .nil, .cons h tail⟩
    | succ n =>
      have after : SameGroup c g (pos + 1) n := by
        intro off ho
        rw [show pos + 1 + off = pos + (off + 1) by omega]
        exact same _ (by omega)
      obtain ⟨stop, kept, rest⟩ := ih (by simpa using live) after
      have now : code c pos = g.green := same 0 (by omega)
      exact ⟨stop, .cons (by rw [now]; exact h) kept, rest⟩

theorem unique (a : Symbols c f pos i ks j) (b : Symbols c f pos i ks last) : j = last := by
  induction a with
  | nil => cases b; rfl
  | cons h _ ih =>
    cases b with
    | cons h' tail =>
      rw [h] at h'
      cases h'
      exact ih tail

theorem crossing (p : Packed ks v) (some : 0 < n) (short : n < ks.length) :
    (n = 1 ∨ n = 2) ∧ ks.length - n ≤ 2 := by
  have := GreenWrites.length p
  omega
/-- info: 'Kotsubu.Spec.Vp8l.GreenSegment.rewind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rewind

/-- info: 'Kotsubu.Spec.Vp8l.GreenSegment.splitAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms splitAt

/-- info: 'Kotsubu.Spec.Vp8l.GreenSegment.unique' does not depend on any axioms -/
#guard_msgs in #print axioms unique

/-- info: 'Kotsubu.Spec.Vp8l.GreenSegment.crossing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms crossing

end Kotsubu.Spec.Vp8l.GreenSegment
