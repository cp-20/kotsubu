import Spec.Vp8lGreenHits

/-! # Green symbols at the actual picture positions

A run may cross a row or a change of prefix group. Each slot
is read with the group of its own pixel. The remainder can be
a literal, a copy, another cache hit, or the end of the image. -/

namespace Kotsubu.Spec.Vp8l.GreenFile
open GreenHits

def code (c : Coding) (pos : Nat) :=
  (c.group (pos % c.w) (pos / c.w)).green

inductive Symbols (c : Coding) (f : File) : Nat → Nat → List Nat → Nat → Prop where
  | nil {pos i} : Symbols c f pos i [] i
  | cons {pos i j k ks last} : (code c pos).read f i = .ok (280 + k, j) →
      Symbols c f (pos + 1) j ks last → Symbols c f pos i (k :: ks) last

variable {c : Coding} {f : File} {d : Decoded} {pos i j k last : Nat} {ks more : List Nat}

theorem append (a : Symbols c f pos i ks j) (b : Symbols c f (pos + ks.length) j more last) :
    Symbols c f pos i (ks ++ more) last := by
  induction a with
  | nil => simpa using b
  | @cons pos i mid k ks j h tail ih =>
    rw [List.length_cons, show pos + (ks.length + 1) = pos + 1 + ks.length by omega] at b
    exact .cons h (ih b)

theorem one (h : (code c d.pixels.size).read f i = .ok (280 + k, j)) :
    readNext c d f i = .ok (emit c d k, j) := by
  unfold code at h
  simp only [readNext, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure,
    StateT.pure, Except.pure, h, show ¬ 280 + k < 256 by omega,
    show ¬ 280 + k < 256 + 24 by omega, ite_false, show 280 + k - (256 + 24) = k by omega, emit]

theorem rest (a : Symbols c f pos i ks last) (atPixel : d.pixels.size = pos)
    (room : pos + ks.length ≤ c.w * c.h) (remaining : Nat) :
    readRest c (ks.length + remaining) d f i = readRest c remaining (emitAll c d ks) f last := by
  induction a generalizing d with
  | nil => simp [emitAll]
  | @cons pos i mid k ks last h tail ih =>
    rw [List.length_cons] at room
    have go : d.pixels.size < c.w * c.h := by omega
    have first := one (d := d) (k := k) (c := c) (f := f) (i := i) (j := mid)
      (by rw [atPixel]; exact h)
    rw [List.length_cons, show ks.length + 1 + remaining = ks.length + remaining + 1 by omega,
      emitAll, ← ih (d := emit c d k) (by simp [emit, Decoded.push, atPixel]) (by omega)]
    simp only [readRest, go, ite_true, bind, ReaderT.bind, StateT.bind, Except.bind, first]
/-- info: 'Kotsubu.Spec.Vp8l.GreenFile.append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms append

/-- info: 'Kotsubu.Spec.Vp8l.GreenFile.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one

/-- info: 'Kotsubu.Spec.Vp8l.GreenFile.rest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rest

end Kotsubu.Spec.Vp8l.GreenFile
