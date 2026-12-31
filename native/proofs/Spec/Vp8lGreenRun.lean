import Spec.Vp8lGreenFile

/-! # The bytes and bits of successive green lookups

Each entry records a short sequence of actual codewords. Add
their packed sizes, even for zero-bit codes, to get the next
bit. Compare the overlapping stores with the serial decoding. -/

namespace Kotsubu.Spec.Vp8l.GreenRun
open Cache GreenLookup GreenOutput GreenHits GreenFile

def width : List GreenWrites.Look → Nat
  | [] => 0
  | l :: ls => used l.tag + width ls

inductive Entries (c : Coding) (cache : Slots) (f : File) :
    Nat → Nat → List GreenWrites.Look → List Nat → Prop where
  | nil {pos i} : Entries c cache f pos i [] []
  | cons {pos i ks v n ls rest} : Packed ks v → n < 16 → available cache v →
      Symbols c f pos i ks (i + n) →
      Entries c cache f (pos + ks.length) (i + n) ls rest →
      Entries c cache f pos i (⟨entry ks.length n, v⟩ :: ls) (ks ++ rest)

variable {c : Coding} {cache : Slots} {ls : List GreenWrites.Look} {f : File}
  {d : Decoded} {ks : List Nat} {fixed pos i last : Nat}

theorem legal (small : Steps.Small c) (a : Symbols c f pos i ks last) :
    ∀ k ∈ ks, k < cacheSize c.cacheBits := by
  induction a with
  | nil => simp
  | @cons pos i j k ks last h tail ih =>
    intro q hq
    rcases List.mem_cons.mp hq with eq | mem
    · subst q
      unfold code at h
      have bound := small.green h
      omega
    · exact ih q mem

theorem parse (small : Steps.Small c) (r : Entries c cache f pos i ls ks) :
    GreenWrites.Calls c cache ls ks ∧ Symbols c f pos i ks (i + width ls) := by
  induction r with
  | nil => exact ⟨.nil, .nil⟩
  | @cons pos i part v n ls rest p ht present first later ih =>
    refine ⟨.cons p ht present (legal small first) ih.1, ?_⟩
    rw [width, (GreenLookup.tag part.length n ht).2, ← Nat.add_assoc]
    exact GreenFile.append first ih.2

theorem delivered (small : Steps.Small c) (r : Entries c cache f d.pixels.size i ls ks)
    (stored : Stores c d cache) (fit : GreenCache.Fits fixed c.cacheBits cache)
    (size : d.cache.size = cacheSize c.cacheBits) (room : d.pixels.size + ks.length ≤ c.w * c.h)
    (out : List Nat) (spare : ks.length + 2 ≤ out.length) :
    let buf := GreenWrites.run cache ls out
    let next := emitAll c d ks
    next.cache = d.cache ∧ words next = words d ++ (buf.take ks.length).map (GreenCache.restore fixed) ∧
      buf.drop (ks.length + 2) = out.drop (ks.length + 2) ∧
      ∀ remaining, readRest c (ks.length + remaining) d f i =
        readRest c remaining next f (i + width ls) := by
  obtain ⟨calls, file⟩ := parse small r
  obtain ⟨same, pixels⟩ := GreenHits.series stored size (active calls)
  obtain ⟨left, form, values, len, unchanged⟩ := GreenWrites.written calls fit stored out spare
  refine ⟨same, pixels.trans (congrArg (words d ++ ·) values.symm), ?_, GreenFile.rest file rfl room⟩
  have full := congrArg List.length values
  rw [List.length_map, colors, List.length_map] at full
  change (GreenWrites.run cache ls out).drop _ = _
  conv => lhs; rw [form]
  rw [List.drop_append, full, List.drop_eq_nil_of_le (by omega), List.nil_append,
    Nat.add_sub_cancel_left, unchanged]
/-- info: 'Kotsubu.Spec.Vp8l.GreenRun.legal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms legal

/-- info: 'Kotsubu.Spec.Vp8l.GreenRun.parse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parse

/-- info: 'Kotsubu.Spec.Vp8l.GreenRun.delivered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms delivered

end Kotsubu.Spec.Vp8l.GreenRun
