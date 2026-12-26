import Spec.WriterFinish

/-! # The bytes between JPEG markers

add_reversed can stop when its output piece fills. Within a piece it
consumes one input byte or a prefix of a SIMD load. We allow any division
into such steps. The only restriction is that a step cannot pass over an
FF. The observer in memory/escape.h reads the original input backwards
and keeps the expected byte at one arbitrary output position. -/

namespace Kotsubu.Spec.Writer

/-- In stream order, a step ends at or before the next FF. -/
structure EscapeGroup where
  front : List UInt8
  last : UInt8
  clear : 255 ∉ front

def EscapeGroup.raw (g : EscapeGroup) := g.front ++ [g.last]

def EscapeGroup.zero (g : EscapeGroup) : List UInt8 := if g.last = 255 then [0] else []

theorem escape_append (x y : List UInt8) :
    escape (x ++ y) = escape x ++ escape y := by
  simp [escape]

private theorem no_ff {xs : List UInt8} (h : 255 ∉ xs) : escape xs = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.mem_cons, not_or] at h
    have hold : a ≠ 255 := Ne.symm h.1
    unfold escape at ih ⊢
    simp [hold, ih h.2]

theorem EscapeGroup.escaped (g : EscapeGroup) : escape g.raw = g.raw ++ g.zero := by
  rw [raw, escape_append, no_ff g.clear]
  unfold zero escape
  split <;> simp_all

structure EscapeWatch where
  read : Nat := 0
  size : Nat := 0
  value : Option UInt8 := none

/-- ESCAPE_STEP. The value is absent before this particular position
    belongs to the committed prefix. -/
def EscapeWatch.step (i : Nat) (s : EscapeWatch) (g : EscapeGroup) : EscapeWatch :=
  let stop := s.size + g.raw.length + (if g.last = 255 then 1 else 0)
  let byte := if i - s.size = g.raw.length then some 0 else g.raw[i - s.size]?
  ⟨s.read + g.raw.length, stop, if s.size ≤ i ∧ i < stop then byte else s.value⟩

def EscapeWatch.matchesAt (i : Nat) (s : EscapeWatch) (xs : List UInt8) : Prop :=
  s.read = xs.length ∧ s.size = (escape xs).length ∧ s.value = (escape xs)[i]?

private theorem step_value (i : Nat) (prior : List UInt8) (g : EscapeGroup) :
    (prior ++ g.raw ++ g.zero)[i]? =
      if prior.length ≤ i ∧ i < prior.length + g.raw.length + (if g.last = 255 then 1 else 0)
      then (if i - prior.length = g.raw.length then some 0 else g.raw[i - prior.length]?)
      else prior[i]? := by
  by_cases left : i < prior.length
  · rw [List.append_assoc, List.getElem?_append_left left, ite_eq_right (by omega)]
  have endLen : g.zero.length = if g.last = 255 then 1 else 0 := by unfold EscapeGroup.zero; split <;> rfl
  by_cases middle : i < prior.length + g.raw.length
  · rw [List.getElem?_append_left (by rw [List.length_append]; omega),
      List.getElem?_append_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
  by_cases last : g.last = 255 ∧ i = prior.length + g.raw.length
  · rw [List.getElem?_append_right (by rw [List.length_append]; omega), List.length_append,
      ite_eq_left (by rw [ite_eq_left last.1]; omega), ite_eq_left (by omega),
      show i - (prior.length + g.raw.length) = 0 by omega, EscapeGroup.zero, ite_eq_left last.1]
    rfl
  · have after : prior.length + g.raw.length + (if g.last = 255 then 1 else 0) ≤ i := by
      split
      · rename_i ff
        apply Nat.le_of_not_gt
        intro bad
        exact last ⟨ff, by omega⟩
      · omega
    rw [List.getElem?_eq_none (by simp only [List.length_append, endLen]; omega),
      ite_eq_right (by omega), List.getElem?_eq_none (by omega)]

theorem EscapeWatch.keeps {i : Nat} {s : EscapeWatch} {xs : List UInt8}
    (h : s.matchesAt i xs) (g : EscapeGroup) :
    (s.step i g).matchesAt i (xs ++ g.raw) := by
  obtain ⟨r, n, byte⟩ := h
  have length : g.zero.length = if g.last = 255 then 1 else 0 := by unfold EscapeGroup.zero; split <;> rfl
  simp only [matchesAt, step, escape_append, EscapeGroup.escaped, ← List.append_assoc, List.length_append,
    r, n, byte, length, step_value, true_and]

def watched (i : Nat) (gs : List EscapeGroup) : EscapeWatch :=
  gs.foldl (EscapeWatch.step i) {}

theorem watched_bytes (i : Nat) (gs : List EscapeGroup) :
    (watched i gs).matchesAt i (gs.flatMap EscapeGroup.raw) := by
  suffices ∀ (s : EscapeWatch) (xs : List UInt8), s.matchesAt i xs →
      (gs.foldl (EscapeWatch.step i) s).matchesAt i (xs ++ gs.flatMap EscapeGroup.raw) from
    this {} [] ⟨rfl, rfl, by simp [escape]⟩
  induction gs with
  | nil => simp
  | cons g gs ih =>
    intro s xs h
    rw [List.foldl_cons, List.flatMap_cons, ← List.append_assoc]
    exact ih _ _ (EscapeWatch.keeps h g)

/-- Each successful call consumes a suffix of the remaining input in
    reverse order. Concatenating the steps over all calls consumes the
    whole original input. -/
theorem escape_piece (before now : List UInt8) :
    escape (before ++ now).reverse = escape now.reverse ++ escape before.reverse := by
  rw [List.reverse_append, escape_append]

theorem escaped_output {input out : List UInt8} (steps : List EscapeGroup)
    (source : steps.flatMap EscapeGroup.raw = input.reverse)
    (size : out.length = (watched 0 steps).size)
    (same : ∀ i < out.length, out[i]? = (watched i steps).value) :
    out = escape input.reverse := by
  rw [← source]
  have lengths := size.trans (watched_bytes 0 steps).2.1
  apply List.ext_getElem?
  intro i
  by_cases h : i < out.length
  · exact (same i h).trans (watched_bytes i steps).2.2
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end Kotsubu.Spec.Writer
