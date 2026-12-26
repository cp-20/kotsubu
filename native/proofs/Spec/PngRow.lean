import Spec.BmpLevels
import Spec.DeflatePlaces
import Spec.PngInfo
import Spec.PngRepeat

/-! # From the bytes of a row to its pixels

A row has two steps in png-reader.c. It takes back what the filter has done, from left to right, and
then it makes a pixel with 8 bits for each number out of the samples. `FilterStatement` and
`PaintStatement` say what both have to give, for a row of any width: one is about any byte, and the
other one about the samples of any pixel. -/

namespace Kotsubu.Spec.Png.Places

/- ---- Filters ---- -/

/-- Byte number k of a restored row, from the byte of the file and three bytes that are restored: the
    one a pixel to the left, the one above, and the one above to the left. In front of the first pixel
    they are 0. This is all that a loop has to remember. -/
def restoredByte (filter step : Nat) (raw above row : File) (k : Nat) : UInt8 :=
  let left (bytes : File) : Nat := if k < step then 0 else (bytes.get! (k - step)).toNat
  ((raw.get! k).toNat + taken filter (left row) (above.get! k).toNat (left above)).toUInt8

/-- A row is the restored one if and only if each of its bytes comes from the three before it. -/
def FilterStatement : Prop :=
  ∀ (filter step : Nat) (raw above row : File), 0 < step → row.size = raw.size →
    (row = unfilter filter step raw above ↔ ∀ k, k < raw.size → row.get! k = restoredByte filter step raw above row k)

/- ---- Colors ---- -/

/-- The nearest level for a sample when there is no gamma. With 16 bits it is v / 257, and that never
    lies in the middle of two levels. -/
def plainLevel (depth v : Nat) : UInt8 := (if depth = 16 then (v + 128) / 257 else v).toUInt8

/-- The pixel for these samples. `levels` is the table for a gamma, or plainLevel. A color table has
    values with 8 bits, and so has this table then. -/
def Info.paint (i : Info) (levels : Nat → UInt8) (samples : List Nat) : Color :=
  let pixel (r g b : Nat) (a : UInt8) : Color := ⟨levels r, levels g, levels b, a⟩
  let usual : UInt8 := if i.key = some samples then 0 else 255
  if i.entries ≠ 0 then
    let c := i.table (samples.headD 0)
    pixel c.r.toNat c.g.toNat c.b.toNat c.a
  else match i.type, samples with
    | 0, [y] => pixel y y y usual
    | 2, [r, g, b] => pixel r g b usual
    | 4, [y, a] => pixel y y y (plainLevel i.depth a)
    | 6, [r, g, b, a] => pixel r g b (plainLevel i.depth a)
    | _, _ => ⟨0, 0, 0, 0⟩

/-- The table has the nearest level for each value. Without a gamma this is proven. With one it is taken as
    given, because the reader calculates the table with pow(), and a test compares all entries. -/
def LevelsRight (l : Look) (levels : Nat → UInt8) : Prop :=
  let largest := if l.header.depth = 16 then 65535 else 255
  ∀ v, v ≤ largest → levels v = nearest (l.amount v largest)

/-- If the reader knows the same about the samples as the definition, each pixel is the nearest one: every
    number is the nearest of 256 levels. The color of a transparent pixel doesn't matter. -/
def PaintStatement : Prop :=
  ∀ (i : Info) (l : Look) (levels : Nat → UInt8) (samples : List Nat),
    i.Shows l → (∃ n depths, (n, l.header.type, depths) ∈ colorTypes ∧ l.header.depth ∈ depths) →
    (l.header.type = .indexed → i.entries ≠ 0) → (l.header.type = .gray → l.header.depth < 8 → i.entries ≠ 0) →
    LevelsRight l levels → samples.length = l.header.type.samples → (∀ v ∈ samples, v < 2 ^ l.header.depth) →
    (i.paint levels samples).same (l.light l.amount samples).color = true

/-- Without a gamma, the plain levels are the right ones. -/
def PlainStatement : Prop := ∀ l : Look, l.exponent = none → LevelsRight l (plainLevel l.header.depth)

/- ---- Examples ---- -/

private def raw : File := ⟨#[1, 2, 3, 4, 5, 250]⟩
private def up : File := ⟨#[9, 9, 9, 8, 9, 7]⟩
private def each (filter step : Nat) (row : File) : Bool :=
  (List.range raw.size).all fun k => row.get! k == restoredByte filter step raw up row k

#guard (List.range 5).all fun filter => each filter 3 (unfilter filter 3 raw up)
-- With the byte next to it instead of the one a pixel to the left, it is another row.
#guard [1, 3, 4].all fun filter => !each filter 3 (unfilter filter 1 raw up)

private def seen (depth type : UInt8) (samples : List Nat) (key : List UInt8 := []) (level : Nat → UInt8 := plainLevel depth.toNat) : Option (Color × Color) :=
  let data : File := ⟨#[0, 0, 0, 1, 0, 0, 0, 1, depth, type, 0, 0, 0]⟩
  let cs : List Chunk := [⟨"IHDR", data⟩, ⟨"tRNS", ⟨key.toArray⟩⟩, ⟨"IDAT", .empty⟩]
  match readInfo cs, header data with
  | .ok i, .ok h => (look h cs).toOption.map fun l => (i.paint level samples, (l.light l.amount samples).color)
  | _, _ => none

private def fits (pair : Option (Color × Color)) : Bool := pair.any fun (a, b) => a.same b

-- 16 bits: 128 is still level 0, and 129 is level 1.
#guard fits (seen 16 0 [128]) && fits (seen 16 0 [129]) && fits (seen 16 6 [0, 40000, 65535, 32896])
#guard (seen 16 0 [128]).map (·.1.r) == some 0 && (seen 16 0 [129]).map (·.1.r) == some 1
-- The upper byte alone isn't the nearest level.
#guard !fits (seen 16 0 [129] (level := fun v => (v / 256).toUInt8))
-- A key with 16 bits only hides the pixel with exactly these samples.
#guard fits (seen 16 2 [1, 2, 3] [0, 1, 0, 2, 0, 3]) && (seen 16 2 [1, 2, 3] [0, 1, 0, 2, 0, 3]).map (·.1.a) == some 0
#guard fits (seen 16 2 [1, 2, 4] [0, 1, 0, 2, 0, 3]) && (seen 16 2 [1, 2, 4] [0, 1, 0, 2, 0, 3]).map (·.1.a) == some 255
#guard (List.range 4).all fun v => fits (seen 2 0 [v]) && fits (seen 2 0 [v] [0, 2])

/- ---- The filters give this row, and no other ---- -/

/-- Only bytes in front of this one matter. -/
theorem restoredByte_same {filter step : Nat} {raw above a b : File} {k : Nat} (some : 0 < step)
    (same : ∀ j, j < k → a.get! j = b.get! j) : restoredByte filter step raw above a k = restoredByte filter step raw above b k := by
  unfold restoredByte
  by_cases first : k < step
  · simp only [ite_eq_left first]
  · simp only [ite_eq_right first]
    rw [same (k - step) (by omega)]

theorem unfiltered {filter step : Nat} (raw above : File) (some : 0 < step) :
    ∀ k, k < raw.size → (unfilter filter step raw above).get! k = restoredByte filter step raw above (unfilter filter step raw above) k := by
  have done := by_byte (fun row x =>
      let i := row.size
      let left (bytes : ByteArray) : Nat := if i < step then 0 else (bytes.get! (i - step)).toNat
      row.push (x.toNat + taken filter (left row) (above.get! i).toNat (left above)).toUInt8)
    raw (fun i row => row.size = i ∧ ∀ k, k < i → row.get! k = restoredByte filter step raw above row k)
    ⟨rfl, fun k h => absurd h (Nat.not_lt_zero k)⟩ (by
      rintro i inside row ⟨size, before⟩
      refine ⟨by simp [size], fun k h => ?_⟩
      dsimp only
      have old (b : UInt8) (j : Nat) (hj : j < i) : (row.push b).get! j = row.get! j := by
        rw [Streams.get_push, ite_eq_right (by omega)]
      by_cases last : k = row.size
      · rw [restoredByte_same some (b := row) fun j hj => old _ j (by omega), Streams.get_push, ite_eq_left last]
        subst last
        simp only [restoredByte, size, ReadFacts.get_at inside]
      · rw [restoredByte_same some (b := row) fun j hj => old _ j (by omega), old _ k (by omega)]
        exact before k (by omega))
  exact done.2

theorem filter_statement : FilterStatement := by
  intro filter step raw above row some size
  refine ⟨fun same => by subst same; exact unfiltered raw above some, fun each => ?_⟩
  have all := unfiltered (filter := filter) raw above some
  have same : ∀ k, k < raw.size → row.get! k = (unfilter filter step raw above).get! k := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro h
      rw [each k h, all k h]
      exact restoredByte_same some fun j hj => ih j hj (by omega)
  have length := restored_size filter step raw above
  apply ByteArray.ext
  apply Array.ext
  · exact size.trans length.symm
  · intro k h h'
    have here := same k (by rw [← size]; exact h)
    rw [ReadFacts.get_at (show k < row.size from h), ReadFacts.get_at (show k < (unfilter filter step raw above).size from h')] at here
    exact here

/- ---- Levels ---- -/

open Bmp.Places (rounded nearest_byte faded)

/-- The nearest level of a sample, without a gamma -/
theorem plain_nearest {depth v : Nat} (deep : depth = 16 ∧ v ≤ 65535 ∨ depth ≠ 16 ∧ v ≤ 255) :
    plainLevel depth v = nearest ((v : Rat) * 255 / (if depth = 16 then 65535 else 255 : Nat)) := by
  rcases deep with ⟨rfl, few⟩ | ⟨other, few⟩
  · rw [ite_eq_left rfl, rounded (by decide) few, plainLevel, ite_eq_left rfl]
    congr 1; omega
  · rw [ite_eq_right other, rounded (by decide) few, plainLevel, ite_eq_right other]
    congr 1; omega

theorem amount_plain {l : Look} (none' : l.exponent = none) (v m : Nat) : l.amount v m = (v : Rat) * 255 / m := by
  simp only [Look.amount, none', Option.map_none, Option.getD_none]
  rw [Rat.div_def, Rat.div_def]; grind

theorem plain_statement : PlainStatement := by
  intro l no v few
  rw [amount_plain no]
  refine plain_nearest ?_
  by_cases deep : l.header.depth = 16
  · rw [ite_eq_left deep] at few; exact .inl ⟨deep, few⟩
  · rw [ite_eq_right deep] at few; exact .inr ⟨deep, few⟩

/- ---- The pixel for some samples ---- -/

theorem kind_is {n : Nat} {type : ColorType} (known : (colorTypes.lookup n).map Prod.fst = some type) :
    n = 0 ∧ type = .gray ∨ n = 2 ∧ type = .color ∨ n = 3 ∧ type = .indexed ∨ n = 4 ∧ type = .grayAlpha ∨ n = 6 ∧ type = .colorAlpha := by
  match n, known with
  | 0, h | 2, h | 3, h | 4, h | 6, h => cases h; simp
  | 1, h | 5, h => cases h
  | n + 7, h => simp [colorTypes, List.lookup] at h

theorem amount_none (l : Look) (m : Nat) : l.amount 0 m = 0 := by
  have zero : ((0 : Nat) : Rat) / m = 0 := by rw [Rat.div_def]; grind
  simp only [Look.amount, zero]
  cases l.exponent with
  | none => exact Rat.mul_zero _
  | some e => simp only [Option.map_some, Option.getD_some, power]; rw [ite_eq_left (by decide)]; exact Rat.mul_zero _

/-- A sample with few bits stands for the value of a byte. -/
theorem amount_few (l : Look) {k m n : Nat} (whole : m * n = 255) : l.amount k m = l.amount (k * n) 255 := by
  have some : (m : Rat) * n = 255 := by rw [← Rat.natCast_mul, whole]; rfl
  have hm : (m : Rat) ≠ 0 := by intro h; rw [h] at some; grind
  have same : (k : Rat) / m = ((k * n : Nat) : Rat) / (255 : Nat) := by
    rw [Rat.natCast_mul, Rat.div_def, Rat.div_def]
    have : (n : Rat) = 255 * (m : Rat)⁻¹ := by rw [← some]; grind
    rw [this]; grind
  simp only [Look.amount, same]

/-- Colors that are the nearest levels, with the alpha of the definition, are the pixel. -/
theorem faded_as {r g b a : Rat} {c : Color} (hr : c.r = nearest r) (hg : c.g = nearest g) (hb : c.b = nearest b) (ha : c.a = nearest a) :
    c.same ((Light.solid r g b).fade a).color = true := by
  obtain ⟨_, _, _, _⟩ := c
  subst hr hg hb ha
  exact faded ..

theorem usual_alpha (hidden : Prop) [Decidable hidden] : (if hidden then (0 : UInt8) else 255) = nearest (if hidden then 0 else 255) := by
  split
  · exact Bmp.Places.transparent.symm
  · exact Bmp.Places.full.symm

/-- The alpha of a sample with 8 or 16 bits -/
theorem alpha_nearest {depth a : Nat} (deep : depth = 8 ∨ depth = 16) (few : a < 2 ^ depth) :
    plainLevel depth a = nearest ((a : Rat) * 255 / (2 ^ depth - 1 : Nat)) := by
  rcases deep with rfl | rfl
  · exact plain_nearest (.inr ⟨by decide, by omega⟩)
  · exact plain_nearest (.inl ⟨rfl, by omega⟩)

theorem paint_statement : PaintStatement := by
  intro i l levels samples shows known indexed few right count small
  obtain ⟨⟨_, _, depth, _⟩, kind, palette, grays, others, _, _⟩ := shows
  obtain ⟨n, depths, one, has⟩ := known
  have deep (h : l.header.type = .color ∨ l.header.type = .grayAlpha ∨ l.header.type = .colorAlpha ∨ (l.header.type = .gray ∧ ¬l.header.depth < 8)) :
      l.header.depth = 8 ∨ l.header.depth = 16 := by
    simp only [colorTypes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at one
    rcases one with ⟨-, t, rfl⟩ | ⟨-, t, rfl⟩ | ⟨-, t, rfl⟩ | ⟨-, t, rfl⟩ | ⟨-, t, rfl⟩ <;> rw [t] at h <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at has <;> simp at h <;> omega
  have level (d : l.header.depth = 8 ∨ l.header.depth = 16) (v : Nat) (h : v < 2 ^ l.header.depth) :
      levels v = nearest (l.amount v (2 ^ l.header.depth - 1)) := by
    rcases d with d | d
    · have := right v (by simp only [d]; rw [d] at h; simp; omega)
      simpa [d] using this
    · have := right v (by simp only [d]; rw [d] at h; simp; omega)
      simpa [d] using this
  have byte (small' : l.header.depth ≠ 16) (v : Nat) (h : v ≤ 255) : levels v = nearest (l.amount v 255) := by
    have := right v (by simpa [small'] using h)
    simpa [small'] using this
  rcases kind_is kind with ⟨t, type⟩ | ⟨t, type⟩ | ⟨t, type⟩ | ⟨t, type⟩ | ⟨t, type⟩
  · rw [type] at count
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp count
    have hy := small y (by simp)
    by_cases low : l.header.depth < 8
    · obtain ⟨_, table⟩ := grays type (by omega)
      have here := table y (by rw [depth]; exact hy)
      simp only [Info.paint, ite_eq_left (few type low), List.headD_cons, here, Look.light, type]
      have bits : l.header.depth = 1 ∨ l.header.depth = 2 ∨ l.header.depth = 4 := by
        simp only [colorTypes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at one
        rcases one with ⟨-, t, rfl⟩ | ⟨-, t, rfl⟩ | ⟨-, t, rfl⟩ | ⟨-, t, rfl⟩ | ⟨-, t, rfl⟩ <;> rw [type] at t <;> first | cases t | skip
        simp only [List.mem_cons, List.not_mem_nil, or_false] at has; omega
      have value : levels (y * (255 / (2 ^ i.depth - 1))).toUInt8.toNat = nearest (l.amount y (2 ^ l.header.depth - 1)) := by
        rw [depth]
        have less : y * (255 / (2 ^ l.header.depth - 1)) ≤ 255 := by
          rcases bits with d | d | d <;> rw [d] at hy ⊢ <;> simp <;> omega
        have same : (y * (255 / (2 ^ l.header.depth - 1))).toUInt8.toNat = y * (255 / (2 ^ l.header.depth - 1)) := by
          exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le less)
        rw [same, byte (by omega) _ less, amount_few l (k := y) (m := 2 ^ l.header.depth - 1) (n := 255 / (2 ^ l.header.depth - 1))]
        rcases bits with d | d | d <;> rw [d] <;> decide
      exact faded_as value value value (usual_alpha _)
    · obtain ⟨no, key⟩ := others (by rw [type]; simp) (by rw [depth]; exact fun h => low h.2)
      have y' := level (deep (.inr (.inr (.inr ⟨type, low⟩)))) y hy
      simp only [Info.paint, no, ne_eq, not_true_eq_false, ite_false, t, key, Look.light, type]
      exact faded_as y' y' y' (usual_alpha _)
  · rw [type] at count
    obtain ⟨r, g, b, rfl⟩ : ∃ r g b, samples = [r, g, b] := by
      match samples, count with
      | [r, g, b], _ => exact ⟨r, g, b, rfl⟩
    obtain ⟨no, key⟩ := others (by rw [type]; simp) (by rw [type]; simp)
    have d := deep (.inl type)
    simp only [Info.paint, no, ne_eq, not_true_eq_false, ite_false, t, key, Look.light, type]
    exact faded_as (level d r (small r (by simp))) (level d g (small g (by simp))) (level d b (small b (by simp))) (usual_alpha _)
  · rw [type] at count
    obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp count
    have table := palette type k (by rw [depth]; exact small k (by simp))
    have low : l.header.depth ≠ 16 := by
      simp only [colorTypes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at one
      rcases one with ⟨-, t, rfl⟩ | ⟨-, t, rfl⟩ | ⟨-, t, rfl⟩ | ⟨-, t, rfl⟩ | ⟨-, t, rfl⟩ <;> rw [type] at t <;> first | cases t | skip
      simp only [List.mem_cons, List.not_mem_nil, or_false] at has; omega
    have fits (b : UInt8) := byte low b.toNat (by have := b.toNat_lt; omega)
    simp only [Info.paint, ite_eq_left (indexed type), List.headD_cons, table, Look.light, type]
    cases l.palette[k]? with
    | some c => exact faded_as (fits _) (fits _) (fits _) (nearest_byte c.a).symm
    | none =>
      have black : levels 0 = 0 := by
        rw [byte low 0 (by decide), amount_none]; exact Bmp.Places.transparent
      have dark := Bmp.Places.solid 0 0 0
      simp only [Option.getD_none, UInt8.toNat_zero, black]
      rw [show Light.solid 0 0 0 = Light.solid (0 : UInt8).toNat (0 : UInt8).toNat (0 : UInt8).toNat from rfl, dark]
      rfl
  · rw [type] at count
    obtain ⟨y, a, rfl⟩ : ∃ y a, samples = [y, a] := by
      match samples, count with
      | [y, a], _ => exact ⟨y, a, rfl⟩
    obtain ⟨no, _⟩ := others (by rw [type]; simp) (by rw [type]; simp)
    have d := deep (.inr (.inl type))
    simp only [Info.paint, no, ne_eq, not_true_eq_false, ite_false, t, Look.light, type]
    have y' := level d y (small y (by simp))
    exact faded_as y' y' y' (by rw [depth]; exact alpha_nearest d (small a (by simp)))
  · rw [type] at count
    obtain ⟨r, g, b, a, rfl⟩ : ∃ r g b a, samples = [r, g, b, a] := by
      match samples, count with
      | [r, g, b, a], _ => exact ⟨r, g, b, a, rfl⟩
    obtain ⟨no, _⟩ := others (by rw [type]; simp) (by rw [type]; simp)
    have d := deep (.inr (.inr (.inl type)))
    simp only [Info.paint, no, ne_eq, not_true_eq_false, ite_false, t, Look.light, type]
    exact faded_as (level d r (small r (by simp))) (level d g (small g (by simp))) (level d b (small b (by simp)))
      (by rw [depth]; exact alpha_nearest d (small a (by simp)))

/-- info: 'Kotsubu.Spec.Png.Places.paint_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms paint_statement
/-- info: 'Kotsubu.Spec.Png.Places.filter_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms filter_statement
/-- info: 'Kotsubu.Spec.Png.Places.plain_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms plain_statement

end Kotsubu.Spec.Png.Places
