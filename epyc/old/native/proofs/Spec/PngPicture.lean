import Spec.PngPut

/-! # The image read from the rows, with and without the resizer -/

namespace Kotsubu.Spec.Png.Places

open ReadFacts

theorem selected_has {s : Layout} {x y : Nat} (hx : x < s.w) (hy : y < s.h)
    {p : Pass} (hp : p ∈ passes s.interlaced) : selected s x y p = p.has x y := by
  rw [Bool.eq_iff_iff, selected, sends_iff hx hy hp]
  simp

theorem found_pass {s : Layout} {x y : Nat} (hx : x < s.w) (hy : y < s.h)
    {found : Record} (order : ∀ r ∈ found, r.1 ∈ passes s.interlaced) :
    found.find? (fun r => selected s x y r.1) = found.find? (·.1.has x y) := by
  induction found with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.find?_cons, selected_has hx hy (order r (by simp)),
      ih (fun a ha => order a (by simp [ha]))]

theorem grid_eq {f g : Nat → Nat → Light} {w h : Nat} (same : ∀ x y, x < w → y < h → f x y = g x y) :
    Grid.make w h f = Grid.make w h g := by
  have eq : (fun i : Fin (w * h) => f (i % w) (i / w)) = (fun i : Fin (w * h) => g (i % w) (i / w)) := by
    funext i
    have width : 0 < w := Nat.pos_of_ne_zero fun zero => by have := i.isLt; simp [zero] at this
    exact same _ _ (Nat.mod_lt _ width) ((Nat.div_lt_iff_lt_mul width).mpr (by rw [Nat.mul_comm h w]; exact i.isLt))
  simp only [Grid.make, eq]

theorem from_scan {l : Look} {w h : Nat} {compressed data : File} {stop : Nat} {image : Image}
    (resizing : Bool) (parts : Parts)
    (inflated : inflate compressed 0 = .ok (data, stop)) (ok : l.image w h compressed = .ok image)
    (scanned : ∀ found, allRows data w h (l.header.type.samples * l.header.depth) (passes l.header.interlaced) 0 = .ok found →
      ∃ rest, scan w h (l.header.type.samples * l.header.depth) (passes l.header.interlaced) parts = some (found, rest)) :
    read l w h resizing parts = some image := by
  rw [Look.image, bind_ok] at ok
  obtain ⟨pair, eq, ok⟩ := ok
  rw [inflated] at eq
  cases Except.ok.inj eq
  obtain ⟨found, rows, imageEq⟩ := bind_ok.mp ok
  cases pure_ok.mp imageEq
  obtain ⟨rest, done⟩ := scanned found rows
  let s : Layout := ⟨w, h, l.header.interlaced, resizing⟩
  have order : ∀ r ∈ found, r.1 ∈ passes s.interlaced := by
    intro r hr
    change r.1 ∈ passes l.header.interlaced
    rw [← (covered rows).2]
    exact List.mem_map_of_mem hr
  simp only [read, done, Option.map_some, Option.some.injEq, picture, Image.pixels.injEq]
  apply grid_eq
  intro x y hx hy
  rw [found_pass (s := s) hx hy order]
  cases found.find? (·.1.has x y) with
  | none => rfl
  | some pair => cases pair; rfl

theorem prefix_statement : PrefixStatement := by
  intro l w h resizing compressed data stop parts image inflated before enough ok
  apply from_scan resizing parts inflated ok
  intro found rows
  obtain ⟨rest, done, _⟩ := prefix_bytes _ _ _ _ _ _ _ before enough rows
  exact ⟨rest, done⟩

theorem statement : Statement := by
  intro l w h resizing compressed data stop parts image inflated whole ok
  apply from_scan resizing parts inflated ok
  intro found rows
  obtain ⟨rest, done, _⟩ := bytes _ _ _ _ _ _ _ whole rows
  exact ⟨rest, done⟩

/-- info: 'Kotsubu.Spec.Png.Places.places' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms places
/-- info: 'Kotsubu.Spec.Png.Places.statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms statement
/-- info: 'Kotsubu.Spec.Png.Places.prefix_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prefix_statement

end Kotsubu.Spec.Png.Places
