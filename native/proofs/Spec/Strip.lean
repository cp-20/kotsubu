import Spec.StripFollowed
import Spec.GifPlacesProof
import Spec.Light

/-! # Turning a finished strip

The filter starts at a source pixel and computes a destination.
The definition of turned takes the other direction. Check both
directions, including the one-column and one-row cases. -/

namespace Kotsubu.Spec.Strip

open Followed

private theorem angles {o : Nat} (lo : 1 ≤ o) (hi : o ≤ 8) :
    o = 1 ∨ o = 2 ∨ o = 3 ∨ o = 4 ∨ o = 5 ∨ o = 6 ∨ o = 7 ∨ o = 8 := by omega

def width (w h o : Nat) := if 5 ≤ o then h else w
def height (w h o : Nat) := if 5 ≤ o then w else h

def column (x y w h o : Nat) :=
  let along := if o = 2 ∨ o = 3 ∨ o = 7 ∨ o = 8 then w - 1 - x else x
  let line := if o = 3 ∨ o = 4 ∨ o = 6 ∨ o = 7 then h - 1 - y else y
  if 5 ≤ o then line else along

def row (x y w h o : Nat) :=
  let along := if o = 2 ∨ o = 3 ∨ o = 7 ∨ o = 8 then w - 1 - x else x
  let line := if o = 3 ∨ o = 4 ∨ o = 6 ∨ o = 7 then h - 1 - y else y
  if 5 ≤ o then along else line

variable {w h o x y : Nat}

/-- The coordinates checked in place_row, before their conversion to
    a linear offset. The input limits prevent either subtraction
    from going below zero. -/
theorem translated (lo : 1 ≤ o) (hi : o ≤ 8) (hx : x < w) (hy : y < h) :
    stripWidth default default w h o = width w h o ∧
    stripHeight default default w h o = height w h o ∧
    stripColumn default default x y w h o = column x y w h o ∧
    stripRow default default x y w h o = row x y w h o ∧
    column x y w h o < width w h o ∧ row x y w h o < height w h o := by
  rcases angles lo hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stripWidth, stripHeight, stripColumn, stripRow, width, height, column, row] <;> omega

/-- Turning by a quarter turn is undone by the opposite quarter
    turn. Each of the other six operations undoes itself. -/
def undo (o : Nat) := if o = 6 then 8 else if o = 8 then 6 else o

theorem inverse (lo : 1 ≤ o) (hi : o ≤ 8) (hx : x < w) (hy : y < h) :
    let u := column x y w h o
    let v := row x y w h o
    column u v (width w h o) (height w h o) (undo o) = x ∧
    row u v (width w h o) (height w h o) (undo o) = y := by
  rcases angles lo hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [column, row, width, height, undo] <;> omega

theorem covers {u v : Nat} (lo : 1 ≤ o) (hi : o ≤ 8)
    (hu : u < width w h o) (hv : v < height w h o) :
    ∃ x y, x < w ∧ y < h ∧ column x y w h o = u ∧ row x y w h o = v := by
  refine ⟨column u v (width w h o) (height w h o) (undo o),
    row u v (width w h o) (height w h o) (undo o), ?_⟩
  rcases angles lo hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [column, row, width, height, undo] at hu hv ⊢ <;> omega

variable {α : Type} [Inhabited α] (g : Grid α)

/-- Read the output at the destination of any given source pixel. -/
theorem placed (lo : 1 ≤ o) (hi : o ≤ 8) (hx : x < g.w) (hy : y < g.h) :
    (turned o g).w = width g.w g.h o ∧ (turned o g).h = height g.w g.h o ∧
    (turned o g).at (column x y g.w g.h o) (row x y g.w g.h o) = g.at x y := by
  have a : g.w - 1 - x < g.w := by omega
  have b : g.h - 1 - y < g.h := by omega
  have c : g.w - 1 - (g.w - 1 - x) = x := by omega
  have d : g.h - 1 - (g.h - 1 - y) = y := by omega
  rcases angles lo hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [turned, column, row, width, height, GifPlaces.make_w, GifPlaces.make_h,
      GifPlaces.make_at, hx, hy, a, b, c, d]

/-- The postcondition for the completed strips at every displayed pixel. -/
theorem picture (out : Grid α) (lo : 1 ≤ o) (hi : o ≤ 8)
    (written : ∀ i j : Nat, i < g.w → j < g.h →
      out.at (stripColumn default default i j g.w g.h o).toNat
        (stripRow default default i j g.w g.h o).toNat = g.at i j)
    {u v : Nat} (hu : u < width g.w g.h o) (hv : v < height g.w g.h o) :
    out.at u v = (turned o g).at u v := by
  obtain ⟨i, j, a, b, rfl, rfl⟩ := covers lo hi hu hv
  obtain ⟨_, _, col, line, _⟩ := translated lo hi a b
  have got := written i j a b
  rw [col, line, Int.toNat_natCast, Int.toNat_natCast] at got
  rw [got, (placed g lo hi a b).2.2]

/-- The successful calls of place_row, in order. A call covers a half-open
    interval in one source row. A later call can repeat part of the row.
    At each source coordinate the postcondition says what the new image
    contains at the corresponding displayed address. -/
structure Run where
  y : Nat
  first : Nat
  stop : Nat

def Run.includes (r : Run) (i j : Nat) : Prop := j = r.y ∧ r.first ≤ i ∧ i < r.stop

/-- The initial image is unconstrained. A call changes precisely its
    strip, leaving the other places in the previous image as they were. -/
inductive Written (o : Nat) (g : Grid α) : List Run → Grid α → Prop
  | start (old) : Written o g [] old
  | place {rs old} (r : Run) (out : Grid α) (earlier : Written o g rs old)
      (pixels : ∀ i j : Nat, i < g.w → j < g.h →
        let u := (stripColumn default default i j g.w g.h o).toNat
        let v := (stripRow default default i j g.w g.h o).toNat
        (r.includes i j → out.at u v = g.at i j) ∧
        (¬r.includes i j → out.at u v = old.at u v)) :
      Written o g (r :: rs) out

theorem Written.kept {rs out} (steps : Written o g rs out)
    (hx : x < g.w) (hy : y < g.h) (seen : ∃ r ∈ rs, r.includes x y) :
    out.at (stripColumn default default x y g.w g.h o).toNat
      (stripRow default default x y g.w g.h o).toNat = g.at x y := by
  induction steps with
  | start => simp at seen
  | place r out earlier pixels ih =>
    by_cases here : r.includes x y
    · exact (pixels x y hx hy).1 here
    rw [(pixels x y hx hy).2 here]
    apply ih
    rcases seen with ⟨s, mem, ok⟩
    rcases List.mem_cons.mp mem with rfl | rest
    · exact False.elim (here ok)
    · exact ⟨s, rest, ok⟩

/-- If all source pixels have been covered, even by overlapping strips in
    an arbitrary order, every displayed pixel agrees with the definition. -/
theorem completed {rs out} (lo : 1 ≤ o) (hi : o ≤ 8) (steps : Written o g rs out)
    (all : ∀ i j, i < g.w → j < g.h → ∃ r ∈ rs, r.includes i j)
    {u v : Nat} (hu : u < width g.w g.h o) (hv : v < height g.w g.h o) :
    out.at u v = (turned o g).at u v :=
  picture g out lo hi (fun i j a b => steps.kept g a b (all i j a b)) hu hv

/-- info: 'Kotsubu.Spec.Strip.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms completed

end Kotsubu.Spec.Strip
