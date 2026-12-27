import Spec.Vp8DrawnParts
import Spec.Vp8DrawnEdges
import Spec.Vp8DrawnFrame
import Spec.Vp8HeadersAndModes

/-! # From single proofs to finished rows

`Shown` has one condition for each thing that z3 or CBMC proves about our reader, with the names of these proofs.
From them follows what `Follows` asks for, and so the finished rows are right. -/

namespace Kotsubu.Spec.Vp8.Drawn

open Sides Smoothed

/-- Everything that our reader had while it drew a frame: one plane, and what it knew about each macroblock -/
structure Reading extends Run where
  light : Nat → Changes
  blue : Nat → Changes
  red : Nat → Changes
  settings : Nat → Settings
  /-- What smooth_inner() and smooth_outer() do at one place of an edge -/
  seam : Limits → (outer : Bool) → Segment → Segment

/-- What z3 proves about drawing macroblock i of this plane from these sides -/
def Reading.draws (r : Reading) (p : Plane) (frame : Frame) (i : Nat) : Prop :=
  let mb := frame.mbs[i]!
  let steps := frame.header.steps mb.segment
  let s := r.given i
  let up := i / frame.w != 0
  let side := i % frame.w != 0
  let color (levels : Array Levels) (m : Changes) := ColorParts steps mb.uvMode levels up side (fun k => s.above (i % frame.w) k) (fun k => s.left k) s.corner m (r.drawn i)
  (p = Drawn.light → LightAt frame.w i steps mb frame.residues[i]! s (r.light i) (r.drawn i)) ∧
    (p = Drawn.blue → color frame.residues[i]!.u (r.blue i)) ∧ (p = Drawn.red → color frame.residues[i]!.v (r.red i))

structure Shown (p : Plane) (frame : Frame) (r : Reading) : Prop where
  /-- CBMC: the sides of each macroblock -/
  sides : ∀ i, i < frame.w * frame.h → SameSides p.n frame.w i (r.given i) (Sides.sides p.n frame.w (planeOf p.n frame.w frame.h r.drawn) i)
  /-- CBMC: which rows are there -/
  room : (∀ i, r.first i ≤ r.first (i + 1)) ∧ ∀ i, i < frame.w * frame.h → if i / frame.w = 0 then r.first (i + 1) = 0 else r.first (i + 1) + p.n ≤ p.n * (i / frame.w)
  /-- z3: `lossy_drawn`, `lossy_small`, `lossy_small_block`, `lossy_changes`, `lossy_firsts` -/
  draws : ∀ i, i < frame.w * frame.h → r.draws p frame i
  /-- `lossy_firsts`, also for the planes of colors -/
  firsts : ∀ i, i < frame.w * frame.h → frame.mbs[i]!.yMode.isSome → ∀ out,
    inverseWht (Block.of 0 (frame.residues[i]!.y2.getD []) (frame.header.steps frame.mbs[i]!.segment).secondMean (frame.header.steps frame.mbs[i]!.segment).secondWaves).products = .ok out →
      ∀ k : Nat, k < 16 → (r.light i).firsts k = out[k]!
  /-- CBMC: `parts` has a bit for brightness only if a block of it has levels, or gets something from the block of first levels, -/
  lightPart : ∀ i, i < frame.w * frame.h → ((r.light i).any = true ↔ (∃ k : Nat, k < 16 ∧ frame.residues[i]!.y[k]! ≠ []) ∨ (frame.mbs[i]!.yMode.isSome ∧ ∃ k, k < 16 ∧ (r.light i).firsts k ≠ 0))
  /-- and one for both colors only if one of their blocks has some. -/
  colorPart : ∀ i, i < frame.w * frame.h → (r.blue i).any = (r.red i).any ∧ ((r.blue i).any = true ↔ ∃ k : Nat, k < 4 ∧ (frame.residues[i]!.u[k]! ≠ [] ∨ frame.residues[i]!.v[k]! ≠ []))
  /-- z3: `lossy_seam` -/
  seam : Seam r.seam
  /-- CBMC for what put_smoothed() gets, z3 for the limits (`lossy_limits`) -/
  settings : ∀ i, i < frame.w * frame.h →
    let s := r.settings i
    let small := frame.mbs[i]!.yMode.isNone
    let level := frame.header.filterLevelOf frame.mbs[i]!.segment small
    s.left = (level != 0 && decide (0 < i % frame.w)) ∧ s.above = (level != 0 && decide (0 < i / frame.w)) ∧
      s.inside = (level != 0 && (small || (r.light i).any || (r.blue i).any)) ∧ s.colors = !frame.header.simpleFilter ∧ s.limits = limitsFor level frame.header.sharpness frame.header.simpleFilter
  /-- z3: `lossy_placed`. CBMC: macroblock i gets to its place, and no other sample changes until the next one. -/
  memory : ∀ i, i < frame.w * frame.h → ∀ x y, x < p.n * frame.w → r.first (i + 1) ≤ y → y < p.n * (i / frame.w) + p.n →
    let s := r.settings i
    let left := p.n * (i % frame.w)
    let top := p.n * (i / frame.w)
    let there := put (fun column row => r.drawn i (column - left) (row - top)) p.n left top (.make (p.n * frame.w) (p.n * frame.h) (r.memory i))
    r.memory (i + 1) x y = (if p.n = 8 && !s.colors then there else smoothAll (r.seam s.limits) p.n left top (edges p.n s.left s.above s.inside) there).at x y
  /-- The samples are bytes. -/
  bytes : (∀ i x y, r.drawn i x y ≤ 255) ∧ ∀ i x y, r.memory i x y ≤ 255

theorem level_le (h : Header) (segment : Nat) (small : Bool) : h.filterLevelOf segment small ≤ 63 := by
  unfold Header.filterLevelOf
  dsimp only
  split
  · decide
  · omega

/-- Where the reader smooths the edges between blocks, the definition does it, too. -/
theorem inside_right {p : Plane} {frame : Frame} {r : Reading} (s : Shown p frame r) {f : File} {t : Tag} (e : readFrame f t = .ok frame) (size : frame.residues.size = frame.w * frame.h)
    {i : Nat} (hi : i < frame.w * frame.h) {out : Array Int} (y2 : frame.residues[i]!.y2.isSome = frame.mbs[i]!.yMode.isSome)
    (wht : frame.mbs[i]!.yMode.isSome → inverseWht (Block.of 0 (frame.residues[i]!.y2.getD []) (frame.header.steps frame.mbs[i]!.segment).secondMean
      (frame.header.steps frame.mbs[i]!.segment).secondWaves).products = .ok out) :
    (frame.mbs[i]!.yMode.isNone || (r.light i).any || (r.blue i).any) = (frame.filtered i).inner := by
  have complete := frame_complete e i (by omega)
  have light := s.lightPart i hi
  have color := (s.colorPart i hi).2
  have firsts := s.firsts i hi
  unfold Frame.filtered
  dsimp only
  generalize frame.residues[i]! = residue at *
  generalize frame.mbs[i]! = mb at *
  have some_plane {levels : Array Levels} {n : Nat} (h : levels.size = n) : (levels.any fun l => !l.isEmpty) = true ↔ ∃ k : Nat, k < n ∧ levels[k]! ≠ [] := by
    rw [Array.any_eq_true]
    subst h
    constructor
    · rintro ⟨k, hk, a⟩
      exact ⟨k, hk, by rw [getElem!_pos levels k hk]; simpa using a⟩
    · rintro ⟨k, hk, a⟩
      exact ⟨k, hk, by rw [getElem!_pos levels k hk] at a; simpa using a⟩
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, light, color, Array.any_eq_true, List.any_cons, List.any_nil, Bool.or_false]
  by_cases small : mb.yMode.isNone
  · simp [small]
  · have large : mb.yMode.isSome := by cases h : mb.yMode <;> simp [h] at small ⊢
    have wht := wht large
    have edges := Places.inner_edges_of complete.y2 (Places.second_steps frame.header mb.segment).1 (Places.second_steps frame.header mb.segment).2 wht
    have second : (∃ k, k < 16 ∧ (r.light i).firsts k ≠ 0) ↔ residue.y2.getD [] ≠ [] := by
      rw [← edges]
      constructor <;> rintro ⟨k, hk, a⟩ <;> exact ⟨k, hk, by simpa [firsts large out wht k hk] using a⟩
    rw [second]
    have y := some_plane complete.y
    have u := some_plane complete.u
    have v := some_plane complete.v
    have y0 : (residue.y2.toArray.any fun l => !l.isEmpty) = true ↔ residue.y2.getD [] ≠ [] := by
      cases h : residue.y2 <;> simp [h]
    simp only [Array.any_eq_true] at y u v y0
    simp only [y, u, v, y0, small, large, true_and, false_or, Bool.false_eq_true]
    constructor
    · rintro ((a | a) | ⟨k, hk, a | a⟩)
      · exact .inr (.inl a)
      · exact .inl a
      · exact .inr (.inr (.inl ⟨k, hk, a⟩))
      · exact .inr (.inr (.inr ⟨k, hk, a⟩))
    · rintro (a | a | ⟨k, hk, a⟩ | ⟨k, hk, a⟩)
      · exact .inl (.inr a)
      · exact .inl (.inl a)
      · exact .inr ⟨k, hk, .inl a⟩
      · exact .inr ⟨k, hk, .inr a⟩

/-- If a fold gives a result, each step has given one. -/
theorem fold_each {f : β → Nat → Read β} {init : β} : ∀ {n : Nat} {b : β}, (List.range n).foldlM f init = .ok b → ∀ i, i < n → ∃ a c, f a i = .ok c := by
  intro n
  induction n with
  | zero => intro _ _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro b h i hi
    obtain ⟨a, first, last⟩ := Places.does_last h
    by_cases here : i = n
    · subst here; exact ⟨a, b, last⟩
    · exact ih first i (by omega)

theorem light_drawn {f : File} {t : Tag} {frame : Frame} {video : Video} (ht : readTag f = .ok t) (hf : readFrame f t = .ok frame) (hv : readVp8 f = .ok video) :
    ∃ canvas, frame.draw 16 drawY = .ok canvas := by
  unfold readVp8 at hv
  simp only [bind, Except.bind, ht, hf] at hv
  split at hv
  · simp at hv
  next canvas h => exact ⟨canvas, h⟩

/-- With one prediction, the definition transforms the block of first levels. -/
theorem wht_there {frame : Frame} {canvas : Canvas} (h : frame.draw 16 drawY = .ok canvas) {i : Nat} (hi : i < frame.w * frame.h) (large : frame.mbs[i]!.yMode.isSome) :
    ∃ out, inverseWht (Block.of 0 (frame.residues[i]!.y2.getD []) (frame.header.steps frame.mbs[i]!.segment).secondMean
      (frame.header.steps frame.mbs[i]!.segment).secondWaves).products = .ok out := by
  obtain ⟨a, c, one⟩ := fold_each h i hi
  dsimp only at one
  unfold drawY at one
  split at one
  · simp only [bind, Except.bind] at one
    split at one
    · simp at one
    next out hout => exact ⟨out, hout⟩
  · next none => rw [none] at large; simp at large

theorem put_small {n x y w h : Nat} {samples : Nat → Nat → Nat} {memory : Nat → Nat → Nat} (a : ∀ c r, samples c r ≤ 255) (b : ∀ c r, memory c r ≤ 255) :
    Bytes (put samples n x y (.make w h memory)) := by
  intro c r
  by_cases inside : c < w ∧ r < h
  · change (Grid.make w h fun column row => if x ≤ column ∧ column < x + n ∧ y ≤ row ∧ row < y + n then samples column row else (Grid.make w h memory).at column row).at c r ≤ 255
    rw [at_make _ inside.1 inside.2]
    split
    · exact a c r
    · rw [at_make _ inside.1 inside.2]; exact b c r
  · rw [at_outside _ inside]; decide

/-- **What z3 and CBMC prove one by one is what `Follows` asks for.** -/
theorem follows {p : Plane} (k : p.known) {f : File} {t : Tag} {frame : Frame} {video : Video} (ht : readTag f = .ok t) (hf : readFrame f t = .ok frame) (hv : readVp8 f = .ok video)
    {r : Reading} (s : Shown p frame r) : Follows p frame r.toRun := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, levels⟩ := Places.headers_and_modes f t 0 frame ht hf
  obtain ⟨_, size, _, gives⟩ := levels
  have pos : 0 < p.n := by have := k.size; omega
  refine ⟨s.sides, fun i hi canvas next hw hh near e => ?_, fun i hi x y hx there above => ?_, s.room⟩
  · have draws := s.draws i hi
    have complete := frame_complete hf i (by omega)
    rcases k with rfl | rfl | rfl
    · exact light_parts complete.y (draws.1 rfl) hi hw hh near e
    · exact color_parts (draws.2.1 rfl) hi hw hh near e
    · exact color_parts (draws.2.2 rfl) hi hw hh near e
  · rw [s.memory i hi x y hx there above]
    obtain ⟨left, top, inside, colors, limits⟩ := s.settings i hi
    unfold putOne
    dsimp only
    rw [colors, Bool.not_not]
    by_cases flat : frame.header.simpleFilter = true ∧ p.n = 8
    · rw [if_pos (by simp [flat]), if_pos (by simp [flat])]
    · rw [if_neg (by simpa [and_comm] using flat), if_neg (by simpa using flat)]
      obtain ⟨canvas, drawn⟩ := light_drawn ht hf hv
      have inner : (frame.mbs[i]!.yMode.isNone || (r.light i).any || (r.blue i).any) = (frame.filtered i).inner := by
        by_cases large : frame.mbs[i]!.yMode.isSome
        · obtain ⟨out, wht⟩ := wht_there drawn hi large
          exact inside_right s hf size hi (gives i hi).2.1 fun _ => wht
        · exact inside_right (out := #[]) s hf size hi (gives i hi).2.1 fun yes => absurd yes large
      rw [inner] at inside
      have zero (a : Nat) : decide (0 < p.n * a) = decide (0 < a) := by
        by_cases h : a = 0
        · subst h; simp
        · have : 0 < p.n * a := Nat.mul_pos pos (Nat.pos_of_ne_zero h)
          simp [this, Nat.pos_of_ne_zero h]
      rw [smoothing_right s.seam frame.header.simpleFilter frame.header.sharpness p.n (p.n * (i % frame.w)) (p.n * (i / frame.w)) (frame.filtered i) (level_le _ _ _)
        (by rw [zero]; exact left) (by rw [zero]; exact top) inside limits (put_small (fun c r' => s.bytes.1 _ _ _) (s.bytes.2 i))]

/-- For each file that the definition reads: if z3 and CBMC are right about a run, the finished rows have the samples of the definition. -/
def RowsRight : Prop :=
  ∀ (f : File) (t : Tag) (frame : Frame) (video : Video), readTag f = .ok t → readFrame f t = .ok frame → readVp8 f = .ok video →
    ∀ p, p = Drawn.light ∨ p = Drawn.blue ∨ p = Drawn.red → ∀ r, Shown p frame r → ∀ rows, 0 < rows → rows ≤ frame.h →
      ∀ x y, x < (p.shown video).w → y < (p.shown video).h → r.first (rows * frame.w) ≤ y → y < finished p.n frame.h rows →
        (p.shown video).at x y = .ofNat (r.memory (rows * frame.w) x y)

theorem rows_right : RowsRight := by
  intro f t frame video ht hf hv p k r s
  exact samples_right f t frame video ht hf hv p k r.toRun (follows k ht hf hv s)

/-- info: 'Kotsubu.Spec.Vp8.Drawn.rows_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rows_right

end Kotsubu.Spec.Vp8.Drawn
