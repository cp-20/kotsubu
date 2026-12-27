import Spec.Vp8DrawnFrom

/-! # The conditions about our reader don't contradict each other

For each file that the definition reads, there is something that fulfils all of them. Otherwise `rows_right`
could be true because nothing is ever `Shown`. -/

namespace Kotsubu.Spec.Vp8.Drawn

open Sides Smoothed
open Terms (around)

/-- Things one after the other, where each one can depend on those before it -/
theorem one_by_one (start : α) (P : Nat → (Nat → α) → α → Prop) (same : ∀ i f g a, (∀ j, j < i → f j = g j) → P i f a → P i g a) (next : ∀ i f, ∃ a, P i f a) :
    ∀ n, ∃ f : Nat → α, ∀ i, i < n → P i f (f i) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ => start, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    obtain ⟨f, old⟩ := ih
    obtain ⟨a, new⟩ := next n f
    have before : ∀ i, i ≤ n → ∀ j, j < i → f j = (fun j => if j = n then a else f j) j := fun i hi j hj => by
      dsimp only
      rw [if_neg (by omega)]
    refine ⟨fun j => if j = n then a else f j, fun i hi => ?_⟩
    by_cases last : i = n
    · subst last
      have := same i f _ a (before i (Nat.le_refl _)) new
      dsimp only
      rwa [if_pos (rfl : i = i)]
    · have := same i f _ (f i) (before i (by omega)) (old i (by omega))
      dsimp only
      rwa [if_neg last]

/- ---- One macroblock ---- -/

/-- What a block with these numbers adds to its samples -/
def changeOf (products : Array Int) (j : Nat) : Int :=
  match inverseDct products with
  | .ok out => max (-4096) (min 4095 out[j]!)
  | .error _ => 0

theorem changed_some (products : Array Int) : Changed .many products (changeOf products) := by
  intro out h j _
  unfold changeOf
  rw [h]

theorem change_zero {products : Array Int} (size : products.size = 16) (zero : ∀ k : Nat, k < 16 → products[k]! = 0) {j : Nat} (hj : j < 16) : changeOf products j = 0 := by
  unfold changeOf
  split
  · next out h => rw [zeros_give size zero h j hj]; rfl
  · rfl

theorem nothing (first dc ac : Nat) {k : Nat} (hk : k < 16) : (Block.of first [] dc ac).products[k]! = 0 := by
  simp [Block.of, Block.products, getElem!_def, hk]

theorem numbers_zero (steps : Steps) (mb : MbHeader) (residue : Residue) (firsts : Nat → Int) {k : Nat} (empty : residue.y[k]! = []) (first : mb.yMode.isSome → firsts k = 0) :
    ∀ place : Nat, place < 16 → (numbers steps mb residue firsts k)[place]! = 0 := by
  intro place hplace
  unfold numbers
  rw [empty]
  split
  · next large =>
    rw [first large]
    have size := of_size 1 [] steps.mean steps.waves
    have old := nothing 1 steps.mean steps.waves hplace
    generalize (Block.of 1 [] steps.mean steps.waves).products = products at size old ⊢
    rw [getElem!_def] at old ⊢
    rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
    by_cases h : 0 = place
    · subst h; simp [size]
    · rw [if_neg h]; exact old
  · exact nothing 0 steps.mean steps.waves hplace

theorem numbers_size (steps : Steps) (mb : MbHeader) (residue : Residue) (firsts : Nat → Int) (k : Nat) : (numbers steps mb residue firsts k).size = 16 := by
  unfold numbers
  split
  · rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]; exact of_size _ _ _ _
  · exact of_size _ _ _ _

def firstsOf (steps : Steps) (residue : Residue) (k : Nat) : Int :=
  match inverseWht (Block.of 0 (residue.y2.getD []) steps.secondMean steps.secondWaves).products with
  | .ok out => out[k]!
  | .error _ => 0

theorem firsts_right {steps : Steps} {residue : Residue} {out : Array Int} (h : inverseWht (Block.of 0 (residue.y2.getD []) steps.secondMean steps.secondWaves).products = .ok out)
    (k : Nat) : firstsOf steps residue k = out[k]! := by
  unfold firstsOf
  rw [h]

-- Lean would look for equal terms in there.
attribute [local irreducible] predictSubblock inverseDct inverseWht around neighbours clamp255 numbers changeOf firstsOf Block.of Block.products

/-- What our reader has of the brightness of a macroblock -/
def lightOf (steps : Steps) (mb : MbHeader) (residue : Residue) (any : Bool) : Changes :=
  ⟨firstsOf steps residue, fun _ => .many, fun k => changeOf (numbers steps mb residue (firstsOf steps residue) k), any⟩

theorem light_without {steps : Steps} {mb : MbHeader} {residue : Residue} {any : Bool}
    (none : any = false → (∀ k : Nat, k < 16 → residue.y[k]! = []) ∧ (mb.yMode.isSome → ∀ k, k < 16 → firstsOf steps residue k = 0)) :
    (lightOf steps mb residue any).any = false → ∀ k j, k < 16 → j < 16 → (lightOf steps mb residue any).change k j = 0 := by
  intro h k j hk hj
  obtain ⟨empty, first⟩ := none h
  change changeOf (numbers steps mb residue (firstsOf steps residue) k) j = 0
  exact change_zero (numbers_size _ _ _ _ _) (numbers_zero _ _ _ _ (empty k hk) fun large => first large k hk) hj

theorem large_some (steps : Steps) (mb : MbHeader) (residue : Residue) (up side : Bool) (above right left : Nat → Int) (corner : Int) (any : Bool) (mode : MbMode) (large : mb.yMode = some mode)
    (none : any = false → (∀ k : Nat, k < 16 → residue.y[k]! = []) ∧ (mb.yMode.isSome → ∀ k, k < 16 → firstsOf steps residue k = 0)) :
    ∃ drawn, LightParts steps mb residue up side above right left corner (lightOf steps mb residue any) drawn ∧ ∀ c r, drawn c r ≤ 255 := by
  refine ⟨fun c r => if any then clamp255 ((around above left corner up side 16 mode)[16 * r + c]! + (lightOf steps mb residue any).change (4 * (r / 4) + c / 4) (4 * (r % 4) + c % 4))
    else (around above left corner up side 16 mode)[16 * r + c]!, ⟨fun _ _ h k _ => firsts_right h k, fun k _ => changed_some _, light_without none, ?_, ?_⟩, ?_⟩
  · intro other h c r _ _
    rw [large] at h
    injection h with h
    subst h
    rfl
  · intro h; rw [large] at h; simp at h
  · intro c r
    dsimp only
    split
    · exact clamp_le _
    · exact around_le _ _ _ _ _ _ _ _

theorem small_some (steps : Steps) (mb : MbHeader) (residue : Residue) (up side : Bool) (above right left : Nat → Int) (corner : Int) (any : Bool) (small : mb.yMode = none)
    (nothing : any = false → (∀ k : Nat, k < 16 → residue.y[k]! = []) ∧ (mb.yMode.isSome → ∀ k, k < 16 → firstsOf steps residue k = 0)) :
    ∃ drawn, LightParts steps mb residue up side above right left corner (lightOf steps mb residue any) drawn ∧ ∀ c r, drawn c r ≤ 255 := by
  let near (k : Nat) (f : Nat → Nat → Nat) := neighbours above right left corner (fun c r => (f (4 * (r / 4) + c / 4) (4 * (r % 4) + c % 4) : Int)) k
  let sample (k : Nat) (f : Nat → Nat → Nat) (j : Nat) : Nat :=
    clamp255 ((predictSubblock (near k f).1 (near k f).2.1 (near k f).2.2 mb.bModes[k]!)[j]! + (lightOf steps mb residue any).change k j)
  obtain ⟨f, blocks⟩ := one_by_one (fun _ => 0) (fun k (f : Nat → Nat → Nat) (a : Nat → Nat) => k < 16 → a = sample k f)
    (fun k f g a before h hk => by
      rw [h hk]
      have : near k f = near k g := neighbours_same hk fun c r _ _ less => by rw [before _ less]
      simp only [sample, this])
    (fun k f => ⟨sample k f, fun _ => rfl⟩) 16
  let drawn (c r : Nat) : Nat := if c < 16 ∧ r < 16 then f (4 * (r / 4) + c / 4) (4 * (r % 4) + c % 4) else 0
  refine ⟨drawn, ⟨fun _ _ h k _ => firsts_right h k, fun k _ => changed_some _, light_without nothing, ?_, ?_⟩, ?_⟩
  · intro other h; rw [small] at h; simp at h
  · intro _ k j hk hj
    have value := congrFun (blocks k hk hk) j
    have same : near k f = neighbours above right left corner (fun c r => (drawn c r : Int)) k :=
      neighbours_same hk fun c r hc hr _ => by simp only [drawn]; rw [if_pos ⟨hc, hr⟩]
    simp only [sample, same] at value
    dsimp only
    rw [← value]
    simp only [drawn]
    rw [if_pos (by omega), show 4 * ((4 * (k / 4) + j / 4) / 4) + (4 * (k % 4) + j % 4) / 4 = k by omega,
      show 4 * ((4 * (k / 4) + j / 4) % 4) + (4 * (k % 4) + j % 4) % 4 = j by omega]
  · intro c r
    simp only [drawn]
    split
    · next h =>
      obtain ⟨hc, hr⟩ := h
      rw [blocks (4 * (r / 4) + c / 4) (by omega) (by omega)]
      exact clamp_le _
    · decide

theorem light_some (steps : Steps) (mb : MbHeader) (residue : Residue) (up side : Bool) (above right left : Nat → Int) (corner : Int) :
    ∃ m drawn, LightParts steps mb residue up side above right left corner m drawn ∧ (∀ c r, drawn c r ≤ 255) ∧
      (m.any = true ↔ (∃ k : Nat, k < 16 ∧ residue.y[k]! ≠ []) ∨ (mb.yMode.isSome ∧ ∃ k, k < 16 ∧ m.firsts k ≠ 0)) := by
  have choice : ∃ any : Bool, any = true ↔ (∃ k : Nat, k < 16 ∧ residue.y[k]! ≠ []) ∨ (mb.yMode.isSome ∧ ∃ k, k < 16 ∧ firstsOf steps residue k ≠ 0) := by
    by_cases h : (∃ k : Nat, k < 16 ∧ residue.y[k]! ≠ []) ∨ (mb.yMode.isSome ∧ ∃ k, k < 16 ∧ firstsOf steps residue k ≠ 0)
    · exact ⟨true, by simp only [h]⟩
    · exact ⟨false, by simp only [h, Bool.false_eq_true]⟩
  obtain ⟨any, known⟩ := choice
  have none (h : any = false) : (∀ k : Nat, k < 16 → residue.y[k]! = []) ∧ (mb.yMode.isSome → ∀ k, k < 16 → firstsOf steps residue k = 0) := by
    have no := mt known.mpr (by rw [h]; decide)
    exact ⟨fun k hk => Classical.byContradiction fun h => no (.inl ⟨k, hk, h⟩), fun large k hk => Classical.byContradiction fun h => no (.inr ⟨large, k, hk, h⟩)⟩
  cases mode : mb.yMode with
  | some mode' =>
    obtain ⟨drawn, right, small⟩ := large_some steps mb residue up side above right left corner any mode' mode none
    exact ⟨lightOf steps mb residue any, drawn, right, small, by rw [← mode]; exact known⟩
  | none =>
    obtain ⟨drawn, right, small⟩ := small_some steps mb residue up side above right left corner any mode none
    exact ⟨lightOf steps mb residue any, drawn, right, small, by rw [← mode]; exact known⟩

theorem color_some (steps : Steps) (mode : MbMode) (levels : Array Levels) (up side : Bool) (above left : Nat → Int) (corner : Int) (any : Bool)
    (none : any = false → ∀ k : Nat, k < 4 → levels[k]! = []) :
    ∃ m drawn, ColorParts steps mode levels up side above left corner m drawn ∧ (∀ c r, drawn c r ≤ 255) ∧ m.any = any := by
  let m : Changes := ⟨fun _ => 0, fun _ => .many, fun k => changeOf (Block.of 0 levels[k]! steps.colorMean steps.colorWaves).products, any⟩
  refine ⟨m, fun c r => if any then clamp255 ((around above left corner up side 8 mode)[8 * r + c]! + m.change (2 * (r / 4) + c / 4) (4 * (r % 4) + c % 4))
    else (around above left corner up side 8 mode)[8 * r + c]!, ⟨fun k _ => changed_some _, ?_, fun _ _ _ _ => rfl⟩, ?_, rfl⟩
  · intro h k j hk hj
    change changeOf _ j = 0
    refine change_zero (of_size _ _ _ _) (fun place hplace => ?_) hj
    rw [none h k hk]
    exact nothing 0 _ _ hplace
  · intro c r
    dsimp only
    split
    · exact clamp_le _
    · exact around_le _ _ _ _ _ _ _ _

/- ---- One after the other ---- -/

theorem sides_same (n w : Nat) {a b : Nat → Samples} : ∀ i, (∀ j, j ≤ i → a j = b j) → sides n w a i = sides n w b i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro same
    simp only [sides]
    rw [ih fun j hj => same j (by omega), same (i + 1) (Nat.le_refl _)]

theorem planeOf_same (n w h : Nat) {a b : (i column row : Nat) → Nat} {i : Nat} (same : ∀ j, j < i → a j = b j) : planeOf n w h a i = planeOf n w h b i := by
  unfold planeOf
  congr 1
  funext x y
  split
  · next less => rw [same _ less]
  · rfl

/-- What our reader has of one macroblock -/
structure One where
  given : Sides
  light : Changes
  blue : Changes
  red : Changes
  drawn : (column row : Nat) → Nat

def seamOf (l : Limits) (outer : Bool) : Segment → Segment :=
  if l.rough = 0 then simpleSegment (l.edge outer)
  else if outer then mbFilter ⟨l.interior, l.edge outer, l.edge outer, l.rough - 1⟩ else subblockFilter ⟨l.interior, l.edge outer, l.edge outer, l.rough - 1⟩

theorem seam_some : Seam seamOf := by
  constructor
  · intro l outer s _ _ _ rough _
    unfold seamOf
    rw [if_neg (by omega)]
    cases outer <;> rfl
  · intro l outer s _ _ _ rough
    unfold seamOf
    rw [if_pos rough]

def settingsOf (frame : Frame) (one : Nat → One) (i : Nat) : Settings :=
  let small := frame.mbs[i]!.yMode.isNone
  let level := frame.header.filterLevelOf frame.mbs[i]!.segment small
  ⟨level != 0 && decide (0 < i % frame.w), level != 0 && decide (0 < i / frame.w), level != 0 && (small || (one i).light.any || (one i).blue.any),
    !frame.header.simpleFilter, limitsFor level frame.header.sharpness frame.header.simpleFilter⟩

/-- Put one macroblock into the picture, and smooth it. -/
def putNext (n : Nat) (frame : Frame) (one : Nat → One) (i : Nat) (memory : (x y : Nat) → Nat) : Samples :=
  let s := settingsOf frame one i
  let left := n * (i % frame.w)
  let top := n * (i / frame.w)
  let there := put (fun column row => (one i).drawn (column - left) (row - top)) n left top (.make (n * frame.w) (n * frame.h) memory)
  if n = 8 && !s.colors then there else smoothAll (seamOf s.limits) n left top (edges n s.left s.above s.inside) there

def memoryOf (n : Nat) (frame : Frame) (one : Nat → One) : Nat → (x y : Nat) → Nat
  | 0 => fun _ _ => 0
  | i + 1 => fun x y => (putNext n frame one i (memoryOf n frame one i)).at x y

theorem memory_bytes (n : Nat) (frame : Frame) (one : Nat → One) (small : ∀ i c r, (one i).drawn c r ≤ 255) : ∀ i x y, memoryOf n frame one i x y ≤ 255 := by
  intro i
  induction i with
  | zero => intro _ _; exact Nat.zero_le _
  | succ i ih =>
    intro x y
    have there := put_small (n := n) (x := n * (i % frame.w)) (y := n * (i / frame.w)) (w := n * frame.w) (h := n * frame.h) (fun c r => small i (c - n * (i % frame.w)) (r - n * (i / frame.w))) ih
    change (putNext n frame one i (memoryOf n frame one i)).at x y ≤ 255
    unfold putNext
    dsimp only
    split
    · exact there x y
    · have level := level_le frame.header frame.mbs[i]!.segment frame.mbs[i]!.yMode.isNone
      have all := all_same (fun outer s b => seam_right seam_some level frame.header.sharpness frame.header.simpleFilter outer s b)
        (fun outer s b => seam_bytes frame.header.simpleFilter outer _ s b) n (n * (i % frame.w)) (n * (i / frame.w))
        (edges n (settingsOf frame one i).left (settingsOf frame one i).above (settingsOf frame one i).inside) there
      change (smoothAll (seamOf (limitsFor _ _ _)) _ _ _ _ _).at x y ≤ 255
      rw [all.1]
      exact all.2 x y

def readingOf (n : Nat) (frame : Frame) (one : Nat → One) : Reading where
  given i := (one i).given
  drawn i := (one i).drawn
  memory := memoryOf n frame one
  first _ := 0
  light i := (one i).light
  blue i := (one i).blue
  red i := (one i).red
  settings := settingsOf frame one
  seam := seamOf

theorem light_blue : light ≠ blue := fun h => absurd (congrArg Plane.n h) (by decide)
theorem light_red : light ≠ red := fun h => absurd (congrArg Plane.n h) (by decide)

theorem blue_red : blue ≠ red := fun h => by
  have : ∀ video : Video, video.u = video.v := fun video => congrFun (congrArg Plane.shown h) video
  have := congrArg Grid.w (this ⟨0, 0, .make 0 0 fun _ _ => 0, .make 0 0 fun _ _ => 0, .make 1 0 fun _ _ => 0, none, ⟨0, 0, #[], rfl⟩, false, 0⟩)
  simp [Grid.make] at this

theorem shown_some {p : Plane} (k : p.known) (frame : Frame) : ∃ r, Shown p frame r := by
  let P (i : Nat) (f : Nat → One) (a : One) : Prop :=
    let steps := frame.header.steps frame.mbs[i]!.segment
    a.given = sides p.n frame.w (planeOf p.n frame.w frame.h fun i => (f i).drawn) i ∧ (readingOf p.n frame fun _ => a).draws p frame i ∧
      (frame.mbs[i]!.yMode.isSome → ∀ out, inverseWht (Block.of 0 (frame.residues[i]!.y2.getD []) steps.secondMean steps.secondWaves).products = .ok out →
        ∀ k : Nat, k < 16 → a.light.firsts k = out[k]!) ∧
      (a.light.any = true ↔ (∃ k : Nat, k < 16 ∧ frame.residues[i]!.y[k]! ≠ []) ∨ (frame.mbs[i]!.yMode.isSome ∧ ∃ k, k < 16 ∧ a.light.firsts k ≠ 0)) ∧
      (a.blue.any = a.red.any ∧ (a.blue.any = true ↔ ∃ k : Nat, k < 4 ∧ (frame.residues[i]!.u[k]! ≠ [] ∨ frame.residues[i]!.v[k]! ≠ []))) ∧ ∀ c r, a.drawn c r ≤ 255
  obtain ⟨one, all⟩ := one_by_one (⟨⟨fun _ _ => 0, fun _ => 0, 0⟩, ⟨fun _ => 0, fun _ => .empty, fun _ _ => 0, false⟩, ⟨fun _ => 0, fun _ => .empty, fun _ _ => 0, false⟩,
      ⟨fun _ => 0, fun _ => .empty, fun _ _ => 0, false⟩, fun _ _ => 0⟩ : One) P
    (fun i f g a before old => by
      refine ⟨?_, old.2⟩
      rw [old.1]
      exact sides_same _ _ i fun j hj => planeOf_same _ _ _ fun m hm => by rw [before m (by omega)])
    (fun i f => by
      let s := sides p.n frame.w (planeOf p.n frame.w frame.h fun i => (f i).drawn) i
      let steps := frame.header.steps frame.mbs[i]!.segment
      let some : Prop := ∃ k : Nat, k < 4 ∧ (frame.residues[i]!.u[k]! ≠ [] ∨ frame.residues[i]!.v[k]! ≠ [])
      have : Decidable some := Classical.propDecidable _
      have none (h : decide some = false) (k : Nat) (hk : k < 4) : frame.residues[i]!.u[k]! = [] ∧ frame.residues[i]!.v[k]! = [] := by
        have no : ¬some := of_decide_eq_false h
        exact ⟨Classical.byContradiction fun h => no ⟨k, hk, .inl h⟩, Classical.byContradiction fun h => no ⟨k, hk, .inr h⟩⟩
      obtain ⟨l, ld, lp, lb, la⟩ := light_some steps frame.mbs[i]! frame.residues[i]! (i / frame.w != 0) (i % frame.w != 0) (fun k => s.above (i % frame.w) k)
        (fun k => s.above (i % frame.w + 1) k) (fun k => s.left k) s.corner
      obtain ⟨u, ud, up, ub, ua⟩ := color_some steps frame.mbs[i]!.uvMode frame.residues[i]!.u (i / frame.w != 0) (i % frame.w != 0) (fun k => s.above (i % frame.w) k)
        (fun k => s.left k) s.corner (decide some) fun h k hk => (none h k hk).1
      obtain ⟨v, vd, vp, vb, va⟩ := color_some steps frame.mbs[i]!.uvMode frame.residues[i]!.v (i / frame.w != 0) (i % frame.w != 0) (fun k => s.above (i % frame.w) k)
        (fun k => s.left k) s.corner (decide some) fun h k hk => (none h k hk).2
      have colors : u.any = v.any ∧ (u.any = true ↔ some) := ⟨ua.trans va.symm, by rw [ua]; exact decide_eq_true_iff⟩
      rcases k with h | h | h
      · exact ⟨⟨s, l, u, v, ld⟩, rfl, ⟨fun _ => lp, fun e => absurd (h.symm.trans e) light_blue, fun e => absurd (h.symm.trans e) light_red⟩, lp.firsts, la, colors, lb⟩
      · exact ⟨⟨s, l, u, v, ud⟩, rfl, ⟨fun e => absurd (e.symm.trans h) light_blue, fun _ => up, fun e => absurd (h.symm.trans e) blue_red⟩, lp.firsts, la, colors, ub⟩
      · exact ⟨⟨s, l, u, v, vd⟩, rfl, ⟨fun e => absurd (e.symm.trans h) light_red, fun e => absurd (e.symm.trans h) blue_red, fun _ => vp⟩, lp.firsts, la, colors, vb⟩)
    (frame.w * frame.h)
  -- Behind the last macroblock, nothing is known about `one`.
  let only (i : Nat) : One := if i < frame.w * frame.h then one i else { one i with drawn := fun _ _ => 0 }
  have same (i : Nat) (hi : i < frame.w * frame.h) : only i = one i := if_pos hi
  have small (i c r : Nat) : (only i).drawn c r ≤ 255 := by
    dsimp only [only]
    split
    · next hi => exact (all i hi).2.2.2.2.2 c r
    · exact Nat.zero_le _
  have pos := k.size
  refine ⟨readingOf p.n frame only, ?_, ⟨fun _ => Nat.le_refl _, ?_⟩, ?_, ?_, ?_, ?_, seam_some, ?_, ?_, small, memory_bytes _ _ _ small⟩
  · intro i hi
    have := (all i hi).1
    change SameSides p.n frame.w i (only i).given _
    rw [same i hi, this, sides_same _ _ i fun j hj => planeOf_same p.n frame.w frame.h (a := fun i => (one i).drawn) (b := fun i => (only i).drawn) fun m hm => by
      rw [same m (by omega)]]
    exact ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, rfl⟩
  · intro i hi
    split
    · rfl
    · next later =>
      change 0 + p.n ≤ _
      have : p.n * 1 ≤ p.n * (i / frame.w) := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr later)
      omega
  · intro i hi
    have := (all i hi).2.1
    rw [← same i hi] at this
    exact this
  · intro i hi
    have := (all i hi).2.2.1
    rw [← same i hi] at this
    exact this
  · intro i hi
    have := (all i hi).2.2.2.1
    rw [← same i hi] at this
    exact this
  · intro i hi
    have := (all i hi).2.2.2.2.1
    rw [← same i hi] at this
    exact this
  · intro i _
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro i _ x y _ _ _
    rfl

theorem some_run : SomeRun := by
  intro f t frame video ht hf hv p k
  obtain ⟨r, s⟩ := shown_some k frame
  exact ⟨r.toRun, follows k ht hf hv s⟩

/-- info: 'Kotsubu.Spec.Vp8.Drawn.some_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms some_run

end Kotsubu.Spec.Vp8.Drawn
