import Spec.WebpMeaning

/-! # When a lossless WebP picture is opaque

A file only gives a hint whether its picture has transparent parts. The reader in
native/vp8l-reader.c looks at the literals that its codes have, and doesn't look
at the pixels if none of these can make one transparent. `readImageStream_opaque`
at the end says that this is right.

One case is left, and the reader has to notice it while it reads: a place of the
color cache that nobody has written gives the color 0. -/

namespace Kotsubu.Spec.Vp8l

/- ---- Where the pixels come from ---- -/

/-- All symbols that a code has -/
def Code.symbols : Code → List Nat
  | symbol s => [s]
  | next zero one => zero.symbols ++ one.symbols

theorem Code.read_symbols : (code : Code) → Finds code.read (· ∈ code.symbols)
  | symbol s => .pure (by simp [symbols])
  | next zero one => .bind (.anything _) fun bit _ => by
    split
    · exact fun f i r h => by simp [symbols, read_symbols zero f i r h]
    · exact fun f i r h => by simp [symbols, read_symbols one f i r h]

/-- The color 0 is what an empty place of the cache has. -/
def nothing : Color := ⟨0, 0, 0, 0⟩

/-- All colors that a group has literals for -/
def Group.Literal (g : Group) (color : Color) : Prop :=
  ∃ green ∈ g.green.symbols, ∃ alpha ∈ g.alpha.symbols, green < 256 ∧ color.g = green.toUInt8 ∧ color.a = alpha.toUInt8

/-- All pixels so far and all colors in the cache have this property. -/
def Decoded.All (P : Color → Prop) (d : Decoded) : Prop := (∀ p ∈ d.pixels, P p) ∧ ∀ p ∈ d.cache, P p

theorem all_get {P : Color → Prop} (zero : P nothing) {a : Array Color} (all : ∀ p ∈ a, P p) (i : Nat) : P a[i]! := by
  by_cases h : i < a.size
  · rw [getElem!_pos a i h]
    exact all _ (Array.getElem_mem h)
  · rw [getElem!_neg a i h]
    exact zero

theorem push_all {P : Color → Prop} {c : Coding} {d : Decoded} (all : d.All P) {color : Color} (new : P color) : (d.push c color).All P := by
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · rcases Array.mem_push.mp hp with h | h
    · exact all.1 p h
    · exact h ▸ new
  · rcases Array.mem_or_eq_of_mem_setIfInBounds hp with h | h
    · exact all.2 p h
    · exact h ▸ new

theorem copy_all {P : Color → Prop} (zero : P nothing) (c : Coding) (distance length : Nat) (d : Decoded) (all : d.All P) :
    (d.copy c distance length).All P := by
  induction length generalizing d with
  | zero => exact all
  | succ n ih => exact ih _ (push_all all (all_get zero all.1 _))

theorem readNext_all {P : Color → Prop} (zero : P nothing) (c : Coding)
    (literal : ∀ x y, x < c.w → y < c.h → ∀ color, (c.group x y).Literal color → P color)
    (d : Decoded) (all : d.All P) (left : d.pixels.size < c.w * c.h) : Finds (readNext c d) (·.All P) := by
  have wide : 0 < c.w := by
    rcases Nat.eq_zero_or_pos c.w with h | h
    · simp [h] at left
    · exact h
  unfold readNext
  refine .bind (Code.read_symbols _) fun s green => ?_
  split
  · refine .bind (.anything _) fun red _ => .bind (.anything _) fun blue _ => .bind (Code.read_symbols _) fun a alpha => .pure ?_
    refine push_all all (literal (d.pixels.size % c.w) (d.pixels.size / c.w) (Nat.mod_lt _ wide) (Nat.div_lt_of_lt_mul left) _ ?_)
    exact ⟨s, green, a, alpha, ‹_›, rfl, rfl⟩
  split
  · refine .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => ?_
    exact .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .pure (copy_all zero c _ _ d all)
  · exact .pure (push_all all (all_get zero all.2 _))

theorem readRest_all {P : Color → Prop} (zero : P nothing) (c : Coding)
    (literal : ∀ x y, x < c.w → y < c.h → ∀ color, (c.group x y).Literal color → P color)
    (steps : Nat) (d : Decoded) (all : d.All P) : Finds (readRest c steps d) (·.All P) := by
  induction steps generalizing d with
  | zero => exact .pure all
  | succ steps ih =>
    unfold readRest
    split
    · exact .bind (readNext_all zero c literal d all ‹_›) fun e he => ih e he
    · exact .pure all

/-- Every pixel of this grid has the property. -/
def AllOf (P : Color → Prop) (p : Grid Color) : Prop := ∀ x y, x < p.w → y < p.h → P (p.at x y)

theorem place_inside {w h x y : Nat} (hx : x < w) (hy : y < h) : y * w + x < w * h :=
  calc y * w + x < y * w + w := by omega
    _ = (y + 1) * w := (Nat.succ_mul y w).symm
    _ ≤ h * w := Nat.mul_le_mul_right w hy
    _ = w * h := Nat.mul_comm h w

theorem at_make {w h : Nat} {value : Nat → Nat → Color} {x y : Nat} (hx : x < w) (hy : y < h) : (Grid.make w h value).at x y = value x y := by
  have inside := place_inside hx hy
  have column : (y * w + x) % w = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  have row : (y * w + x) / w = y := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero]
  simp [Grid.at, Grid.get?, Grid.make, hx, hy, inside, column, row]

/-- Every pixel is a literal of the group that its place has, or comes from one, or from an empty place of the cache. -/
theorem readPixels_all {P : Color → Prop} (zero : P nothing) (c : Coding)
    (literal : ∀ x y, x < c.w → y < c.h → ∀ color, (c.group x y).Literal color → P color) : Finds (readPixels c) (AllOf P) := by
  refine .bind (readRest_all zero c literal _ _ ⟨by simp, ?_⟩) fun d all => .pure fun x y hx hy => ?_
  · intro p hp
    rw [Array.mem_replicate] at hp
    exact hp.2 ▸ zero
  · rw [at_make (w := c.w) (h := c.h) hx hy]
    exact all_get zero all.1 _

/- ---- Predictions ---- -/

theorem predict_opaque (mode : Nat) {L T TR TL : Color} (l : L.a = 255) (t : T.a = 255) (tr : TR.a = 255) (tl : TL.a = 255) :
    (predict mode L T TR TL).a = 255 := by
  have mean (p q : Color) (hp : p.a = 255) (hq : q.a = 255) : (average2 p q).a = 255 := by
    simp only [average2, each, hp, hq]
    decide
  unfold predict
  split
  · rfl
  · exact l
  · exact t
  · exact tr
  · exact tl
  · exact mean _ _ (mean _ _ l tr) t
  · exact mean _ _ l tl
  · exact mean _ _ l t
  · exact mean _ _ tl t
  · exact mean _ _ t tr
  · exact mean _ _ (mean _ _ l tl) (mean _ _ t tr)
  · unfold select
    dsimp only
    split <;> assumption
  · simp only [clampAddSubtractFull, each, l, t, tl]
    decide
  · simp only [clampAddSubtractHalf, each, mean _ _ l t, tl]
    decide

/-- A prediction from opaque pixels is opaque, and so is the one of the first pixel. -/
theorem prediction_opaque (w mode : Nat) (done : Array Color) (wide : 0 < w) (all : ∀ p ∈ done, p.a = 255) :
    (prediction w mode done).a = 255 := by
  have get (i : Nat) (h : i < done.size) : done[i]!.a = 255 := by
    rw [getElem!_pos done i h]
    exact all _ (Array.getElem_mem h)
  unfold prediction
  dsimp only
  split
  · rfl
  split
  · exact get _ (by omega)
  split
  · exact get _ (by omega)
  · have : done.size ≠ w := fun h => by simp_all
    have : w ≠ 1 := fun h => by simp_all [Nat.mod_one]
    exact predict_opaque mode (get _ (by omega)) (get _ (by omega)) (get _ (by omega)) (get _ (by omega))

theorem undoPredictor_opaque (sizeBits : Nat) (modes p : Grid Color) (clear : AllOf (·.a = 0) p) :
    AllOf (·.a = 255) (undoPredictor sizeBits modes p) := by
  intro x y hx hy
  change x < p.w at hx
  change y < p.h at hy
  have wide : 0 < p.w := by omega
  have residuals : ∀ q ∈ p.values.toList, q.a = 0 := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have hi : i < p.values.size := by simpa using hi
    have size := p.size
    have row : i / p.w < p.h := Nat.div_lt_of_lt_mul (by omega)
    have same := clear (i % p.w) (i / p.w) (Nat.mod_lt _ wide) row
    have place : i / p.w * p.w + i % p.w = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i p.w
    simpa [Grid.at, Grid.get?, Nat.mod_lt _ wide, row, place, hi] using same
  have step (l : List Color) (hl : ∀ q ∈ l, q.a = 0) (done : Array Color) (all : ∀ q ∈ done, q.a = 255) :
      let result := l.foldl (init := done) fun done residual =>
        let x := done.size % p.w
        let y := done.size / p.w
        let mode := (modes.at (x / 2 ^ sizeBits) (y / 2 ^ sizeBits)).g.toNat
        done.push (add residual (prediction p.w mode done))
      (∀ q ∈ result, q.a = 255) ∧ result.size = done.size + l.length := by
    induction l generalizing done with
    | nil => exact ⟨all, rfl⟩
    | cons r l ih =>
      have next : ∀ q ∈ done.push (add r (prediction p.w ((modes.at (done.size % p.w / 2 ^ sizeBits) (done.size / p.w / 2 ^ sizeBits)).g.toNat) done)), q.a = 255 := by
        intro q hq
        rcases Array.mem_push.mp hq with h | h
        · exact all q h
        · rw [h]
          simp [add, each, hl r (by simp), prediction_opaque _ _ done wide all]
      have ⟨a, b⟩ := ih (fun q hq => hl q (by simp [hq])) _ next
      refine ⟨a, ?_⟩
      simp only [List.foldl_cons, List.length_cons]
      rw [b]
      simp
      omega
  have ⟨all, size⟩ := step p.values.toList residuals #[] (by simp)
  unfold undoPredictor
  dsimp only
  rw [at_make hx hy, ← Array.foldl_toList]
  have inside : y * p.w + x < p.values.toList.length := by simpa [p.size] using place_inside hx hy
  have get (a : Array Color) (h : ∀ q ∈ a, q.a = 255) (k : Nat) (hk : k < a.size) : a[k]!.a = 255 := by
    rw [getElem!_pos a k hk]
    exact h _ (Array.getElem_mem hk)
  exact get _ all _ (Nat.lt_of_lt_of_eq (by simpa using inside) size.symm)

/- ---- All transforms ---- -/

def Transform.isPredictor : Transform → Bool
  | predictor .. => true
  | _ => false

def Transform.isTable : Transform → Bool
  | colorIndexing .. => true
  | _ => false

/-- The literals with which a pixel of the result is always opaque. This is the list that find_opaque() makes. With a
    table there has to be nothing else. Then all numbers in the literal belong to opaque colors of the table. Without
    one, the alpha of the literal is 0 if there is a prediction, and 255 if not. -/
def OpaqueLiteral (transforms : List Transform) (color : Color) : Prop :=
  if transforms.any (·.isTable) then
    match transforms with
    | [.colorIndexing table _] => ∀ part < 2 ^ widthBits table.size,
      (table[color.g.toNat / 2 ^ (8 / 2 ^ widthBits table.size * part) % 2 ^ (8 / 2 ^ widthBits table.size)]?.getD nothing).a = 255
    | _ => False
  else color.a = if transforms.any (·.isPredictor) then 0 else 255

/-- What a transform other than a prediction or a table does with alpha -/
theorem undo_alpha (transform : Transform) (h1 : transform.isPredictor = false) (h2 : transform.isTable = false) (p : Grid Color) (a : UInt8)
    (all : AllOf (·.a = a) p) : AllOf (·.a = a) (transform.undo p) := by
  match transform, h1, h2 with
  | .color sizeBits elements, _, _ =>
    intro x y hx hy
    have same := all x y hx hy
    simp only [Transform.undo, undoColor]
    rw [at_make (w := p.w) (h := p.h) hx hy]
    exact same
  | .subtractGreen, _, _ =>
    intro x y hx hy
    have same := all x y hx hy
    change x < p.w at hx
    change y < p.h at hy
    have inside : y * p.w + x < p.values.size := by rw [p.size]; exact place_inside hx hy
    simp only [Grid.at, Grid.get?, hx, hy, and_self, ite_true, Array.getElem?_eq_getElem inside, Option.getD_some] at same
    simp only [Transform.undo, Grid.at, Grid.get?, Grid.map, hx, hy, and_self, ite_true, Array.getElem?_map,
      Array.getElem?_eq_getElem inside, Option.map_some, Option.getD_some]
    exact same

theorem undo_all_alpha (transforms : List Transform) (h1 : transforms.any (·.isPredictor) = false) (h2 : transforms.any (·.isTable) = false)
    (p : Grid Color) (a : UInt8) (all : AllOf (·.a = a) p) : AllOf (·.a = a) (transforms.foldr (fun transform p => transform.undo p) p) := by
  induction transforms with
  | nil => exact all
  | cons t rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h1 h2
    exact undo_alpha t h1.1 h2.1 _ a (ih h1.2 h2.2)

/-- The type of a transform in the file (table 1) -/
def Transform.type : Transform → Nat
  | predictor .. => 0
  | color .. => 1
  | subtractGreen => 2
  | colorIndexing .. => 3

theorem readTransform_type (w h type : Nat) (small : type < 4) : Finds (readTransform w h type) fun (transform, _) => transform.type = type := by
  unfold readTransform
  split
  · exact .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .pure rfl
  · exact .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .pure rfl
  · exact .pure rfl
  · refine .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .pure ?_
    simp only [Transform.type]
    simp_all
    omega

/-- Each type is there only once, and none that was used before. -/
theorem readTransforms_once (h steps : Nat) (used : List Nat) (w : Nat) :
    Finds (readTransforms h steps used w) fun (transforms, _) =>
      (transforms.map (·.type)).Nodup ∧ ∀ t ∈ transforms, t.type ∉ used := by
  induction steps generalizing used w with
  | zero => exact .pure ⟨by simp, by simp⟩
  | succ steps ih =>
    unfold readTransforms
    refine .bind (.anything _) fun _ _ => ?_
    split
    · exact .pure ⟨by simp, by simp⟩
    · refine .bind (readBits_small 2) fun type small => .bind (.rule _ _) fun _ new => ?_
      refine .bind (readTransform_type w h type small) fun (t, w) same => .bind (ih _ w) fun (rest, _) hr => .pure ?_
      have new : type ∉ used := by simpa using new
      dsimp only at same hr ⊢
      refine ⟨?_, fun s hs => ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, hr.1⟩
        obtain ⟨s, hs, e⟩ := List.mem_map.mp hm
        exact hr.2 s hs (by simp [e, same])
      · rcases List.mem_cons.mp hs with rfl | h
        · exact same ▸ new
        · exact fun hu => hr.2 s h (List.mem_cons_of_mem _ hu)

/-- Without a table: the predictions make opaque pixels from those without alpha, and nothing else changes it. -/
theorem undo_without_table (transforms : List Transform) (once : (transforms.map (·.type)).Nodup) (h2 : transforms.any (·.isTable) = false)
    (p : Grid Color) (all : AllOf (·.a = if transforms.any (·.isPredictor) then 0 else 255) p) :
    AllOf (·.a = 255) (transforms.foldr (fun transform p => transform.undo p) p) := by
  induction transforms with
  | nil => exact all
  | cons t rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at h2
    rw [List.map_cons, List.nodup_cons] at once
    match t, h2.1, once with
    | .predictor sizeBits modes, _, once =>
      have others : rest.any (·.isPredictor) = false := by
        rw [List.any_eq_false]
        intro s hs hp
        match s, hp with
        | .predictor b m, _ => exact once.1 (List.mem_map.mpr ⟨_, hs, rfl⟩)
      have all : AllOf (·.a = 0) p := by simpa [Transform.isPredictor] using all
      exact undoPredictor_opaque sizeBits modes _ (undo_all_alpha rest others h2.2 p 0 all)
    | .color b e, _, once =>
      exact undo_alpha (.color b e) rfl rfl _ 255 (ih once.2 h2.2 (by simpa [Transform.isPredictor] using all))
    | .subtractGreen, _, once =>
      exact undo_alpha .subtractGreen rfl rfl _ 255 (ih once.2 h2.2 (by simpa [Transform.isPredictor] using all))

/-- Each number in a row belongs to a pixel that the file has. -/
theorem readTransform_numbers (w h type : Nat) : Finds (readTransform w h type) fun (transform, inner) =>
    ∀ table side, transform = .colorIndexing table side → side = w ∧ ∀ x < w, x / 2 ^ widthBits table.size < inner := by
  unfold readTransform
  split
  · exact .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .pure fun _ _ e => by cases e
  · exact .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .pure fun _ _ e => by cases e
  · exact .pure fun _ _ e => by cases e
  · refine .bind (.anything _) fun n _ => ?_
    have size : Finds (readEntropyCodedImage (n + 1) 1) fun p => p.w = n + 1 ∧ p.h = 1 :=
      .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => readPixels_size _
    refine .bind size fun p hp => .pure fun table side e => ?_
    injection e with e1 e2
    have colors : table.size = n + 1 := by
      rw [← e1]
      simp [colorTable, p.size, hp.1, hp.2]
    refine ⟨e2.symm, fun x hx => ?_⟩
    rw [colors]
    have positive : 0 < 2 ^ widthBits (n + 1) := Nat.two_pow_pos _
    dsimp only [divRoundUp]
    rw [Nat.div_lt_iff_lt_mul positive]
    have := Nat.lt_mul_div_succ (w + 2 ^ widthBits (n + 1) - 1) positive
    rw [Nat.mul_succ, Nat.mul_comm] at this
    omega

theorem readTransforms_numbers (h steps : Nat) (used : List Nat) (w : Nat) : Finds (readTransforms h steps used w) fun (transforms, inner) =>
    ∀ table side, transforms = [.colorIndexing table side] → side = w ∧ ∀ x < w, x / 2 ^ widthBits table.size < inner := by
  cases steps with
  | zero => exact .pure fun _ _ e => by cases e
  | succ steps =>
    unfold readTransforms
    refine .bind (.anything _) fun _ _ => ?_
    split
    · exact .pure fun _ _ e => by cases e
    · refine .bind (.anything _) fun type _ => .bind (.anything _) fun _ _ => .bind (readTransform_numbers w h type) fun (t, w2) first => ?_
      have empty : Finds (readTransforms h steps (type :: used) w2) fun (rest, inner) => rest = [] → inner = w2 := by
        cases steps with
        | zero => exact .pure fun _ => rfl
        | succ steps =>
          unfold readTransforms
          refine .bind (.anything _) fun _ _ => ?_
          split
          · exact .pure fun _ => rfl
          · refine .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => ?_
            exact .bind (.anything _) fun _ _ => .pure fun e => by cases e
      refine .bind empty fun (rest, inner) he => .pure fun table side e => ?_
      injection e with e1 e2
      dsimp only at he ⊢
      rw [he e2]
      exact first table side e1

theorem readTransforms_pixels (h steps : Nat) (used : List Nat) (w : Nat) (wide : 0 < w) :
    Finds (readTransforms h steps used w) fun (_, inner) => 0 < inner := by
  induction steps generalizing used w with
  | zero => exact .pure wide
  | succ steps ih =>
    unfold readTransforms
    refine .bind (.anything _) fun _ _ => ?_
    split
    · exact .pure wide
    · refine .bind (.anything _) fun type _ => .bind (.anything _) fun _ _ => ?_
      have one : Finds (readTransform w h type) fun (_, inner) => 0 < inner := by
        unfold readTransform
        split
        · exact .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .pure wide
        · exact .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .pure wide
        · exact .pure wide
        · refine .bind (.anything _) fun n _ => .bind (.anything _) fun _ _ => .pure ?_
          have : 0 < 2 ^ widthBits (n + 1) := Nat.two_pow_pos _
          exact Nat.div_pos (by omega) this
      exact .bind one fun (_, w) wide => .bind (ih _ w wide) fun _ rest => .pure rest

/-- With such literals only, every pixel of the result is opaque. -/
theorem undo_opaque (w h : Nat) : Finds (readTransforms h 5 [] w) fun (transforms, inner) => ∀ p : Grid Color, p.w = inner →
    AllOf (OpaqueLiteral transforms) p → AllOf (·.a = 255) (transforms.foldr (fun transform p => transform.undo p) p) := by
  intro f i r hr p hp all
  have once := (readTransforms_once h 5 [] w f i r hr).1
  have numbers := readTransforms_numbers h 5 [] w f i r hr
  have pixels := fun wide => readTransforms_pixels h 5 [] w wide f i r hr
  have size := readTransforms_size h 5 [] w f i r hr p hp
  obtain ⟨⟨transforms, inner⟩, j⟩ := r
  dsimp only at *
  cases tables : transforms.any (·.isTable) with
  | false =>
    refine undo_without_table transforms once tables p fun x y hx hy => ?_
    have literal := all x y hx hy
    simp only [OpaqueLiteral, tables, Bool.false_eq_true, ite_false] at literal
    exact literal
  | true =>
    intro x y hx hy
    match transforms, tables with
    | [.colorIndexing table side], _ =>
      have ⟨same, inside⟩ := numbers table side rfl
      change x < side at hx
      change y < p.h at hy
      have literal := all (x / 2 ^ widthBits table.size) y (hp ▸ inside x (same ▸ hx)) hy
      simp only [OpaqueLiteral, List.any_cons, Transform.isTable, Bool.true_or, ite_true] at literal
      simp only [List.foldr_cons, List.foldr_nil, Transform.undo, undoColorIndexing]
      rw [at_make hx hy]
      exact literal (x % 2 ^ widthBits table.size) (Nat.mod_lt _ (Nat.two_pow_pos _))
    | [], tables => simp at tables
    | [.predictor ..], tables | [.color ..], tables | [.subtractGreen], tables => simp [Transform.isTable] at tables
    | s :: t :: rest, tables =>
      have literal := all 0 y (by have := pixels (by omega); omega) (by omega)
      simp only [OpaqueLiteral, tables, ite_true] at literal

/- ---- The claim ---- -/

/-- If the codes for all pixels of the main image have only such literals, the picture is opaque. Only an empty place of the
    cache could give something else. This gives the color 0, so either 0 is such a literal, too, or no
    pixel of the main image may have it. No literal has the color 0 then. -/
theorem readImageStream_opaque {w h i j k l m inner cacheBits : Nat} {f : File} {transforms : List Transform} {group : Nat → Nat → Group} {pixels : Grid Color}
    (first : readTransforms h 5 [] w f i = .ok ((transforms, inner), j)) (cache : readCacheInfo f j = .ok (cacheBits, k))
    (groups : readGroups inner h cacheBits f k = .ok (group, l)) (rest : readPixels { w := inner, h, cacheBits, group } f l = .ok (pixels, m))
    (literals : ∀ x y, x < inner → y < h → ∀ color, (group x y).Literal color → OpaqueLiteral transforms color)
    (empty : OpaqueLiteral transforms nothing ∨ AllOf (· ≠ nothing) pixels) :
    ∃ p, readImageStream w h f i = .ok (p, m) ∧ AllOf (·.a = 255) p := by
  refine ⟨transforms.foldr (fun transform p => transform.undo p) pixels, ?_, ?_⟩
  · simp only [readImageStream, readSpatiallyCodedImage, Bind.bind, ReaderT.bind, StateT.bind, Except.bind, first, cache, groups, rest]
    rfl
  · have size := readPixels_size _ f l _ rest
    refine undo_opaque w h f i _ first pixels size.1 ?_
    rcases empty with zero | never
    · exact readPixels_all zero _ literals f l _ rest
    · have all := readPixels_all (P := fun color => OpaqueLiteral transforms color ∨ color = nothing) (.inr rfl) _
        (fun x y hx hy color h => .inl (literals x y hx hy color h)) f l _ rest
      exact fun x y hx hy => (all x y hx hy).resolve_right (never x y hx hy)

end Kotsubu.Spec.Vp8l
