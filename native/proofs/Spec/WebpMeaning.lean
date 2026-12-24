import Spec.Webp

/-! # What the definition of WebP files guarantees

Every file that `readWebp` accepts has a complete description, as `Movie.sound`
wants it. This is the theorem at the end.

The other theorems are about functions that count their steps, because Lean wants
to know that they end. They would stop silently if there were no steps left. This
never happens: more steps don't change what they find. -/

namespace Kotsubu.Spec

/- ---- Proofs about reading ---- -/

/-- What this gives, if it gives something, has this property. -/
def Gives (m : Read α) (property : α → Prop) : Prop := ∀ a, m = .ok a → property a

theorem Gives.pure {a : α} {P : α → Prop} (h : P a) : Gives (pure a) P := by
  intro b hb
  cases hb
  exact h

theorem Gives.bind {m : Read α} {next : α → Read β} {P : α → Prop} {Q : β → Prop} (first : Gives m P)
    (rest : ∀ a, P a → Gives (next a) Q) : Gives (m >>= next) Q := by
  intro b hb
  cases h : m with
  | error e => simp [h, Bind.bind, Except.bind] at hb
  | ok a => exact rest a (first a h) b (by simpa [h, Bind.bind, Except.bind] using hb)

theorem Gives.anything (m : Read α) : Gives m fun _ => True := fun _ _ => trivial

theorem Gives.error (fault : Fault) (P : α → Prop) : Gives (.error fault) P := by
  intro a h
  cases h

theorem Gives.rule (name : String) (holds : Bool) : Gives (rule name holds) fun _ => holds = true := by
  intro _ h
  cases holds
  · simp [Spec.rule] at h
  · rfl

/-- Reading everything in a list gives as many results. -/
theorem Gives.mapM {read : α → Read β} {P : β → Prop} (each : ∀ a, Gives (read a) P) (l : List α) :
    Gives (l.mapM read) fun results => results.length = l.length ∧ ∀ b ∈ results, P b := by
  induction l with
  | nil => exact .pure (by simp)
  | cons a l ih =>
    rw [List.mapM_cons]
    refine .bind (each a) fun b hb => .bind ih fun results h => .pure ?_
    simpa [h.1, hb] using h.2

/-- Two ways to go on are the same if they are the same for everything that comes
    before. -/
theorem Gives.same {m : Read α} {next other : α → Read β} {P : α → Prop} (first : Gives m P)
    (rest : ∀ a, P a → next a = other a) : m >>= next = m >>= other := by
  cases h : m with
  | error e => rfl
  | ok a => exact rest a (first a h)

namespace Vp8l

/-- The same for something that reads bits -/
def Finds (m : Bits α) (property : α → Prop) : Prop := ∀ f i, Gives (m f i) fun r => property r.1

theorem Finds.pure {a : α} {P : α → Prop} (h : P a) : Finds (pure a) P := fun _ _ => Gives.pure h

theorem Finds.bind {m : Bits α} {next : α → Bits β} {P : α → Prop} {Q : β → Prop} (first : Finds m P)
    (rest : ∀ a, P a → Finds (next a) Q) : Finds (m >>= next) Q := fun f i =>
  Gives.bind (first f i) fun r hr => rest r.1 hr f r.2

theorem Finds.anything (m : Bits α) : Finds m fun _ => True := fun _ _ => Gives.anything _

theorem Finds.rule (name : String) (holds : Bool) : Finds (rule name holds : Bits Unit) fun _ => holds = true := by
  intro f i r h
  cases holds
  · simp [Spec.rule] at h
    cases h
  · rfl

theorem Finds.same {m : Bits α} {next other : α → Bits β} {P : α → Prop} (first : Finds m P)
    (rest : ∀ a, P a → next a = other a) : m >>= next = m >>= other :=
  funext fun f => funext fun i => Gives.same (first f i) fun r hr => congrFun (congrFun (rest r.1 hr) f) r.2

theorem readBits_small (n : Nat) : Finds (readBits n) (· < 2 ^ n) := by
  have small (f : File) (n : Nat) : ∀ i, Gives (lowBits f i n) (· < 2 ^ n) := by
    induction n with
    | zero => exact fun _ => .pure (by omega)
    | succ n ih =>
      intro i
      have bit : Gives (lowBit f i) (· < 2) := .bind (.anything _) fun _ _ => .pure (Nat.mod_lt _ (by omega))
      exact .bind bit fun _ _ => .bind (ih _) fun _ _ => .pure (by omega)
  exact fun f i => .bind (small f n i) fun _ h => .pure h

/- ---- Enough steps for lossless pictures ---- -/

/-- How many types of transforms a file can still use -/
def unused (used : List Nat) : Nat := (List.range 4).countP fun type => !used.contains type

theorem unused_cons {type : Nat} {used : List Nat} (small : type < 4) (new : (!used.contains type) = true) :
    unused (type :: used) < unused used := by
  simp only [unused, show List.range 4 = [0, 1, 2, 3] from rfl, List.countP_cons, List.countP_nil, List.contains_cons]
  match type, small with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp_all <;> omega

/-- One step for each type, and one that finds that no other transform follows. So
    five steps are enough at the start. -/
theorem readTransforms_enough (h steps more : Nat) (used : List Nat) (w : Nat) (enough : unused used < steps) :
    readTransforms h (steps + more) used w = readTransforms h steps used w := by
  induction steps generalizing used w with
  | zero => omega
  | succ steps ih =>
    rw [Nat.add_right_comm]
    unfold readTransforms
    refine Finds.same (.anything _) fun bit _ => ?_
    split
    · rfl
    · refine Finds.same (readBits_small 2) fun type small => Finds.same (.rule _ _) fun _ new => ?_
      refine Finds.same (.anything _) fun (transform, w) _ => ?_
      have := unused_cons small new
      dsimp only
      rw [ih (type :: used) w (by omega)]

#guard unused [] < 5

theorem readValue_positive (prefixCode : Nat) : Finds (readValue prefixCode) (1 ≤ ·) := by
  unfold readValue
  split
  · exact .pure (by omega)
  · exact .bind (.anything _) fun _ _ => .pure (by omega)

theorem copy_size (c : Coding) (d : Decoded) (distance length : Nat) :
    (d.copy c distance length).pixels.size = d.pixels.size + length := by
  induction length generalizing d with
  | zero => rfl
  | succ n ih =>
    simp [Decoded.copy, ih, Decoded.push]
    omega

/-- Each step reads at least one pixel, and never more than there are. -/
theorem readNext_grows (c : Coding) (d : Decoded) (left : d.pixels.size < c.w * c.h) :
    Finds (readNext c d) fun e => d.pixels.size < e.pixels.size ∧ e.pixels.size ≤ c.w * c.h := by
  have one (color : Color) : d.pixels.size < (d.push c color).pixels.size ∧ (d.push c color).pixels.size ≤ c.w * c.h := by
    simp [Decoded.push]
    omega
  unfold readNext
  refine .bind (.anything _) fun s _ => ?_
  split
  · exact .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .pure (one _)
  split
  · refine .bind (readValue_positive _) fun n _ => .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => ?_
    refine .bind (.anything _) fun _ _ => .bind (.rule _ _) fun _ inside => .pure ?_
    have := of_decide_eq_true inside
    rw [copy_size]
    omega
  · exact .pure (one _)

/-- w · h steps read all pixels. -/
theorem readRest_full (c : Coding) (steps : Nat) (d : Decoded) (enough : c.w * c.h ≤ d.pixels.size + steps)
    (inside : d.pixels.size ≤ c.w * c.h) : Finds (readRest c steps d) (·.pixels.size = c.w * c.h) := by
  induction steps generalizing d with
  | zero => exact .pure (by omega)
  | succ steps ih =>
    unfold readRest
    split
    · exact .bind (readNext_grows c d ‹_›) fun e he => ih e (by omega) (by omega)
    · exact .pure (by omega)

/- ---- Sizes of lossless pictures ---- -/

theorem readPixels_size (c : Coding) : Finds (readPixels c) fun p => p.w = c.w ∧ p.h = c.h :=
  .bind (.anything _) fun _ _ => .pure ⟨rfl, rfl⟩

theorem readSpatiallyCodedImage_size (w h : Nat) : Finds (readSpatiallyCodedImage w h) fun p => p.w = w ∧ p.h = h :=
  .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => readPixels_size _

/-- Undoing a transform gives the size that the picture had before. -/
theorem readTransform_size (w h type : Nat) : Finds (readTransform w h type) fun (transform, inner) =>
    ∀ p : Grid Color, p.w = inner → (transform.undo p).w = w ∧ (transform.undo p).h = p.h := by
  unfold readTransform
  split
  · refine .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => ?_
    exact .pure fun _ hp => ⟨hp, rfl⟩
  · exact .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .pure fun _ hp => ⟨hp, rfl⟩
  · exact .pure fun _ hp => ⟨hp, rfl⟩
  · exact .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .pure fun _ _ => ⟨rfl, rfl⟩

theorem readTransforms_size (h steps : Nat) (used : List Nat) (w : Nat) :
    Finds (readTransforms h steps used w) fun (transforms, inner) => ∀ p : Grid Color, p.w = inner →
      let q := transforms.foldr (fun transform p => transform.undo p) p
      q.w = w ∧ q.h = p.h := by
  induction steps generalizing used w with
  | zero => exact .pure fun _ hp => ⟨hp, rfl⟩
  | succ steps ih =>
    unfold readTransforms
    refine .bind (.anything _) fun _ _ => ?_
    split
    · exact .pure fun _ hp => ⟨hp, rfl⟩
    · refine .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => ?_
      refine .bind (readTransform_size w h _) fun (_, w) first => .bind (ih _ w) fun _ rest => .pure fun p hp => ?_
      have ⟨a, b⟩ := rest p hp
      have ⟨c, d⟩ := first _ a
      exact ⟨c, d.trans b⟩

theorem readImageStream_size (w h : Nat) : Finds (readImageStream w h) fun p => p.w = w ∧ p.h = h := by
  refine .bind (readTransforms_size h 5 [] w) fun (_, inner) undo => ?_
  refine .bind (readSpatiallyCodedImage_size inner h) fun p size => .pure ?_
  have ⟨a, b⟩ := undo p size.1
  exact ⟨a, b.trans size.2⟩

/-- 3.4: up to 16384 × 16384 pixels -/
theorem readImage_size : Finds readImage fun p => 1 ≤ p.w ∧ p.w ≤ 2 ^ 14 ∧ 1 ≤ p.h ∧ p.h ≤ 2 ^ 14 := by
  unfold readImage
  refine .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => ?_
  refine .bind (readBits_small 14) fun w _ => .bind (readBits_small 14) fun h _ => ?_
  refine .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => ?_
  intro f i r hr
  have ⟨a, b⟩ := readImageStream_size _ _ f i r hr
  exact ⟨by omega, by omega, by omega, by omega⟩

end Vp8l

/- ---- Complete pictures ---- -/

/-- Lossless pictures have 8 bits for each number. -/
theorem Color.light_sound (c : Color) : c.light.sound false = true := by
  have level (x : UInt8) : (0 : Rat) ≤ x.toNat ∧ (x.toNat : Rat) ≤ 255 :=
    ⟨Rat.natCast_nonneg, Rat.natCast_le_natCast.mpr (Nat.le_of_lt_succ x.toNat_lt)⟩
  have a := level c.a
  have part (x : UInt8) : (0 : Rat) ≤ x.toNat * c.a.toNat / 255 ∧ (x.toNat * c.a.toNat / 255 : Rat) ≤ c.a.toNat := by
    have low := Rat.mul_nonneg (level x).1 a.1
    have high := Rat.mul_le_mul_of_nonneg_right (level x).2 a.1
    constructor <;> grind
  have back (x : UInt8) (h : (c.a.toNat : Rat) ≠ 0) : (x.toNat * c.a.toNat / 255 * 255 / c.a.toNat : Rat) = x.toNat := by
    grind
  by_cases h : (c.a.toNat : Rat) = 0
  · simp [Light.sound, Color.light, h]
    grind
  · simp [Light.sound, Color.light, a, part, h, back, level]

theorem readVp8l_size (f : File) : Gives (readVp8l f) fun p => 1 ≤ p.w ∧ 1 ≤ p.h :=
  .bind (Vp8l.readImage_size f 0) fun _ h => .pure ⟨h.1, h.2.2.1⟩

theorem readAlpha_size (w h : Nat) (f : File) : Gives (readAlpha w h f) fun g => g.w = w ∧ g.h = h := by
  unfold readAlpha
  refine .bind (.anything _) fun _ _ => ?_
  dsimp only
  split
  · exact .bind (.anything _) fun _ _ => .pure ⟨rfl, rfl⟩
  · exact .bind (Vp8l.readImageStream_size w h f 8) fun _ size => .pure size
  · exact .bind (.error _ fun _ => False) fun _ h => h.elim

theorem withAlpha_sound {v : Video} (sound : v.sound = true) {alpha : Option (Grid UInt8)}
    (size : ∀ g ∈ alpha, g.w = v.w ∧ g.h = v.h) : ({ v with alpha } : Video).sound = true := by
  simp only [Video.sound, Bool.and_eq_true] at sound ⊢
  refine ⟨⟨⟨⟨⟨sound.1.1.1.1.1, ?_⟩, sound.1.1.1.2⟩, sound.1.1.2⟩, sound.1.2⟩, sound.2⟩
  cases alpha with
  | none => rfl
  | some g => simp [size g rfl]

/-- A complete picture of this size -/
def Fits (w h : Nat) (image : Image) : Prop := 1 ≤ w ∧ 1 ≤ h ∧ image.size = (w, h) ∧ image.sound = true

/-- A complete frame inside of a canvas of this size -/
def Placed (w h : Nat) (s : Step) : Prop :=
  s.place.x + s.place.w ≤ w ∧ s.place.y + s.place.h ≤ h ∧ Fits s.place.w s.place.h s.image ∧ 0 ≤ s.time

theorem Movie.sound_of_steps {m : Movie} (any : 1 ≤ m.steps.length) (plays : m.plays ≠ some 0)
    (orientation : 1 ≤ m.orientation ∧ m.orientation ≤ 8) (steps : ∀ s ∈ m.steps, Placed m.w m.h s) : m.sound = true := by
  have ⟨s, hs⟩ := List.exists_mem_of_length_pos any
  have ⟨_, _, fits, _⟩ := steps s hs
  have w : 1 ≤ m.w := by have := fits.1; omega
  have h : 1 ≤ m.h := by have := fits.2.1; omega
  simp only [Movie.sound, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, fun s hs => ?_⟩
  all_goals try simp [w, h, any, plays, orientation]
  have ⟨right, below, fits, time⟩ := steps s hs
  simp [right, below, fits.1, fits.2.1, fits.2.2.1, fits.2.2.2, time]

/- ---- The container ---- -/

namespace Webp

/-- Each chunk takes at least 8 bytes, so as many steps as bytes are enough. -/
theorem readChunks_enough (f : File) (steps more i : Nat) (enough : f.size ≤ i + 8 * steps) (inside : i ≤ f.size) :
    readChunks f (steps + more) i = readChunks f steps i := by
  induction steps generalizing i with
  | zero =>
    have : i = f.size := by omega
    cases more <;> simp [readChunks, this]
  | succ steps ih =>
    rw [Nat.add_right_comm]
    unfold readChunks
    split
    · rfl
    · refine Gives.same (.anything _) fun _ _ => Gives.same (.anything _) fun size _ => Gives.same (.anything _) fun _ _ => ?_
      refine Gives.same (.rule _ _) fun _ next => ?_
      have := of_decide_eq_true next
      rw [ih _ (by omega) this]

/-- What is still to be proved about lossy pictures -/
abbrev LossyIsSound : Prop := ∀ f, Gives (readVp8 f) (·.sound = true)

theorem readFrame_fits (lossy : LossyIsSound) (chunks : List Chunk) :
    Gives (readFrame chunks) fun (w, h, image) => Fits w h image := by
  unfold readFrame
  -- Both ways through the first part go on with this.
  have rest (alpha : Option Chunk) (picture : Chunk) : Gives (do
      if picture.is "VP8L" then
        let p ← readVp8l picture.payload
        return (p.w, p.h, .pixels (p.map Color.light) false)
      else
        rule "alpha doesn't stand alone" (picture.is "VP8 ")
        let v ← readVp8 picture.payload
        let alpha ← alpha.mapM fun c => readAlpha v.w v.h c.payload
        return (v.w, v.h, .video { v with alpha }) : Read (Nat × Nat × Image)) fun (w, h, image) => Fits w h image := by
    split
    · refine .bind (readVp8l_size _) fun p size => .pure ⟨size.1, size.2, rfl, ?_⟩
      simp [Image.sound, Grid.map, Color.light_sound]
    · refine .bind (.anything _) fun _ _ => .bind (lossy _) fun v sound => ?_
      have some : 1 ≤ v.w ∧ 1 ≤ v.h := by
        simp only [Video.sound, Bool.and_eq_true, decide_eq_true_eq] at sound
        exact sound.1.1.1.1.1.1.1
      have size : Gives (alpha.mapM fun c => readAlpha v.w v.h c.payload) fun a => ∀ g ∈ a, g.w = v.w ∧ g.h = v.h := by
        cases alpha with
        | none => exact .pure (by simp)
        | some c => exact .bind (readAlpha_size _ _ _) fun g size => .pure (by simpa using size)
      exact .bind size fun a size => .pure ⟨some.1, some.2, rfl, withAlpha_sound sound size⟩
  dsimp only
  split
  · exact rest _ _
  · exact .bind (.anything _) fun _ _ => rest _ _
  · exact .bind (.error _ fun _ => False) fun _ h => h.elim

theorem readAnimationFrame_placed (lossy : LossyIsSound) (w h : Nat) (f : File) :
    Gives (readAnimationFrame w h f) (Placed w h) := by
  unfold readAnimationFrame
  refine .bind (.anything _) fun x _ => .bind (.anything _) fun y _ => .bind (.anything _) fun _ _ => ?_
  refine .bind (.anything _) fun _ _ => .bind (.anything _) fun time _ => .bind (.anything _) fun flags _ => ?_
  refine .bind (.rule _ _) fun _ inside => .bind (.anything _) fun chunks _ => ?_
  refine .bind (readFrame_fits lossy chunks) fun (_, _, image) fits => .bind (.rule _ _) fun _ same => .pure ?_
  have inside := of_decide_eq_true inside
  have same := of_decide_eq_true same
  exact ⟨inside.1, inside.2, by rw [same.1, same.2]; exact fits, Rat.natCast_nonneg⟩

theorem readAnimation_placed (lossy : LossyIsSound) (w h : Nat) (chunks : List Chunk) :
    Gives (readAnimation w h chunks) fun (steps, plays) =>
      1 ≤ steps.length ∧ plays ≠ some 0 ∧ ∀ s ∈ steps, Placed w h s := by
  unfold readAnimation
  refine .bind (.anything _) fun _ _ => .bind (.rule _ _) fun _ frames => ?_
  split
  · refine .bind (.anything _) fun _ _ => .bind (.anything _) fun loopCount _ => ?_
    refine .bind (.mapM (fun (c : Chunk) => readAnimationFrame_placed lossy w h c.payload) _) fun steps all => ?_
    refine .pure ⟨?_, ?_, all.2⟩
    · rw [all.1]
      exact List.length_pos_iff.mpr (by simpa using frames)
    · split <;> simp_all
  · exact .error _ _

theorem orientation_inside (chunks : List Chunk) : 1 ≤ orientation chunks ∧ orientation chunks ≤ 8 := by
  have inside (f : File) : 1 ≤ exifOrientation f ∧ exifOrientation f ≤ 8 := by
    unfold exifOrientation
    dsimp only
    split
    · split <;> omega
    · omega
  unfold orientation
  split
  · omega
  · exact inside _

theorem readMovie_sound (lossy : LossyIsSound) (chunks : List Chunk) : Gives (readMovie chunks) (·.sound = true) := by
  have still {w h n : Nat} {image : Image} (fits : Fits w h image) (hn : 1 ≤ n ∧ n ≤ 8) (profile : Option File) :
      ({ w, h, steps := [{ place := ⟨0, 0, w, h⟩, image }], orientation := n, profile } : Movie).sound = true :=
    Movie.sound_of_steps (by simp) (by simp) hn (by simp [Placed, fits])
  unfold readMovie
  split
  · split
    · refine .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .bind (readFrame_fits lossy _) fun _ fits => ?_
      exact .pure (still fits (orientation_inside _) _)
    · refine .bind (.anything _) fun flags _ => .bind (.anything _) fun w _ => .bind (.anything _) fun h _ => ?_
      refine .bind (.anything _) fun _ _ => ?_
      dsimp only
      refine .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => ?_
      split
      · refine .bind (readAnimation_placed lossy _ _ _) fun _ found => .pure ?_
        exact Movie.sound_of_steps found.1 found.2.1 (orientation_inside _) found.2.2
      · refine .bind (readFrame_fits lossy _) fun (_, _, _) fits => .bind (.rule _ _) fun _ same => .pure ?_
        have ⟨w, h⟩ := of_decide_eq_true same
        subst w h
        exact still fits (orientation_inside _) _
  · exact .error _ _

end Webp

/-- **Every valid WebP file has a complete description**, if that's true for the
    lossy pictures in it: there is a frame, each one has the size of its place, which
    is inside of the canvas, and all pixels are exact levels. -/
theorem readWebp_sound (lossy : Webp.LossyIsSound) (f : File) : Gives (readWebp f) (·.sound = true) := by
  unfold readWebp
  refine .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => ?_
  exact .bind (.anything _) fun _ _ => .bind (.anything _) fun _ _ => Webp.readMovie_sound lossy _

/-- info: 'Kotsubu.Spec.readWebp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms readWebp_sound

end Kotsubu.Spec
