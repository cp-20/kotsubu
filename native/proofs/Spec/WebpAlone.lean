import Spec.AnimationMix
import Spec.WebpAloneFollowed

/-! # When the WebP reader can skip blending

The previous frame can be the only thing on the canvas even when it
covers just part of it. Clearing that frame leaves a transparent canvas.
Clearing an arbitrary partial frame leaves only its rectangle transparent.
The first fact is for webp_next, the second for the rows in draw_rows.
The sample comparison ignores the color bytes of a transparent pixel. -/

namespace Kotsubu.Spec.WebpAlone

open AnimationCanvas AnimationMix Webp.AloneFollowed

private theorem checked_at {w h x y : Nat} {check : Nat → Nat → Bool × Option (UInt8 × UInt8 × UInt8)}
    (all : (Grid.make w h check).values.all (·.1) = true) (hx : x < w) (hy : y < h) :
    (check x y).1 = true := by
  have at' : y * w + x < w * h := by
    have := Nat.mul_le_mul_left w (show y + 1 ≤ h by omega)
    rw [Nat.mul_add, Nat.mul_comm w y] at this
    omega
  have col : (y * w + x) % w = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  have row : (y * w + x) / w = y := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx]
    rfl
  rw [Array.all_eq_true] at all
  simp only [Grid.make, Array.size_ofFn, Array.getElem_ofFn] at all
  simpa only [col, row] using all (y * w + x) at'

/-- For VP8 with no ALPH chunk, opacity is part of the pixel definition.
    There is no need to restrict how ties in other channels are rounded. -/
theorem without_alpha {b : Between} {v : Video} {pixels : Picture} {x y : Nat}
    (none' : v.alpha = none) (shown : Image.shows b (.video v) pixels = true)
    (hx : x < pixels.w) (hy : y < pixels.h) : (pixels.at x y).a = 255 := by
  rw [Image.shows, none', Picture.develops] at shown
  simp only [Bool.and_eq_true] at shown
  have here := checked_at shown.1.2 hx hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at here
  exact here.1

structure Frame where
  step : Step
  pixels : Picture
  /-- The picture is lossy and has no alpha chunk. -/
  bare : Bool

def Frame.gone (f : Frame) := decide (f.step.after = .clear)
def covers (w h : Nat) (r : Rect) := r.w == w && r.h == h

structure Checked (w h : Nat) (b : Between) (f : Frame) : Prop where
  inside : Frames.Inside w h f.step.place
  after : f.step.after ≠ .restore
  across : f.pixels.w = f.step.place.w
  down : f.pixels.h = f.step.place.h
  video : f.bare = true → ∃ v : Video, f.step.image = .video v ∧ v.alpha = none
  shows : Image.shows b f.step.image f.pixels = true

theorem checked_frame {file : File} {c : Webp.Chunk} {p w h : Nat} {b : Between} {f : Frame}
    (here : Webp.At file c p) (read : Webp.readAnimationFrame w h c.payload = .ok f.step)
    (across : f.pixels.w = f.step.place.w) (down : f.pixels.h = f.step.place.h)
    (video : f.bare = true → ∃ v : Video, f.step.image = .video v ∧ v.alpha = none)
    (shows : Image.shows b f.step.image f.pixels = true) : Checked w h b f := by
  obtain ⟨_, _, _, _, inside, _⟩ := Webp.frame_ok here read
  obtain ⟨_, _, after⟩ := Webp.frame_time here read
  refine ⟨inside, ?_, across, down, video, shows⟩
  rw [after]
  split <;> decide

structure Trail where
  index : Nat := 0
  gone : Bool := false
  only : Bool := false
  last : Rect := default

def blank (w h : Nat) (t : Trail) : Bool :=
  t.index == 0 || (t.gone && (t.only || covers w h t.last))

/-- The result from the translated formula, including what the next
    call will remember. -/
def advance (w h : Nat) (t : Trail) (f : Frame) : Trail :=
  let only := webpAloneNext default default t.index t.gone.toNat t.only.toNat
    (covers w h t.last).toNat (covers w h f.step.place).toNat f.step.front.toNat f.bare.toNat
  ⟨t.index + 1, f.gone, only != 0, f.step.place⟩

def cleared (x y : Nat) (t : Trail) := t.gone && t.last.has x y

def mix (w h x y : Nat) (t : Trail) (f : Frame) : Bool :=
  let blend := webpAloneMix default default f.step.front.toNat (advance w h t f).only.toNat
  blend != 0 && !(cleared x y t)

variable {w h x y : Nat} {b : Between} {t : Trail} {f : Frame} {old : Color}

private theorem flag (b : Bool) : (b.toNat != 0) = b := by cases b <;> rfl

private theorem bit (c : Bool) : ((if c then 1 else 0 : Nat) != 0) = c := by cases c <;> rfl

theorem chosen (w h : Nat) (t : Trail) (f : Frame) :
    (advance w h t f).only =
      (blank w h t || (covers w h f.step.place && (!f.step.front || f.bare))) := by
  have first : (!(t.index != 0)) = (t.index == 0) := Bool.not_not _
  simp only [advance, webpAloneNext, flag, bit, first, blank]

theorem requested (w h x y : Nat) (t : Trail) (f : Frame) :
    mix w h x y t f =
      (f.step.front && !(advance w h t f).only && !(cleared x y t)) := by
  simp only [mix, webpAloneMix, flag, bit]

structure Ready (w h x y : Nat) (t : Trail) (old : Color) : Prop where
  canvas : blank w h t = true → old = default
  part : cleared x y t = true → old = default

theorem Checked.hit (ok : Checked w h b f) (hx : x < w) (hy : y < h)
    (full : covers w h f.step.place = true) : f.step.place.has x y = true := by
  have right := ok.inside.right
  have bottom := ok.inside.bottom
  simp only [covers, Bool.and_eq_true, beq_iff_eq] at full
  simp only [Rect.has, Bool.and_eq_true, decide_eq_true_eq]
  omega

def top (x y : Nat) (f : Frame) : Color :=
  f.pixels.at (x - f.step.place.x) (y - f.step.place.y)

theorem Checked.solid (ok : Checked w h b f) (hit : f.step.place.has x y = true)
    (bare : f.bare = true) : (top x y f).a = 255 := by
  obtain ⟨v, image, alpha⟩ := ok.video bare
  have shows := ok.shows
  rw [image] at shows
  simp only [Rect.has, Bool.and_eq_true, decide_eq_true_eq] at hit
  exact without_alpha alpha shows (by rw [ok.across]; omega) (by rw [ok.down]; omega)

/-- Width equality alone does not empty the canvas. A full replacement
    or a full opaque VP8 picture can become the only frame on it. -/
theorem permit (ok : Checked w h b f) (ready : Ready w h x y t old)
    (hit : f.step.place.has x y = true) (front : f.step.front = true)
    (skip : mix w h x y t f = false) : (top x y f).a = 255 ∨ old = default := by
  by_cases part : cleared x y t = true
  · exact .inr (ready.part part)
  by_cases empty : blank w h t = true
  · exact .inr (ready.canvas empty)
  left
  apply ok.solid hit
  cases still : f.bare
  · simp [requested, chosen, front, part, empty, still] at skip
  · rfl

def showOne (w h x y : Nat) (t : Trail) (f : Frame) (old : Color) : Color :=
  if f.step.place.has x y then paint (mix w h x y t f) (top x y f) old else old

theorem displayed (ok : Checked w h b f) (ready : Ready w h x y t old) :
    showOne w h x y t f old = draw x y f.step f.pixels old := by
  unfold showOne draw
  split
  · rename_i hit
    change paint (mix w h x y t f) (top x y f) old = paint f.step.front (top x y f) old
    cases front : f.step.front
    · simp [requested, front]
    cases use : mix w h x y t f
    · rcases permit ok ready hit front use with solid | empty
      · simp [paint, solid]
      · rw [empty]
        exact (alone (top x y f) default (.inr rfl)).symm
    · rfl
  · rfl

def away (x y : Nat) (f : Frame) (shown : Color) : Color :=
  if f.gone && f.step.place.has x y then default else shown

theorem after (ok : Checked w h b f) (old shown : Color) :
    away x y f shown = leave x y f.step old shown := by
  have no := ok.after
  cases which : f.step.after <;> simp [away, Frame.gone, leave, which] at *

theorem next_ready (ok : Checked w h b f) (ready : Ready w h x y t old)
    (hx : x < w) (hy : y < h) :
    Ready w h x y (advance w h t f) (away x y f (draw x y f.step f.pixels old)) := by
  constructor
  · intro empty
    change ((t.index + 1 == 0) || (f.gone && ((advance w h t f).only || covers w h f.step.place))) = true at empty
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at empty
    obtain impossible | ⟨gone, only⟩ := empty
    · omega
    by_cases hit : f.step.place.has x y = true
    · simp [away, gone, hit]
    have partial' : covers w h f.step.place ≠ true := fun full => hit (ok.hit hx hy full)
    have alone' := only.resolve_right partial'
    have prev : blank w h t = true := by simpa [chosen, partial'] using alone'
    simp [away, draw, hit, ready.canvas prev]
  · intro clear
    change (f.gone && f.step.place.has x y) = true at clear
    exact ite_eq_left clear

def run (w h x y : Nat) : List Frame → Trail → Color → List Color
  | [], _, _ => []
  | f :: fs, t, old =>
    let shown := showOne w h x y t f old
    shown :: run w h x y fs (advance w h t f) (away x y f shown)

theorem frames (fs : List Frame) (ok : ∀ f ∈ fs, Checked w h b f)
    (hx : x < w) (hy : y < h) (ready : Ready w h x y t old) :
    run w h x y fs t old = sequence x y (fs.map Frame.step) (fs.map Frame.pixels) old := by
  induction fs generalizing t old with
  | nil => rfl
  | cons f fs ih =>
    have good := ok f List.mem_cons_self
    have rest := ih (fun g inside => ok g (List.mem_cons_of_mem _ inside)) (next_ready good ready hx hy)
    simp only [run, displayed good ready, rest, List.map_cons, sequence]
    rw [after good old]

/-- From a transparent screen, the reader can use these choices at every
    step without changing a visible sample or its display interval. -/
theorem presentation {movie : Movie} {times : List Nat} (fs : List Frame)
    (read : fs.map Frame.step = movie.steps)
    (ok : ∀ f ∈ fs, Checked movie.w movie.h b f)
    (clock : AnimationTime.Sequence movie.kind 0 movie.steps times)
    (hx : x < movie.w) (hy : y < movie.h) :
    (run movie.w movie.h x y fs {} default).zip times =
      ((screens movie.steps (fs.map Frame.pixels)
        (.make movie.w movie.h fun _ _ => default)).map (sample x y)).zip (MovieRight.millis movie) := by
  have start : Ready movie.w movie.h x y {} default := ⟨fun _ => rfl, fun _ => rfl⟩
  rw [frames fs ok hx hy start, read, screens_at _ _ hx hy, clock.movie]
  simp only [sample, GifPlaces.make_at, ite_eq_left (And.intro hx hy)]
  rfl

/-- info: 'Kotsubu.Spec.WebpAlone.presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms presentation

end Kotsubu.Spec.WebpAlone
