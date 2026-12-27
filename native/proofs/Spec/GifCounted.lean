import Spec.FrameSums
import Spec.GifSame

/-! # A GIF file is only refused if its frames count too much

The scan in native/gif.c goes through a file with the walk of GifPlaces.lean, and counts each image that comes next.
CBMC proves that it does this once for each of them, that nobody else changes the sum, and that `gif_says_counts()` in
native/proofs/memory/gif.h is true for the place and the end that it counts with. `Counts` says the same in Lean.
`Counted` follows from that for every valid file: the sum never has more than the definition, and in the end it's the same. So a
scan that stops because there are too many frames or pixels is right. -/

namespace Kotsubu.Spec.GifPlaces

open Gif (Control)
open Places (at0)
open Frames (Sizes Right parts source result lastOf Inside rectOf)
open Same (Reads Agree)

/-- An image comes next. -/
def Coming (f : File) (s : Walk) : Prop := s.status = .block ∧ s.at < f.size ∧ at0 f s.at = 0x2c

instance (f : File) (s : Walk) : Decidable (Coming f s) := inferInstanceAs (Decidable (_ ∧ _))

/-- What the scan has counted after n steps of the walk. The C program can call its place in any way that has the same numbers. -/
inductive Counts (f : File) (outW outH : Nat) : Nat → Frames.Followed.FrameSum → Prop
  | start : Counts f outW outH 0 (Frames.start (two f 6) (two f 8) outW outH)
  | other {n sum} : Counts f outW outH n sum → ¬ Coming f (walk f n) → Counts f outW outH (n + 1) sum
  | image {n sum} (any : Followed.Any) (s : Followed.State) (data : Nat → Nat) (r : Frames.Followed.Rect) (gone : Int)
      (any2 : Frames.Followed.Any) (s2 : Frames.Followed.State) :
      Counts f outW outH n sum → Coming f (walk f n) → Reads f data → Agree f s.walk (walk f n) →
      Followed.gifSaysCounts any s data f.size r.x r.y r.w r.h gone ≠ 0 →
      Counts f outW outH (n + 1) (Frames.Followed.countFrame any2 s2 sum r gone)

/-- The images that the walk has begun -/
def begun (s : Walk) : Nat := s.images + if s.status = .image then 1 else 0

def Counted : Prop :=
  ∀ (f : File) (m : Movie) (outW outH n : Nat) (sum : Frames.Followed.FrameSum), readGif f = .ok m → f.size ≤ 2 ^ 30 →
    Sizes m.w m.h outW outH → Counts f outW outH n sum →
    -- The frames in the sum are frames of the file,
    begun (walk f n) ≤ m.steps.length ∧
    -- and don't have more than all of them.
    sum.pixels ≤ m.pixels ∧ sum.results ≤ m.pixelsIn outW outH ∧
    ((walk f n).status = .ended → sum.pixels = (min (2 ^ 26 + 1) m.pixels : Nat) ∧ sum.results = (min (2 ^ 24 + 1) (m.pixelsIn outW outH) : Nat))

/- ---- What the definition says about the next image ---- -/

theorem read_size (data : File) (count : Nat) : ∀ most s i (found r : Array Nat), Lzw.read data count most s i found = .ok r → r.size = count := by
  intro most
  induction most with
  | zero => intro s i found r ok; cases ok
  | succ most ih =>
    intro s i found r ok
    unfold Lzw.read at ok
    split at ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      simp only [Array.size_extract]
      omega
    · obtain ⟨_, _, ok⟩ := ok_bind ok
      obtain ⟨code, _, ok⟩ := ok_bind ok
      obtain ⟨_, _, ok⟩ := ok_bind ok
      obtain ⟨⟨string, next⟩, _, ok⟩ := ok_bind ok
      exact ih _ _ _ _ ok

theorem lzw_size {bits : Nat} {data : File} {count : Nat} {indices : Array Nat} (ok : lzw bits data count = .ok indices) : indices.size = count := by
  unfold lzw at ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  exact read_size _ _ _ _ _ _ _ ok

/-- The place and the end that an image counts with -/
theorem step_counts {frame : Gif.Frame} {w h : Nat} {table : Array Light} {c : Control} {step : Step} (ok : frame.step w h table c = .ok step) :
    frame.place.x + frame.place.w ≤ w ∧ frame.place.y + frame.place.h ≤ h ∧
    if frame.place.w * frame.place.h = 0 then step.place = ⟨0, 0, 1, 1⟩ ∧ step.after = .keep else step.place = frame.place ∧ step.after = c.after := by
  unfold Gif.Frame.step at ok
  obtain ⟨_, fits, ok⟩ := ok_bind ok
  have fits := rule_ok fits
  simp only [Bool.and_eq_true, decide_eq_true_eq] at fits
  refine ⟨fits.1, fits.2, ?_⟩
  obtain ⟨indices, codes, ok⟩ := ok_bind ok
  have size := lzw_size codes
  split
  · rename_i zero
    rw [zero] at size
    rw [ite_eq_left (by simpa [Array.isEmpty_iff_size_eq_zero] using size)] at ok
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨rfl, rfl⟩
  · rename_i some
    rw [ite_eq_right (by simp only [Array.isEmpty_iff_size_eq_zero, size]; exact some)] at ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨rfl, rfl⟩

theorem coming_ok {f : File} {m : Movie} {table : Array Light} {s : Walk} (knows : Knows f m table s) (coming : Coming f s) :
    ∃ step, m.steps[s.images]? = some step ∧ two f (s.at + 1) + two f (s.at + 5) ≤ m.w ∧ two f (s.at + 3) + two f (s.at + 7) ≤ m.h ∧
      if two f (s.at + 5) * two f (s.at + 7) = 0 then step.place = ⟨0, 0, 1, 1⟩ ∧ step.after = .keep
      else step.place = ⟨two f (s.at + 1), two f (s.at + 3), two f (s.at + 5), two f (s.at + 7)⟩ ∧ step.after = s.control.after := by
  obtain ⟨block, inside, here⟩ := coming
  obtain ⟨-, -, knows⟩ := knows
  rw [block] at knows
  obtain ⟨-, ⟨no, -⟩ | ⟨-, frame, next, step, image, get, ok, -⟩ | ⟨no, -⟩⟩ := rest_ok knows
  · omega
  · obtain ⟨-, -, -, -, place, -⟩ := image_ok here inside block image
    have own : (s.step f).image.place = ⟨two f (s.at + 1), two f (s.at + 3), two f (s.at + 5), two f (s.at + 7)⟩ := by
      simp [Walk.step, block, here, show ¬ f.size ≤ s.at by omega]
    have := step_counts ok
    rw [← place, own] at this
    exact ⟨step, get, this.1, this.2.1, this.2.2⟩
  · omega

theorem begun_step (f : File) (s : Walk) (inside : s.status = .image → s.at < f.size) :
    begun (s.step f) = begun s + if Coming f s then 1 else 0 := by
  unfold begun Coming
  by_cases h : s.status = .image
  · have := inside h
    simp only [Walk.step, h, show ¬ f.size ≤ s.at by omega, reduceCtorEq, or_self, ite_false, ne_eq, not_false_eq_true, ite_true, false_and, Nat.add_zero]
    split <;> simp_all
  · simp only [Walk.step, h, ite_false, Nat.add_zero]
    repeat' split
    all_goals grind

theorem begun_start (f : File) : begun (.start f) = 0 := by
  unfold begun Walk.start
  simp only
  repeat' split
  all_goals simp_all

theorem begun_less {f : File} {m : Movie} {table : Array Light} {s : Walk} (knows : Knows f m table s) : begun s ≤ m.steps.length := by
  obtain ⟨-, -, knows⟩ := knows
  unfold begun
  cases h : s.status <;> rw [h] at knows <;> simp only [reduceCtorEq, ite_true, ite_false]
  · obtain ⟨_, _, _, _, _, less, _⟩ := knows; omega
  · obtain ⟨_, _, _, _, _, _, _, _, _, less, _⟩ := knows; omega
  · obtain ⟨-, -, _, _, _, _, get, _⟩ := knows
    have := (List.getElem?_eq_some_iff.mp get).1
    omega
  · omega
  · exact knows.elim

/- ---- What gif_says_counts() says ---- -/

theorem keep_iff (a : After) : (Same.afterOf a == 1) = decide (a = .keep) := by cases a <;> rfl

theorem says_ok (any : Followed.Any) (s : Followed.State) {f : File} {data : Nat → Nat} {b : Walk} {r : Frames.Followed.Rect} {gone : Int}
    (file : f.size ≤ 2 ^ 30) (reads : Reads f data) (same : Agree f s.walk b) (coming : Coming f b)
    (says : Followed.gifSaysCounts any s data f.size r.x r.y r.w r.h gone ≠ 0) :
    if two f (b.at + 5) * two f (b.at + 7) = 0 then r = rectOf ⟨0, 0, 1, 1⟩ ∧ gone = 0
    else r = rectOf ⟨two f (b.at + 1), two f (b.at + 3), two f (b.at + 5), two f (b.at + 7)⟩ ∧ (gone = 0 ↔ b.control.after = .keep) := by
  obtain ⟨-, inside, -⟩ := coming
  have read := Same.read_eq reads
  have e (k : Nat) (less : k ≤ 1000) : (b.at + k) % 4294967296 = b.at + k := by omega
  have t (k : Nat) := Same.two_eq f (b.at + k)
  have m (k : Nat) := Same.small_mod (two f (b.at + k)) (by have := Same.two_small f (b.at + k); omega)
  simp only [Followed.gifSaysCounts, same.at, same.control.after, keep_iff] at says
  simp only [decide_eq_true_eq, Nat.reducePow, e 1 (by omega), e 3 (by omega), e 5 (by omega), e 7 (by omega), Nat.add_assoc, Nat.reduceAdd,
    e 2 (by omega), e 4 (by omega), e 6 (by omega), e 8 (by omega), read] at says
  have t1 := t 1; have t3 := t 3; have t5 := t 5; have t7 := t 7
  simp only [Nat.add_assoc, Nat.reduceAdd] at t1 t3 t5 t7
  simp only [t1, t3, t5, t7, m] at says
  obtain ⟨x, y, w, h⟩ := r
  simp only [Nat.mul_eq_zero]
  by_cases zero : two f (b.at + 5) = 0 ∨ two f (b.at + 7) = 0
  · rw [ite_eq_left zero]
    have : (two f (b.at + 5) == 0 || two f (b.at + 7) == 0) = true := by simpa using zero
    simp only [this, ite_true] at says
    simp only [ne_eq, Int.natCast_eq_zero, Bool.toNat_eq_zero, Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at says
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := says
    exact ⟨rfl, rfl⟩
  · rw [ite_eq_right zero]
    have : (two f (b.at + 5) == 0 || two f (b.at + 7) == 0) = false := by simpa using zero
    simp only [this, Bool.false_eq_true, ite_false] at says
    simp only [ne_eq, Int.natCast_eq_zero, Bool.toNat_eq_zero, Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at says
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ends⟩ := says
    refine ⟨rfl, ?_⟩
    rw [Bool.eq_iff_iff] at ends
    simpa using ends

/- ---- All images ---- -/

theorem counts_right {f : File} {m : Movie} {outW outH n : Nat} {sum : Frames.Followed.FrameSum} (valid : readGif f = .ok m) (file : f.size ≤ 2 ^ 30)
    (sizes : Sizes m.w m.h outW outH) (counts : Counts f outW outH n sum) :
    Right m.w m.h outW outH sum (lastOf none (m.steps.take (begun (walk f n))))
      ((parts m.w m.h none (m.steps.take (begun (walk f n)))).map (source m.w m.h)).sum
      ((parts m.w m.h none (m.steps.take (begun (walk f n)))).map (result m.w m.h outW outH)).sum := by
  obtain ⟨width, height, table, knows⟩ := knows_all valid
  have inside (n : Nat) (h : (walk f n).status = .image) : (walk f n).at < f.size := ((knows_step (knows n)).2 (by simp [h])).1
  induction counts with
  | start =>
    rw [show walk f 0 = .start f from rfl, begun_start, ← width, ← height]
    exact Frames.right_start _ _ _ _
  | @other n sum _ no ih =>
    rw [show walk f (n + 1) = (walk f n).step f from rfl, begun_step f _ (inside n), ite_eq_right no]
    exact ih
  | @image n sum any s data r gone any2 s2 _ coming reads same says ih =>
    rw [show walk f (n + 1) = (walk f n).step f from rfl, begun_step f _ (inside n), ite_eq_left coming]
    have k : begun (walk f n) = (walk f n).images := by simp [begun, coming.1]
    rw [k] at ih ⊢
    obtain ⟨step, get, right, bottom, place⟩ := coming_ok (knows n) coming
    have says := says_ok any s file reads same coming says
    have more : m.steps.take ((walk f n).images + 1) = m.steps.take (walk f n).images ++ [step] := by
      rw [List.take_add_one, get]; rfl
    have last : lastOf none (m.steps.take (walk f n).images ++ [step]) = some step := by simp [lastOf]
    rw [more, last, Frames.parts_append]
    simp only [parts, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have ⟨w1, _, h1, _, _, _, _, _⟩ := sizes
    split at says
    · rename_i zero
      rw [ite_eq_left zero] at place
      obtain ⟨rfl, rfl⟩ := says
      rw [← place.1]
      exact Frames.next any2 s2 sizes ih (by rw [place.1]; constructor <;> simp <;> omega) (by simp [place.2])
    · rename_i some
      rw [ite_eq_right some] at place
      obtain ⟨rfl, ends⟩ := says
      rw [Nat.mul_eq_zero] at some
      rw [← place.1]
      exact Frames.next any2 s2 sizes ih (by rw [place.1]; constructor <;> simp only <;> omega) (by rw [place.2]; exact ends)

theorem steps_some {f : File} {m : Movie} (valid : readGif f = .ok m) : m.steps ≠ [] := by
  unfold readGif at valid
  obtain ⟨_, _, valid⟩ := ok_bind valid
  obtain ⟨_, _, valid⟩ := ok_bind valid
  obtain ⟨_, _, valid⟩ := ok_bind valid
  obtain ⟨_, _, valid⟩ := ok_bind valid
  obtain ⟨_, _, valid⟩ := ok_bind valid
  obtain ⟨⟨_, _⟩, _, valid⟩ := ok_bind valid
  obtain ⟨_, _, valid⟩ := ok_bind valid
  obtain ⟨steps, _, valid⟩ := ok_bind valid
  obtain ⟨_, some, valid⟩ := ok_bind valid
  simp only [pure, Except.pure, Except.ok.injEq] at valid
  subst valid
  unfold supported at some
  split at some
  · rename_i less
    intro none
    simp only at none
    subst none
    simp at less
  · cases some

theorem counted : Counted := by
  intro f m outW outH n sum valid file sizes counts
  have right := counts_right valid file sizes counts
  obtain ⟨-, -, table, knows⟩ := knows_all valid
  have some := steps_some valid
  refine ⟨begun_less (knows n), ?_, ?_, fun ended => ?_⟩
  · rw [right.pixels, Frames.pixels_eq m some, ← List.take_append_drop (begun (walk f n)) m.steps, Frames.parts_append]
    simp only [List.take_append_drop, List.map_append, List.sum_append]
    omega
  · rw [right.results, Frames.pixelsIn_eq m outW outH some, ← List.take_append_drop (begun (walk f n)) m.steps, Frames.parts_append]
    simp only [List.take_append_drop, List.map_append, List.sum_append]
    omega
  · have all : begun (walk f n) = m.steps.length := by
      have := (knows n).2.2
      rw [ended] at this
      simp [begun, ended, this.1]
    rw [all, List.take_length] at right
    exact ⟨by rw [right.pixels, Frames.pixels_eq m some], by rw [right.results, Frames.pixelsIn_eq m outW outH some]⟩

/-- walk_scan_block() calls a file damaged if a control extension has no data. No valid file has one. -/
theorem control_data {f : File} {m : Movie} {table : Array Light} {s : Walk} (knows : Knows f m table s) (block : s.status = .block)
    (extension : at0 f s.at = 0x21) (control : at0 f (s.at + 1) = 0xf9) : at0 f (s.at + 2) ≠ 0 := by
  obtain ⟨-, -, knows⟩ := knows
  rw [block] at knows
  obtain ⟨most, bs, c, blocks, frames, -⟩ := knows
  cases most with
  | zero => cases blocks
  | succ most =>
    unfold Gif.blocks at blocks
    obtain ⟨b, hb, blocks⟩ := ok_bind blocks
    obtain ⟨-, rfl⟩ := byte_ok hb
    rw [extension] at blocks
    simp only at blocks
    obtain ⟨label, hl, blocks⟩ := ok_bind blocks
    obtain ⟨-, rfl⟩ := byte_ok hl
    obtain ⟨⟨data, next⟩, sub, blocks⟩ := ok_bind blocks
    obtain ⟨others, -, blocks⟩ := ok_bind blocks
    simp only [pure, Except.pure, Except.ok.injEq] at blocks
    subst blocks
    rw [control] at frames
    simp only [Gif.frames] at frames
    obtain ⟨_, _, frames⟩ := ok_bind frames
    obtain ⟨new, hnew, -⟩ := ok_bind frames
    obtain ⟨k, hk⟩ : ∃ k, f.size = k + 1 := ⟨f.size - 1, by have := (byte_ok hb).1; omega⟩
    intro zero
    obtain ⟨-, ⟨-, rfl, -⟩ | ⟨some, -⟩⟩ := blocks_ok (hk ▸ sub)
    · cases hnew
    · exact some zero

end Kotsubu.Spec.GifPlaces
