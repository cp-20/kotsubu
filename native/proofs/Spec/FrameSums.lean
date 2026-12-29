import Spec.Limits
import Spec.FramesFollowed

/-! # count_frame() adds up what the definition says

`Movie.pixels` and `Movie.pixelsIn` in Limits.lean say what the frames of an animation count together. Our readers add up
one frame after the other, and only up to one more than each limit. FramesFollowed.lean is a translation of the C
code in native/frame-sum.h. `next` says that a step of it is a step of the definition, and `parts_append` that these steps
lead to the sums of the definition.

This is true for any reader that calls it once for each frame, with the right place and the right end. GifCounted.lean has
that for GIF files, WebpCounted.lean for WebP, and ApngCounted.lean for PNG. -/

namespace Kotsubu.Spec.Frames

open Followed (countFrame FrameSum)

/- ---- The definition, one frame after the other ---- -/

/-- Where a frame can change what is on the screen, if this is the one before it -/
def part (w h : Nat) (last : Option Step) (s : Step) : Rect :=
  match last with
  | none => ⟨0, 0, w, h⟩
  | some last => if last.after = .keep then s.place else last.place.join s.place

def parts (w h : Nat) : Option Step → List Step → List Rect
  | _, [] => []
  | last, s :: rest => part w h last s :: parts w h (some s) rest

theorem parts_eq (m : Movie) (full : m.steps ≠ []) : m.parts = parts m.w m.h none m.steps := by
  have pairs : ∀ (l : List Step) (last : Step), ((last :: l).zip l).map (fun (last, s) =>
      if last.after = .keep then s.place else last.place.join s.place) = parts m.w m.h (some last) l := by
    intro l
    induction l with
    | nil => intro last; rfl
    | cons s rest ih => intro last; simp only [List.zip_cons_cons, List.map_cons, parts, part, ih]
  unfold Movie.parts
  cases h : m.steps with
  | nil => exact absurd h full
  | cons s rest => simp only [List.tail_cons, pairs, parts, part]

/-- The frame before the ones that come behind these -/
def lastOf (last : Option Step) (l : List Step) : Option Step := l.getLast?.or last

theorem parts_append (w h : Nat) (a b : List Step) (last : Option Step) :
    parts w h last (a ++ b) = parts w h last a ++ parts w h (lastOf last a) b := by
  induction a generalizing last with
  | nil => simp [parts, lastOf]
  | cons s rest ih =>
    simp only [List.cons_append, parts, ih, List.cons.injEq, true_and]
    congr 2
    cases rest <;> simp [lastOf, List.getLast?_cons]

/-- The pixels of a part count, -/
def source (w h : Nat) (p : Rect) : Nat := counted w h p

/-- and those in the result which are above it. -/
def result (w h outW outH : Nat) (p : Rect) : Nat :=
  counted outW outH { p with
    w := ((p.x + p.w) * outW + w - 1) / w - p.x * outW / w
    h := ((p.y + p.h) * outH + h - 1) / h - p.y * outH / h }

theorem pixels_eq (m : Movie) (full : m.steps ≠ []) : m.pixels = ((parts m.w m.h none m.steps).map (source m.w m.h)).sum := by
  rw [← parts_eq m full]; rfl

theorem pixelsIn_eq (m : Movie) (outW outH : Nat) (full : m.steps ≠ []) :
    m.pixelsIn outW outH = ((parts m.w m.h none m.steps).map (result m.w m.h outW outH)).sum := by
  rw [← parts_eq m full]; rfl

/- ---- The numbers in C ---- -/

/-- A place has at least a pixel, and is on the screen. -/
structure Inside (w h : Nat) (r : Rect) : Prop where
  w1 : 1 ≤ r.w
  h1 : 1 ≤ r.h
  right : r.x + r.w ≤ w
  bottom : r.y + r.h ≤ h

theorem part_inside {w h : Nat} {last : Option Step} {s : Step} (hw : 1 ≤ w) (hh : 1 ≤ h) (now : Inside w h s.place)
    (before : ∀ l, last = some l → Inside w h l.place) : Inside w h (part w h last s) := by
  unfold part
  split
  · constructor <;> simp <;> omega
  · rename_i l
    have b := before l rfl
    split
    · exact now
    · obtain ⟨a1, a2, a3, a4⟩ := now
      obtain ⟨b1, b2, b3, b4⟩ := b
      constructor <;> simp only [Rect.join] <;> omega

/-- The new samples above a part, without any limit -/
theorem above {start end_ from_ to : Nat} (less : start < end_) (inside : end_ ≤ from_) (room : 1 ≤ to) :
    1 ≤ (end_ * to + from_ - 1) / from_ ∧ (end_ * to + from_ - 1) / from_ ≤ to ∧ start * to / from_ < (end_ * to + from_ - 1) / from_ := by
  have pos : 0 < from_ := by omega
  have top : end_ * to ≤ from_ * to := Nat.mul_le_mul_right _ inside
  have next : (start + 1) * to ≤ end_ * to := Nat.mul_le_mul_right _ less
  rw [Nat.add_mul, Nat.one_mul] at next
  have low : start * to / from_ < (end_ * to + from_ - 1) / from_ := by
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le pos, Nat.add_mul, Nat.one_mul]
    have := Nat.div_mul_le_self (start * to) from_
    omega
  refine ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) low, ?_, low⟩
  rw [← Nat.lt_add_one_iff, Nat.div_lt_iff_lt_mul pos, Nat.add_mul, Nat.one_mul, Nat.mul_comm to from_]
  omega

/-- A rectangle in C -/
def rectOf (r : Rect) : Followed.Rect := { x := r.x, y := r.y, w := r.w, h := r.h }

/-- In front of the first frame -/
def start (w h outW outH : Nat) : FrameSum :=
  { w, h, outW, outH, pixels := 0, results := 0, gone := 0, last := { x := 0, y := 0, w := 0, h := 0 } }

/-- The sizes that dimensions() lets through -/
structure Sizes (w h outW outH : Nat) : Prop where
  w1 : 1 ≤ w
  w2 : w ≤ 8192
  h1 : 1 ≤ h
  h2 : h ≤ 8192
  outW1 : 1 ≤ outW
  outW2 : outW ≤ 8192
  outH1 : 1 ≤ outH
  outH2 : outH ≤ 8192

/-- The sum in C is right: both numbers are those of the definition, or one more than the limit if they are above it. -/
structure Right (w h outW outH : Nat) (sum : FrameSum) (last : Option Step) (a b : Nat) : Prop where
  wide : sum.w = w
  high : sum.h = h
  outWide : sum.outW = outW
  outHigh : sum.outH = outH
  pixels : sum.pixels = (min (2 ^ 26 + 1) a : Nat)
  results : sum.results = (min (2 ^ 24 + 1) b : Nat)
  first : last = none → a = 0
  behind : ∀ s, last = some s → 1 ≤ a ∧ sum.last = rectOf s.place ∧ (sum.gone = 0 ↔ s.after = .keep) ∧ Inside w h s.place

theorem right_start (w h outW outH : Nat) : Right w h outW outH (start w h outW outH) none 0 0 := by
  constructor <;> simp [start]

theorem join_same (any : Followed.Any) (t : Followed.State) {w h : Nat} {a b : Rect} (ha : Inside w h a) (hb : Inside w h b) :
    Followed.rectJoin any t (rectOf a) (rectOf b) = rectOf (a.join b) := by
  obtain ⟨a1, a2, -, -⟩ := ha
  obtain ⟨b1, b2, -, -⟩ := hb
  have ea : Followed.rectEmpty any t (rectOf a) = 0 := by simp [Followed.rectEmpty, rectOf]; omega
  have eb : Followed.rectEmpty any t (rectOf b) = 0 := by simp [Followed.rectEmpty, rectOf]; omega
  rw [Followed.rectJoin, ea, eb]
  simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, rectOf, Rect.join]
  congr 1 <;> grind

/-- The limits in samples_above() are never reached. -/
theorem samples_same (any : Followed.Any) (t : Followed.State) {start end_ from_ to : Nat} (less : start < end_) (inside : end_ ≤ from_) (room : 1 ≤ to) :
    Followed.samplesAbove any t start end_ from_ to =
      { start := ((start * to / from_ : Nat) : Int), «end» := (((end_ * to + from_ - 1) / from_ : Nat) : Int) } := by
  obtain ⟨one, most, low⟩ := above less inside room
  have e1 : (end_ : Int) * to + from_ - 1 = ((end_ * to + from_ - 1 : Nat) : Int) := by
    rw [← Int.natCast_mul]; omega
  have e2 : (start : Int) * to = ((start * to : Nat) : Int) := (Int.natCast_mul _ _).symm
  have e3 (a b : Nat) : (a : Int).tdiv b = ((a / b : Nat) : Int) := rfl
  simp only [Followed.samplesAbove, Followed.between, e1, e2, e3, decide_eq_true_eq]
  generalize (end_ * to + from_ - 1) / from_ = q at *
  generalize start * to / from_ = p at *
  congr 1 <;> (repeat' split) <;> omega

/-- In shrink_update, each new row above the changed rectangle has at least one source row
    in it. Thus the intersection used for the marks has positive length. -/
theorem samples_overlap (any : Followed.Any) (t : Followed.State) {top bottom h outH y : Nat}
    (less : top < bottom) (inside : bottom ≤ h) (room : 1 ≤ outH)
    (first : (Followed.samplesAbove any t top bottom h outH).start ≤ y)
    (last : (y : Int) < (Followed.samplesAbove any t top bottom h outH).«end») :
    let below := Followed.samplesAbove any t y (y + 1 : Nat) outH h
    let firstRow := if below.start > top then below.start else (top : Int)
    0 < Followed.between any t 0 below.«end» bottom - firstRow := by
  have pos : 0 < h := by omega
  obtain ⟨_, limit, _⟩ := above less inside room
  simp only [samples_same any t less inside room] at first last
  have row : y + 1 ≤ outH := by omega
  have next : y < y + 1 := Nat.lt_succ_self y
  obtain ⟨one, _, ordered⟩ := above next row pos
  have low : y * h / outH < bottom := by
    have selected : y < (bottom * outH + h - 1) / h := by omega
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le pos, Nat.add_mul, Nat.one_mul] at selected
    rw [Nat.div_lt_iff_lt_mul room]
    omega
  have high : top < ((y + 1) * h + outH - 1) / outH := by
    have selected : top * outH / h < y + 1 := by omega
    rw [Nat.div_lt_iff_lt_mul pos] at selected
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le room, Nat.add_mul, Nat.one_mul]
    omega
  simp only [samples_same any t next row pos, Followed.between, decide_eq_true_eq]
  (repeat' split) <;> omega

theorem count_same (any : Followed.Any) (t : Followed.State) (a canvas p most : Nat) :
    Followed.countPixels any t ((min (most + 1) a : Nat) : Int) canvas p most = ((min (most + 1) (a + min canvas (p + canvas / 16)) : Nat) : Int) := by
  have e : (canvas : Int).tdiv 16 = ((canvas / 16 : Nat) : Int) := rfl
  simp only [Followed.countPixels, e, decide_eq_true_eq]
  repeat' split
  all_goals omega

theorem area_same (any : Followed.Any) (t : Followed.State) (a b : Nat) (ha : a ≤ 8192) (hb : b ≤ 8192) :
    Int.bmod ((Followed.product any t ((a : Int) % 2 ^ 32).toNat ((b : Int) % 2 ^ 32).toNat : Nat) : Int) (2 ^ 32) = ((a * b : Nat) : Int) := by
  have most : a * b ≤ 8192 * 8192 := Nat.mul_le_mul ha hb
  have ea : ((a : Int) % 2 ^ 32).toNat = a := by omega
  have eb : ((b : Int) % 2 ^ 32).toNat = b := by omega
  rw [ea, eb, Followed.product, Nat.mod_eq_of_lt (by omega), Int.bmod_def]
  generalize a * b = c at *
  omega

/-- A step of the C program is one of the definition. -/
theorem next (any : Followed.Any) (t : Followed.State) {w h outW outH : Nat} {sum : FrameSum} {last : Option Step} {a b : Nat} {s : Step} {gone : Int}
    (sizes : Sizes w h outW outH) (right : Right w h outW outH sum last a b) (now : Inside w h s.place) (ends : gone = 0 ↔ s.after = .keep) :
    Right w h outW outH (countFrame any t sum (rectOf s.place) gone) (some s) (a + source w h (part w h last s)) (b + result w h outW outH (part w h last s)) := by
  have ⟨w1, w2, h1, h2, x1, x2, y1, y2⟩ := sizes
  have inside : Inside w h (part w h last s) := part_inside w1 h1 now fun l e => (right.behind l e).2.2.2
  have same : ((if (!(sum.pixels != 0)) then ({ x := 0, y := 0, w := sum.w, h := sum.h } : Followed.Rect)
      else ((if (sum.gone != 0) then (Followed.rectJoin any t sum.last (rectOf s.place)) else rectOf s.place) : Followed.Rect)) : Followed.Rect) = rectOf (part w h last s) := by
    cases last with
    | none =>
      have zero : sum.pixels = 0 := by rw [right.pixels, right.first rfl]; rfl
      simp [zero, right.wide, right.high, part, rectOf]
    | some l =>
      obtain ⟨one, place, stays, before⟩ := right.behind l rfl
      have more : sum.pixels ≠ 0 := by rw [right.pixels]; omega
      by_cases keep : l.after = .keep
      · simp [more, stays.mpr keep, part, keep]
      · have gone : sum.gone ≠ 0 := fun e => keep (stays.mp e)
        simp [more, gone, part, keep, place, join_same any t before now]
  generalize part w h last s = p at *
  obtain ⟨p1, p2, p3, p4⟩ := inside
  have px : (p.x : Int) + p.w = ((p.x + p.w : Nat) : Int) := by omega
  have py : (p.y : Int) + p.h = ((p.y + p.h : Nat) : Int) := by omega
  have ax := above (start := p.x) (end_ := p.x + p.w) (from_ := w) (to := outW) (by omega) p3 x1
  have ay := above (start := p.y) (end_ := p.y + p.h) (from_ := h) (to := outH) (by omega) p4 y1
  have value : countFrame any t sum (rectOf s.place) gone = {
      w := w, h := h, outW := outW, outH := outH, gone, last := rectOf s.place
      pixels := ((min (2 ^ 26 + 1) (a + source w h p) : Nat) : Int)
      results := ((min (2 ^ 24 + 1) (b + result w h outW outH p) : Nat) : Int) } := by
    simp only [countFrame, same]
    simp only [rectOf, right.wide, right.high, right.outWide, right.outHigh, right.pixels, right.results, px, py,
      samples_same any t (show p.x < p.x + p.w by omega) p3 x1, samples_same any t (show p.y < p.y + p.h by omega) p4 y1]
    have dx : (((((p.x + p.w) * outW + w - 1) / w : Nat) : Int) - ((p.x * outW / w : Nat) : Int)) = ((((p.x + p.w) * outW + w - 1) / w - p.x * outW / w : Nat) : Int) := by omega
    have dy : (((((p.y + p.h) * outH + h - 1) / h : Nat) : Int) - ((p.y * outH / h : Nat) : Int)) = ((((p.y + p.h) * outH + h - 1) / h - p.y * outH / h : Nat) : Int) := by omega
    rw [dx, dy, area_same any t h w h2 w2, area_same any t p.h p.w (by omega) (by omega), area_same any t outH outW y2 x2, area_same any t _ _ (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans ay.2.1 y2)) (Nat.le_trans (Nat.sub_le _ _) (Nat.le_trans ax.2.1 x2))]
    have one := count_same any t a (h * w) (p.h * p.w) (2 ^ 26)
    have two := count_same any t b (outH * outW) ((((p.y + p.h) * outH + h - 1) / h - p.y * outH / h) * (((p.x + p.w) * outW + w - 1) / w - p.x * outW / w)) (2 ^ 24)
    simp only [source, result, counted]
    rw [Nat.mul_comm w h, Nat.mul_comm p.w p.h, Nat.mul_comm outW outH, Nat.mul_comm (((p.x + p.w) * outW + w - 1) / w - p.x * outW / w)]
    rw [Followed.FrameSum.mk.injEq]
    exact ⟨rfl, rfl, rfl, rfl, one, two, rfl, rfl⟩
  rw [value]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp, ?_⟩
  intro l e
  obtain rfl := Option.some.inj e
  refine ⟨?_, rfl, ends, now⟩
  have : 1 ≤ source w h p := by
    have := Nat.mul_le_mul p1 p2
    have := Nat.mul_le_mul w1 h1
    unfold source counted
    omega
  omega

/- ---- The first frames of an animation ---- -/

/-- The sum is right for the first n frames. -/
def After (m : Movie) (outW outH n : Nat) (sum : FrameSum) : Prop :=
  Right m.w m.h outW outH sum (lastOf none (m.steps.take n))
    ((parts m.w m.h none (m.steps.take n)).map (source m.w m.h)).sum
    ((parts m.w m.h none (m.steps.take n)).map (result m.w m.h outW outH)).sum

theorem after_start (m : Movie) (outW outH : Nat) : After m outW outH 0 (start m.w m.h outW outH) := right_start _ _ _ _

theorem after_next (any : Followed.Any) (t : Followed.State) {m : Movie} {outW outH n : Nat} {sum : FrameSum} {s : Step} {gone : Int}
    (sizes : Sizes m.w m.h outW outH) (now : After m outW outH n sum) (get : m.steps[n]? = some s) (inside : Inside m.w m.h s.place)
    (ends : gone = 0 ↔ s.after = .keep) : After m outW outH (n + 1) (countFrame any t sum (rectOf s.place) gone) := by
  have more : m.steps.take (n + 1) = m.steps.take n ++ [s] := by rw [List.take_add_one, get]; rfl
  have last : lastOf none (m.steps.take n ++ [s]) = some s := by simp [lastOf]
  unfold After at now ⊢
  rw [more, last, parts_append]
  simp only [parts, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact next any t sizes now inside ends

/-- It never has more than the definition, and the same with all frames. So nobody refuses an animation because of its frames
    that the definition allows. -/
theorem after_all {m : Movie} {outW outH n : Nat} {sum : FrameSum} (some : m.steps ≠ []) (now : After m outW outH n sum) :
    sum.pixels ≤ m.pixels ∧ sum.results ≤ m.pixelsIn outW outH ∧
    (n = m.steps.length → sum.pixels = (min (2 ^ 26 + 1) m.pixels : Nat) ∧ sum.results = (min (2 ^ 24 + 1) (m.pixelsIn outW outH) : Nat)) := by
  refine ⟨?_, ?_, fun all => ?_⟩
  · rw [now.pixels, pixels_eq m some, ← List.take_append_drop n m.steps, parts_append]
    simp only [List.take_append_drop, List.map_append, List.sum_append]
    omega
  · rw [now.results, pixelsIn_eq m outW outH some, ← List.take_append_drop n m.steps, parts_append]
    simp only [List.take_append_drop, List.map_append, List.sum_append]
    omega
  · unfold After at now
    rw [all, List.take_length] at now
    exact ⟨by rw [now.pixels, pixels_eq m some], by rw [now.results, pixelsIn_eq m outW outH some]⟩

end Kotsubu.Spec.Frames
