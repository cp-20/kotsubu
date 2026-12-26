import Spec.BmpSame

/-! # The C program finds each pixel of a bitmap where the definition does

The rows, the runs, and all together. See BmpSame.lean. -/

namespace Kotsubu.Spec.Bmp.Same

open Places
open Followed

variable {any : Any} {s : State}

/-! ## Rows -/

theorem index_is {f : File} {data : Nat → Nat} (has : Has f data) {i bits x : Nat} (depth : bits = 1 ∨ bits = 4 ∨ bits = 8)
    (few : x < 8192) (inside : i + x * bits / 8 < f.size) :
    bitmapSaysIndex any s (fun k => data (i + k)) bits x = value f i bits x := by
  have byte := byte_small f (i + x * bits / 8)
  rcases depth with rfl | rfl | rfl
  · have a : x % 2 ^ 32 = x := by omega
    simp only [Nat.mul_one] at inside byte
    have shift : (7 + (2 ^ 32 - x % 8)) % 2 ^ 32 = 7 - x % 8 := by omega
    have shift' : 8 - 1 - x % 8 = 7 - x % 8 := by omega
    simp only [bitmapSaysIndex, value, a, has _ inside, shift, shift', Nat.shiftRight_eq_div_pow, Nat.mul_one]
    simp
  · have a : (x * 4) % 2 ^ 32 = x * 4 := by omega
    simp only [bitmapSaysIndex, value, a, has _ inside]
    have side : x * 4 % 8 = 0 ∨ x * 4 % 8 = 4 := by omega
    rcases side with e | e <;> simp [e] <;> omega
  · have a : (x * 8) % 2 ^ 32 = x * 8 := by omega
    simp only [bitmapSaysIndex, value, a, has _ inside]
    simp only [show x * 8 % 8 = 0 by omega]
    simp

/-- The place of each row in the file and in the picture. The C program calls read_row() for the first h of them. -/
def line (any : Any) (s : State) (start : Nat) (w h depth up : Int) : Nat → BitmapRow
  | 0 => bitmapSaysFirst any s start w h up
  | i + 1 => bitmapSaysNext any s (line any s start w h depth up i) w depth up

def size (w bits : Nat) : Nat := (w * bits + 7) / 8

theorem size_is {w bits : Nat} (wide : w ≤ 8192) (deep : bits ≤ 32) : bitmapSaysSize any s w bits = size w bits := by
  have := Nat.mul_le_mul wide deep
  have a : ((w : Int) % 2 ^ 64).toNat = w := by omega
  have b : ((bits : Int) % 2 ^ 64).toNat = bits := by omega
  simp only [bitmapSaysSize, a, b, size]
  omega

theorem line_is {start w h bits i : Nat} (wide : w ≤ 8192) (deep : bits ≤ 32) (start' : start < 2 ^ 32) (few : i ≤ 8192) (down : Bool) :
    line any s start w h bits (if down then 0 else 1) i =
      ⟨(walk w h start ((size w bits + 3) / 4 * 4) down i).1, (walk w h start ((size w bits + 3) / 4 * 4) down i).2⟩ := by
  have small : size w bits ≤ 32769 := by have := Nat.mul_le_mul wide deep; unfold size; omega
  induction i with
  | zero => cases down <;> simp [line, bitmapSaysFirst, walk]
  | succ i ih =>
    have before := ih (by omega)
    have pos : (walk w h start ((size w bits + 3) / 4 * 4) down i).1 ≤ 2 ^ 40 := by
      rw [walk_row]
      have := Nat.mul_le_mul (show i ≤ 8192 by omega) (show (size w bits + 3) / 4 * 4 ≤ 32772 by omega)
      dsimp; omega
    rw [line, before]
    simp only [bitmapSaysNext, size_is wide deep, walk]
    rw [BitmapRow.mk.injEq]
    refine ⟨by omega, ?_⟩
    cases down <;> simp <;> omega

theorem inside_is {w h : Nat} (some : 0 < w) {i : Nat} (down : Bool) (start stride : Nat) :
    bitmapSaysInside any s ⟨(walk w h start stride down i).1, (walk w h start stride down i).2⟩ w h ≠ 0 ↔ i < h := by
  simp only [bitmapSaysInside, ne_zero, Bool.and_eq_true, decide_eq_true_eq, walk_row]
  have flat (a : Int) : a * w ≤ w * h - w ↔ a ≤ (h : Int) - 1 := by
    rw [show (w : Int) * h - w = (h - 1) * w by rw [Int.sub_mul, Int.mul_comm]; omega]
    exact Int.mul_le_mul_right (by omega)
  have sign (a : Int) : a * w ≥ 0 ↔ a ≥ 0 := by
    exact Int.mul_nonneg_iff_of_pos_right (by omega)
  rw [flat, sign]
  cases down <;> simp <;> omega

/-! ## Runs -/

theorem place {i : Nat} (small : i < 2 ^ 62) : (Int.bmod ((i : Nat) : Int) (2 ^ 64)).toNat = i := by
  rw [Int.bmod_eq_of_le] <;> omega

theorem count_place {i : Nat} (small : i < 256) : Int.bmod ((i : Nat) : Int) (2 ^ 32) = i := by
  rw [Int.bmod_eq_of_le] <;> omega

theorem upper (n : Nat) : Int.tdiv (n : Int) 16 = (n / 16 : Nat) := rfl
theorem lower (n : Nat) : Int.tmod (n : Int) 16 = (n % 16 : Nat) := rfl

theorem run_is {f : File} {data : Nat → Nat} (has : Has f data) (limit : f.size ≤ 8388608) {bits : Nat} (depth : bits = 4 ∨ bits = 8)
    {start k : Nat} (inside : start + (if bits = 4 then k / 2 else k) < f.size) :
    bitmapSaysRun any s data start bits k = (Run.index ⟨0, start, false⟩ f bits k : Nat) := by
  rcases depth with rfl | rfl
  · simp only [ite_true] at inside
    have a : (start + k / 2) % 2 ^ 64 = start + k / 2 := by omega
    simp only [bitmapSaysRun, a, place (show start + k / 2 < 2 ^ 62 by omega), has _ inside, Run.index, upper, lower]
    by_cases even : k % 2 = 0 <;> simp [even]
  · simp only [show ¬(8 : Nat) = 4 by decide, ite_false] at inside
    have a : (start + k) % 2 ^ 64 = start + k := by omega
    simp only [bitmapSaysRun, a, place (show start + k < 2 ^ 62 by omega), has _ inside, Run.index]
    simp

/-- An index, or -1 for black -/
def code : Option Nat → Int
  | none => -1
  | some i => i

section
variable {f : File} {data : Nat → Nat} {h : Header} {x y : Nat}

/-- The C program counts the rows from the top, and by their first pixel. -/
structure Match (f : File) (h : Header) (now : BitmapCursor) (c : Cursor) : Prop where
  pos : now.pos = c.pos
  x : now.x = c.x
  left : c.x ≤ h.w
  row : c.y < h.h → now.row = ((h.h - 1 - c.y : Nat) : Int) * h.w
  over : h.h ≤ c.y → now.row < 0
  status : now.status = 0
  index : now.index = code c.index
  near : c.pos ≤ f.size + 1

/-- The steps of the C program, as long as the last one asks for more -/
inductive Runs (any : Any) (s : State) (data : Nat → Nat) (length : Nat) (w depth watch : Int) (first : BitmapCursor) : BitmapCursor → Prop where
  | begin : Runs any s data length w depth watch first first
  | step {now} (run : Runs any s data length w depth watch first now) (more : now.status = 0) (row : 0 ≤ now.row) :
    Runs any s data length w depth watch first (bitmapSaysStep any s now data length w depth watch)

/-- The pixel that is followed, by its place in the picture -/
def watched (h : Header) (x y : Nat) : Nat := (h.h - 1 - y) * h.w + x

theorem painted_is {now : BitmapCursor} {c : Cursor} (same : Match f h now c) (hx : x < h.w) (hy : y < h.h) (row : c.y < h.h)
    (r : Run) (next : Nat) (near : next ≤ f.size + 1) (few : r.count < 256) {index : Int}
    (seen : y = c.y → c.x ≤ x → x < min h.w (c.x + r.count) → index = (r.index f h.bits (x - c.x) : Nat)) :
    Match f h ⟨next, if now.x + Int.bmod ((r.count : Nat) : Int) (2 ^ 32) < h.w then now.x + Int.bmod ((r.count : Nat) : Int) (2 ^ 32) else h.w,
        now.row, 0,
        if now.row + now.x ≤ watched h x y ∧ (watched h x y : Int) < now.row +
          (if now.x + Int.bmod ((r.count : Nat) : Int) (2 ^ 32) < h.w then now.x + Int.bmod ((r.count : Nat) : Int) (2 ^ 32) else h.w)
        then index else now.index⟩
      (paint f h x y c r next) := by
  have stop : (if now.x + Int.bmod ((r.count : Nat) : Int) (2 ^ 32) < h.w then now.x + Int.bmod ((r.count : Nat) : Int) (2 ^ 32) else (h.w : Int)) =
      (min h.w (c.x + r.count) : Nat) := by
    rw [count_place few, same.x]; split <;> omega
  have hit := run_hit (first := c.x) hx hy row (Nat.min_le_left h.w (c.x + r.count))
  dsimp at hit
  have here := same.row row
  rw [stop]
  have both : (now.row + now.x ≤ watched h x y ∧ (watched h x y : Int) < now.row + (min h.w (c.x + r.count) : Nat)) ↔
      y = c.y ∧ c.x ≤ x ∧ x < min h.w (c.x + r.count) := by
    rw [here, same.x, watched]
    have cast : ((h.h - 1 - c.y : Nat) : Int) * h.w = ((h.h - 1 - c.y) * h.w : Nat) := by rw [Int.natCast_mul]
    rw [cast]
    constructor
    · intro ⟨a, b⟩
      have := hit.mp ⟨by omega, by omega⟩
      exact ⟨this.1, this.2.1, this.2.2.1⟩
    · rintro ⟨rfl, a, b⟩
      omega
  refine ⟨rfl, rfl, Nat.min_le_left _ _, same.row, same.over, rfl, ?_, near⟩
  simp only [paint, both]
  by_cases inside : y = c.y ∧ c.x ≤ x ∧ x < min h.w (c.x + r.count)
  · rw [ite_eq_left inside, ite_eq_left inside]
    exact seen inside.1 inside.2.1 inside.2.2
  · rw [ite_eq_right inside, ite_eq_right inside]
    exact same.index

/-- How far the pixel is from the start of a run that has it -/
theorem distance {now : BitmapCursor} {c : Cursor} (same : Match f h now c) (row : c.y < h.h) (wide : h.w ≤ 8192)
    (hx : x < h.w) (line : y = c.y) (after : c.x ≤ x) :
    (((watched h x y : Int) - (now.row + now.x)) % 2 ^ 32).toNat = x - c.x := by
  subst line
  rw [same.row row, same.x, watched, ← Int.natCast_mul]
  omega

section steps
variable {now : BitmapCursor} {bits w : Nat} {watch : Int}

theorem step_last (short : f.size < now.pos + 2) (limit : f.size ≤ 8388608) (near : now.pos ≤ f.size + 1) (row : now.row = 0) (x : now.x = w) :
    bitmapSaysStep any s now data f.size w bits watch = { now with status := 1 } := by
  have a : (now.pos + 2) % 2 ^ 64 = now.pos + 2 := by omega
  simp only [bitmapSaysStep, a]
  simp [short, row, x]

/-- What a step reads, when there is another code -/
structure Code (f : File) (data : Nat → Nat) (now : BitmapCursor) (n v : Nat) : Prop where
  two : (now.pos + 2) % 2 ^ 64 = now.pos + 2
  more : ¬now.pos + 2 > f.size
  first : data (Int.bmod ((now.pos : Nat) : Int) (2 ^ 64)).toNat = n
  second : data (Int.bmod (((now.pos + 1) % 2 ^ 64 : Nat) : Int) (2 ^ 64)).toNat = v
  small : now.pos ≤ 8388608

theorem code_is (has : Has f data) (limit : f.size ≤ 8388608) (long : now.pos + 2 ≤ f.size) :
    Code f data now (f.get! now.pos).toNat (f.get! (now.pos + 1)).toNat := by
  refine ⟨by omega, by omega, ?_, ?_, by omega⟩
  · rw [place (by omega), has _ (by omega)]
  · rw [Nat.mod_eq_of_lt (show now.pos + 1 < 2 ^ 64 by omega), place (by omega), has _ (by omega)]

variable {n v : Nat}

theorem step_row (c : Code f data now 0 0) :
    bitmapSaysStep any s now data f.size w bits watch = ⟨now.pos + 2, 0, now.row - w, 0, now.index⟩ := by
  simp only [bitmapSaysStep, c.two, c.more, c.first, c.second]
  simp

theorem step_end (c : Code f data now 0 1) :
    bitmapSaysStep any s now data f.size w bits watch = ⟨now.pos + 2, now.x, now.row, 1, now.index⟩ := by
  simp only [bitmapSaysStep, c.two, c.more, c.first, c.second]
  simp

theorem step_delta (has : Has f data) (c : Code f data now 0 2) (long : now.pos + 4 ≤ f.size) (inside : now.x + (f.get! (now.pos + 2)).toNat ≤ w) :
    bitmapSaysStep any s now data f.size w bits watch =
      ⟨now.pos + 4, now.x + (f.get! (now.pos + 2)).toNat, now.row - (f.get! (now.pos + 3)).toNat * w, 0, now.index⟩ := by
  have small := c.small
  have a : (now.pos + 4) % 2 ^ 64 = now.pos + 4 := by omega
  have b : (now.pos + 3) % 2 ^ 64 = now.pos + 3 := by omega
  have right : data (now.pos + 2) = (f.get! (now.pos + 2)).toNat := has _ (by omega)
  have up : data (now.pos + 3) = (f.get! (now.pos + 3)).toNat := has _ (by omega)
  simp only [bitmapSaysStep, c.two, c.more, c.first, c.second, a, b, place (show now.pos + 2 < 2 ^ 62 by omega),
    place (show now.pos + 3 < 2 ^ 62 by omega), right, up]
  simp [Nat.not_lt.mpr long, Int.not_lt.mpr inside]

/-- The next pixel behind a run -/
def behind (now : BitmapCursor) (w count : Nat) : Int :=
  if now.x + Int.bmod ((count : Nat) : Int) (2 ^ 32) < w then now.x + Int.bmod ((count : Nat) : Int) (2 ^ 32) else w

theorem step_repeat (c : Code f data now n v) (some : n ≠ 0) :
    bitmapSaysStep any s now data f.size w bits watch = ⟨now.pos + 2, behind now w n, now.row, 0,
      if now.row + now.x ≤ watch ∧ watch < now.row + behind now w n then
        bitmapSaysRun any s data (now.pos + 1) bits (if bits = 4 then ((watch - (now.row + now.x)) % 2 ^ 32).toNat % 2 else 0)
      else now.index⟩ := by
  have small := c.small
  have a : (now.pos + 1) % 2 ^ 64 = now.pos + 1 := by omega
  have four : ((bits : Int) = 4) = (bits = 4) := propext (by omega)
  simp only [bitmapSaysStep, c.two, c.more, c.first, a, behind]
  have two : (now.pos + 2) % 18446744073709551616 = now.pos + 2 := c.two
  simp [some, four, two, Nat.not_lt.mpr (Nat.le_of_not_gt c.more)]

theorem step_own (c : Code f data now 0 v) (some : 3 ≤ v) (byte : v < 256) {used : Nat} (bytes : used = if bits = 4 then (v + 1) / 2 else v)
    (long : now.pos + 2 + used ≤ f.size) :
    bitmapSaysStep any s now data f.size w bits watch = ⟨now.pos + 2 + used + used % 2, behind now w v, now.row, 0,
      if now.row + now.x ≤ watch ∧ watch < now.row + behind now w v then
        bitmapSaysRun any s data (now.pos + 2) bits ((watch - (now.row + now.x)) % 2 ^ 32).toNat
      else now.index⟩ := by
  have small := c.small
  have most : used ≤ 256 := by rw [bytes]; split <;> omega
  have a : (now.pos + 2 + used) % 2 ^ 64 = now.pos + 2 + used := by omega
  have b : (now.pos + 2 + used + used % 2) % 2 ^ 64 = now.pos + 2 + used + used % 2 := by omega
  have four : ((bits : Int) = 4) = (bits = 4) := propext (by omega)
  have half : (if bits = 4 then (v + 1) % 2 ^ 32 / 2 else v) = used := by rw [bytes]; split <;> omega
  simp only [bitmapSaysStep, c.two, c.more, c.first, c.second, decide_false, Bool.false_eq_true, ite_false, bne_self_eq_false, beq_self_eq_true,
    Bool.true_and, beq_iff_eq, show ¬v = 0 by omega, show ¬v = 1 by omega, show ¬v = 2 by omega, four, half, a, b,
    decide_eq_true_eq, Nat.not_lt.mpr long, ite_true, Bool.and_eq_true, behind, GT.gt]
  congr

end steps

/-- If the definition gets to the end of the runs, so does the C program, with the same index. -/
theorem follow (has : Has f data) (limit : f.size ≤ 8388608) (depth : h.bits = 4 ∨ h.bits = 8) (hx : x < h.w) (hy : y < h.h)
    (wide : h.w ≤ 8192) {first : BitmapCursor} (fuel : Nat) (now : BitmapCursor) (c : Cursor) (same : Match f h now c)
    (run : Runs any s data f.size h.w h.bits (watched h x y) first now) (result : Option Nat) (ok : runs f h x y fuel c = some result) :
    ∃ last, Runs any s data f.size h.w h.bits (watched h x y) first last ∧ (last.status = 1 ∨ last.status = 0 ∧ last.row < 0) ∧
      last.index = code result := by
  induction fuel generalizing now c with
  | zero => simp [runs] at ok
  | succ fuel ih =>
    rw [runs] at ok
    dsimp only at ok
    by_cases over : h.h ≤ c.y
    · rw [ite_eq_left over] at ok
      cases ok
      exact ⟨now, run, .inr ⟨same.status, same.over over⟩, same.index⟩
    rw [ite_eq_right over] at ok
    have row : c.y < h.h := by omega
    have line := same.row row
    have up : 0 ≤ now.row := by rw [line, ← Int.natCast_mul]; exact Int.natCast_nonneg _
    have go := Runs.step run same.status up
    have pos := same.pos
    have near := same.near
    by_cases short : f.size < c.pos + 2
    · rw [ite_eq_left short] at ok
      split at ok
      · next done =>
        cases ok
        have zero : now.row = 0 := by rw [line, show h.h - 1 - c.y = 0 by omega]; simp
        rw [step_last (by rw [pos]; exact short) limit (by rw [pos]; exact near) zero (by rw [same.x, done.2])] at go
        exact ⟨_, go, .inl rfl, same.index⟩
      · cases ok
    rw [ite_eq_right short] at ok
    have read := code_is (now := now) has limit (by omega)
    rw [pos] at read
    have less := byte_small f c.pos
    have less' := byte_small f (c.pos + 1)
    generalize (f.get! c.pos).toNat = n at read less ok
    generalize (f.get! (c.pos + 1)).toNat = v at read less' ok
    by_cases some : n ≠ 0
    · rw [ite_eq_left some] at ok
      rw [step_repeat read some] at go
      refine ih _ _ (painted_is same hx hy row ⟨n, c.pos + 1, true⟩ (c.pos + 2) (by omega) less ?_) (pos ▸ go) ok
      intro y' after before
      rw [distance same row wide hx y' after, run_is has limit depth
        (by have := read.more; rcases depth with d | d <;> simp [d] <;> omega)]
      simp only [Run.index, Bool.false_eq_true, ite_false, ite_true]
      have zero : (x - c.x) % 2 / 2 = 0 := by omega
      rcases depth with d | d <;> simp [d, zero]
    rw [ite_eq_right some] at ok
    obtain rfl : n = 0 := by omega
    by_cases next : v = 0
    · subst next
      rw [ite_eq_left rfl] at ok
      rw [step_row read] at go
      refine ih _ _ ?_ go ok
      refine ⟨by rw [← pos], rfl, Nat.zero_le _, fun more => ?_, fun top => ?_, rfl, same.index, by dsimp; omega⟩
      · dsimp at more ⊢
        rw [line, show h.h - 1 - c.y = (h.h - 1 - (c.y + 1)) + 1 by omega, Int.natCast_add, Int.add_mul]; simp
      · dsimp at top ⊢
        rw [line, show h.h - 1 - c.y = 0 by omega]; simp; omega
    rw [ite_eq_right next] at ok
    by_cases stop : v = 1
    · subst stop
      rw [ite_eq_left rfl] at ok
      cases ok
      rw [step_end read] at go
      exact ⟨_, go, .inl rfl, same.index⟩
    rw [ite_eq_right stop] at ok
    by_cases delta : v = 2
    · subst delta
      rw [ite_eq_left rfl] at ok
      split at ok
      · cases ok
      split at ok
      · cases ok
      next long right =>
      have x' := same.x
      rw [step_delta has read (by omega) (by rw [pos, x']; omega)] at go
      refine ih _ _ ?_ go ok
      have up := signed_delta (w := h.w) (by omega) row (f.get! (c.pos + 3)).toNat
      dsimp at up
      refine ⟨by rw [← pos], by dsimp; rw [pos, x'], by dsimp; omega, fun more => ?_, fun top => ?_, rfl, same.index, by dsimp; omega⟩
      · dsimp at more ⊢
        rw [ite_eq_right (by omega)] at up
        rw [line, pos, up]
      · dsimp at top ⊢
        rw [ite_eq_left (by omega)] at up
        rw [line, pos]; exact up
    rw [ite_eq_right delta] at ok
    generalize usedEq : (if h.bits = 4 then (v + 1) / 2 else v) = used at ok
    split at ok
    · cases ok
    next long =>
    rw [step_own read (by omega) less' usedEq.symm (by omega)] at go
    refine ih _ _ (painted_is same hx hy row ⟨v, c.pos + 2, false⟩ (c.pos + 2 + used + used % 2) (by omega) less' ?_) (pos ▸ go) ok
    intro y' after before
    have few : x - c.x < v := by dsimp at before; omega
    rw [distance same row wide hx y' after, run_is has limit depth
      (by rcases depth with d | d <;> simp [d] at usedEq ⊢ <;> omega)]
    rfl

end

/-! ## The whole picture -/

/-- A channel of a color by its number in the C program -/
def part (c : Color) (k : Nat) : UInt8 := if k = 0 then c.r else if k = 1 then c.g else if k = 2 then c.b else c.a

/-- What the C code has to put at (x, y), by its own program: `h` is its layout.

    With runs, that is the index with which the steps end, or black without one. Otherwise, read_row()
    has got there and has the whole row. A pixel in it is an index too, or it has fields. The proof of
    the reader compares each field with the one of `low` and `n`, if the mask has just those bits. -/
def Shows (any : Any) (s : State) (data : Nat → Nat) (length : Nat) (h : BitmapLayout) (x y : Nat) (c : Color) : Prop :=
  if h.compression = 1 ∨ h.compression = 2 then
    ∃ last, Runs any s data length h.w h.depth (y * h.w + x : Nat) (bitmapSaysBegin any s h.start h.w (h.w * h.h : Nat)) last ∧
      (last.status = 1 ∨ last.status = 0 ∧ last.row < 0) ∧
      pack c = if last.index < 0 then 4278190080 else bitmapSaysColor any s h data last.index.toNat
  else
    ∃ i, let row := line any s h.start h.w h.h h.depth (if h.down = 0 then 1 else 0)
      (∀ j, j ≤ i → bitmapSaysInside any s (row j) h.w h.h ≠ 0) ∧
      (row i).line = (y * h.w : Nat) ∧ (row i).pos + bitmapSaysSize any s h.w h.depth ≤ length ∧
      if h.depth ≤ 8 then
        pack c = bitmapSaysColor any s h data (bitmapSaysIndex any s (fun k => data ((row i).pos + k)) h.depth x)
      else ∀ k, k < 4 → ∃ low n, low + n ≤ 32 ∧ bitmapSaysMask any s h data k = bitmapSaysMost any s n * 2 ^ low ∧
        (part c k).toNat = bitmapSaysLevel any s (bitmapSaysField any s low n)
          (bitmapSaysWord any s data ((row i).pos + x * (h.depth / 8)) (h.depth / 8))

theorem begins (h : Header) (some : 0 < h.h) (f : File) (start : h.start ≤ f.size + 1) :
    Match f h (bitmapSaysBegin any s h.start h.w (h.w * h.h : Nat)) { pos := h.start } := by
  refine ⟨rfl, rfl, Nat.zero_le _, fun _ => ?_, fun top => by dsimp at top; omega, rfl, rfl, start⟩
  change ((h.w * h.h : Nat) : Int) - h.w = ((h.h - 1 - 0 : Nat) : Int) * h.w
  obtain ⟨k, e⟩ : ∃ k, h.h = k + 1 := ⟨h.h - 1, by omega⟩
  rw [e, Nat.mul_comm, Nat.succ_mul, Int.natCast_add, Int.natCast_mul]
  simp

theorem shows_runs {f : File} {data : Nat → Nat} {h : Header} (has : Has f data) (limit : f.size ≤ 8388608) (ok : Fine f h)
    (start : h.start < 2 ^ 32) {x y : Nat} (hx : x < h.w) (hy : y < h.h) (packed : h.compression = 1 ∨ h.compression = 2) {c : Color}
    (color : pixel f h x y = some c) : Shows any s data f.size (form h) x y c := by
  have depth : h.bits = 4 ∨ h.bits = 8 := by have := ok.depth; omega
  have mode : (h.compression = 1 || h.compression = 2) = true := by simpa using packed
  rw [pixel, ite_eq_left mode] at color
  obtain ⟨index, found, rfl⟩ := Option.map_eq_some_iff.mp color
  rw [Shows, ite_eq_left (show (form h).compression = 1 ∨ (form h).compression = 2 from packed)]
  have near : h.start ≤ f.size + 1 := by
    obtain ⟨n, eq⟩ : ∃ n, f.size = n + 1 := ⟨f.size - 1, by have := ok.first; omega⟩
    have high := ok.high; have wide := ok.wide
    by_cases short : f.size < h.start + 2
    · have none : runs f h x (h.h - 1 - y) f.size { pos := h.start } = none := by
        rw [eq, runs]
        dsimp only
        rw [ite_eq_right (by omega), ite_eq_left short, ite_eq_right (by omega)]
      rw [none] at found; cases found
    · omega
  obtain ⟨last, run, over, same⟩ := follow has limit depth hx (y := h.h - 1 - y) (by omega) ok.wide.2 f.size _ _
    (begins (any := any) (s := s) h ok.high.1 f near) .begin index found
  have place : watched h x (h.h - 1 - y) = y * h.w + x := by unfold watched; congr 2; omega
  rw [place] at run
  refine ⟨last, run, over, ?_⟩
  rw [same]
  cases index with
  | none =>
    rw [ite_eq_left (by decide)]
    change pack blackPixel = 4278190080
    simp [pack, blackPixel]
  | some i =>
    rw [ite_eq_right (by simp [code])]
    change pack (palette f h i) = bitmapSaysColor any s (form h) data i
    exact (color_is has limit ok start (by omega) i).symm

theorem shows_rows {f : File} {data : Nat → Nat} {h : Header} (has : Has f data) (limit : f.size ≤ 8388608) (ok : Fine f h)
    (start : h.start < 2 ^ 32) {x y : Nat} (hx : x < h.w) (hy : y < h.h) (plain : ¬(h.compression = 1 ∨ h.compression = 2)) {c : Color}
    (color : pixel f h x y = some c) : Shows any s data f.size (form h) x y c := by
  have wide := ok.wide; have high := ok.high; have depths := ok.depth
  have deep : h.bits ≤ 32 := by omega
  rw [pixel, ite_eq_right (by simpa using plain), row] at color
  dsimp only at color
  rw [Option.ite_none_right_eq_some] at color
  obtain ⟨enough, eq⟩ := color
  rw [Shows, ite_eq_right (show ¬((form h).compression = 1 ∨ (form h).compression = 2) from plain)]
  have turn : (if (form h).down = 0 then 1 else 0 : Int) = if h.down then 0 else 1 := by cases e : h.down <;> simp [form, e]
  obtain ⟨before, at_⟩ := walk_at h.w h.h h.start ((size h.w h.bits + 3) / 4 * 4) h.down hy
  let i := if h.down then y else h.h - 1 - y
  have lines (j : Nat) (few : j ≤ i) : line any s (form h).start (form h).w (form h).h (form h).depth (if (form h).down = 0 then 1 else 0) j =
      ⟨(walk h.w h.h h.start ((size h.w h.bits + 3) / 4 * 4) h.down j).1, (walk h.w h.h h.start ((size h.w h.bits + 3) / 4 * 4) h.down j).2⟩ := by
    rw [turn]; exact line_is wide.2 deep start (by have : i < h.h := before; omega) h.down
  refine ⟨i, ?_⟩
  dsimp only
  refine ⟨fun j few => ?_, ?_⟩
  · rw [lines j few]; exact (inside_is wide.1 h.down _ _).mpr (by have : i < h.h := before; omega)
  rw [lines i (Nat.le_refl _), show walk h.w h.h h.start ((size h.w h.bits + 3) / 4 * 4) h.down i = _ from at_]
  have fits : h.start + i * ((size h.w h.bits + 3) / 4 * 4) + size h.w h.bits ≤ f.size := enough
  have shown : Places.color f h (value f (h.start + i * ((size h.w h.bits + 3) / 4 * 4)) h.bits x) = c := Option.some.inj eq
  generalize h.start + i * ((size h.w h.bits + 3) / 4 * 4) = pos at fits shown ⊢
  subst shown
  refine ⟨by simp [form], by dsimp; rw [show bitmapSaysSize any s (form h).w (form h).depth = size h.w h.bits from size_is wide.2 deep]; exact fits, ?_⟩
  by_cases small : h.bits ≤ 8
  · rw [ite_eq_left (show (form h).depth ≤ 8 from small), Places.color, ite_eq_left small]
    have inside : pos + x * h.bits / 8 < f.size := by
      have depth : h.bits = 1 ∨ h.bits = 4 ∨ h.bits = 8 := by omega
      unfold size at fits
      rcases depth with d | d | d <;> rw [d] at fits ⊢ <;> omega
    rw [← index_is (any := any) (s := s) has (by omega) (by omega) inside]
    exact (color_is has limit ok start small _).symm
  · rw [ite_eq_right (show ¬(form h).depth ≤ 8 from small), Places.color, ite_eq_right small]
    intro k few
    have shape := mask_is (any := any) (s := s) has ok small few
    refine ⟨(field f h k).low, (field f h k).bits, shape.1, ?_, ?_⟩
    · rw [most_is (by have := shape.1; omega)]; exact shape.2
    have bytes : h.bits / 8 = 2 ∨ h.bits / 8 = 3 ∨ h.bits / 8 = 4 := by omega
    have inside : pos + x * (h.bits / 8) + h.bits / 8 ≤ f.size := by
      have depth : h.bits = 16 ∨ h.bits = 24 ∨ h.bits = 32 := by omega
      unfold size at fits
      rcases depth with d | d | d <;> rw [d] at fits ⊢ <;> omega
    have same := word_is (any := any) (s := s) has bytes inside (by omega)
    change _ = bitmapSaysLevel any s _ (bitmapSaysWord any s data (pos + x * (h.bits / 8)) (h.bits / 8))
    rw [same, level_is (by have := shape.1; omega),
      show value f pos h.bits x = word f (pos + x * (h.bits / 8)) (h.bits / 8) by rw [value, ite_eq_right small]]
    generalize word f (pos + x * (h.bits / 8)) (h.bits / 8) = v
    have four : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases four with rfl | rfl | rfl | rfl <;> rfl

/-- For every file whose pixel the definition of BmpPlaces.lean knows, within the limits of the reader:
    the C program accepts it, has the same size, and shows the same color there. -/
theorem shows {f : File} {data : Nat → Nat} (has : Has f data) (limit : f.size ≤ 8388608) {x y w h : Nat} {c : Color}
    (answer : read f x y = some (w, h, c)) (hx : x < w) (hy : y < h) :
    let layout := bitmapSaysLayout any s data
    bitmapSaysAccepts any s data f.size ≠ 0 ∧ layout.w = w ∧ layout.h = h ∧ Shows any s data f.size layout x y c := by
  unfold Places.read at answer
  dsimp only at answer
  split at answer
  case isFalse => cases answer
  next accepted =>
  obtain ⟨c', color, eq⟩ := Option.map_eq_some_iff.mp answer
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  have ok := fine accepted
  have start : (layout f).start < 2 ^ 32 := word_small f 10 4
  dsimp only
  rw [layout_is has ok.first (by rcases ok.kind with k | k | k | k | k | k <;> simp [k]) ok.whole]
  refine ⟨accepts_is has limit ok, rfl, rfl, ?_⟩
  by_cases packed : (layout f).compression = 1 ∨ (layout f).compression = 2
  · exact shows_runs has limit ok start hx hy packed color
  · exact shows_rows has limit ok start hx hy packed color

theorem positive {f : File} {m : Movie} (ok : readBmp f = .ok m) : 0 < m.w ∧ 0 < m.h := by
  rw [readBmp, ReadFacts.bind_ok] at ok
  obtain ⟨h, parsed, next⟩ := ok
  obtain ⟨_, _, next⟩ := ReadFacts.bind_ok.mp next
  have k := (known parsed).2
  by_cases packed : (h.compression = 1 || h.compression = 2) = true
  · rw [ite_eq_left packed, ReadFacts.bind_ok] at next
    obtain ⟨_, _, eq⟩ := next
    cases ReadFacts.pure_ok.mp eq
    exact ⟨k.width, k.height⟩
  · rw [ite_eq_right packed, ReadFacts.bind_ok] at next
    obtain ⟨_, _, eq⟩ := next
    cases ReadFacts.pure_ok.mp eq
    exact ⟨k.width, k.height⟩

/-- For every BMP file that the definition reads, within the limits of our reader: the C program
    accepts it, and at each pixel it shows the color of the definition, whatever `data` has behind
    the end of the file. -/
theorem complete {f : File} {m : Movie} (ok : readBmp f = .ok m) (limit : f.size ≤ 8388608) (wide : m.w ≤ 8192) (high : m.h ≤ 8192)
    (area : m.w * m.h ≤ 4194304) {data : Nat → Nat} (has : Has f data) :
    bitmapSaysAccepts any s data f.size ≠ 0 ∧ (bitmapSaysLayout any s data).w = m.w ∧ (bitmapSaysLayout any s data).h = m.h ∧
    ∀ x y, x < m.w → y < m.h →
      ∃ c, Shows any s data f.size (bitmapSaysLayout any s data) x y c ∧ right m x y (some (m.w, m.h, c)) = true := by
  have each (x y : Nat) (hx : x < m.w) (hy : y < m.h) :
      ∃ c, (bitmapSaysAccepts any s data f.size ≠ 0 ∧ (bitmapSaysLayout any s data).w = m.w ∧ (bitmapSaysLayout any s data).h = m.h ∧
        Shows any s data f.size (bitmapSaysLayout any s data) x y c) ∧ right m x y (some (m.w, m.h, c)) = true := by
    have good := statement f m ok limit wide high area x y hx hy
    cases answer : read f x y with
    | none => rw [answer] at good; simp [right] at good
    | some a =>
      obtain ⟨w, h, c⟩ := a
      rw [answer] at good
      have sizes : w = m.w ∧ h = m.h := by
        unfold right at good
        split at good
        · simp_all
        · cases good
      obtain ⟨rfl, rfl⟩ := sizes
      exact ⟨c, shows has limit answer hx hy, good⟩
  have some := positive ok
  obtain ⟨_, ⟨accepted, w, h, _⟩, _⟩ := each 0 0 some.1 some.2
  refine ⟨accepted, w, h, fun x y hx hy => ?_⟩
  obtain ⟨c, ⟨_, _, _, shown⟩, good⟩ := each x y hx hy
  exact ⟨c, shown, good⟩

/-- info: 'Kotsubu.Spec.Bmp.Same.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms complete

end Kotsubu.Spec.Bmp.Same
