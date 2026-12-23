import Geometry

/- Why 64 MiB of memory are enough for every picture that is accepted.

   Three steps lead there. The first part is about malloc: if the requests of a
   conversion follow a plan, and the memory is as large as the plan says, then
   none of them fails, wherever the blocks end up. The second part has the plans.
   They count what the code requests, for a source of any size. The third part
   proves that no plan needs more than the module can have.

   Two things are not proven here, but tested. malloc has to do what the first
   part says. And the code must not request more than the plans tell:
   test/memory.test.mjs runs conversions in a module that can have exactly as
   much memory as the plan says. It takes the plans from memory-plans.mjs, which
   `lean --run Memory.lean` writes. -/
namespace Proxy.Memory
open Proxy.Geometry Number

/- ---- The allocator ---- -/

/-- A block in use, and the free memory in front of it -/
structure Block where
  gap : Nat
  size : Nat
  temporary : Bool

/-- The blocks in the order of their addresses -/
abbrev Memory := List Block

/-- How far they reach, from the start of the first gap -/
def reach : Memory → Nat
  | [] => 0
  | b :: rest => b.gap + b.size + reach rest

def used : Memory → Nat
  | [] => 0
  | b :: rest => b.size + used rest

/-- How many gaps there are between them -/
def gaps : Memory → Nat
  | [] => 0
  | b :: rest => (if b.gap = 0 then 0 else 1) + gaps rest

/-- A new block goes to the start of a gap, or directly behind the last one. -/
inductive Adds (size : Nat) (temporary : Bool) : Memory → Memory → Prop
  | behind : Adds size temporary [] [⟨0, size, temporary⟩]
  | inside {b : Block} {rest : Memory} (room : size ≤ b.gap) :
      Adds size temporary (b :: rest) (⟨0, size, temporary⟩ :: { b with gap := b.gap - size } :: rest)
  | later {b : Block} {rest after : Memory} : Adds size temporary rest after →
      Adds size temporary (b :: rest) (b :: after)

/-- When a block is free again, its memory belongs to the next gap. -/
inductive Frees : Memory → Memory → Prop
  | last {b : Block} : Frees [b] []
  | inner {b next : Block} {rest : Memory} :
      Frees (b :: next :: rest) ({ next with gap := b.gap + b.size + next.gap } :: rest)
  | later {b : Block} {rest after : Memory} : Frees rest after → Frees (b :: rest) (b :: after)

/-- malloc only looks at the size of a small block for the sum of a few of them,
    so a gap of this size may be the smallest that it always finds. -/
def smallest := 2064

/-- malloc fails if no gap has enough room, and the memory cannot grow as far as
    necessary. -/
def fails (limit size : Nat) (m : Memory) : Prop :=
  (∀ b ∈ m, b.gap < max size smallest) ∧ limit < reach m + size

/- ---- Reading ---- -/

/- A conversion has several parts. In each one, some blocks can stay until later
   parts. After those come temporary ones, which are free at the end of the part.
   Both numbers count the bytes of all requests, also of blocks that are free
   before the end. -/
inductive Reading : Nat → Nat → Memory → Prop
  | start : Reading 0 0 []
  | keep {kept size m after} : Reading kept 0 m → Adds size false m after → Reading (kept + size) 0 after
  | borrow {kept borrowed size m after} : Reading kept borrowed m → Adds size true m after →
      Reading kept (borrowed + size) after
  | free {kept borrowed m after} : Reading kept borrowed m → Frees m after → Reading kept borrowed after
  | next {kept borrowed m} : Reading kept borrowed m → (∀ b ∈ m, b.temporary = false) → Reading kept 0 m

/-- How far the blocks reach that can stay -/
def staying : Memory → Nat
  | [] => 0
  | b :: rest => if b.temporary ∧ rest.all (·.temporary) then 0 else b.gap + b.size + staying rest

/-- Adding or freeing a temporary block does not change whether there are others. -/
theorem adds_others (h : Adds size true m after) : after.all (·.temporary) = m.all (·.temporary) := by
  induction h with
  | behind => rfl
  | inside room => simp
  | later _ ih => simp [ih]

theorem frees_others (h : Frees m after) (all : m.all (·.temporary)) : after.all (·.temporary) := by
  induction h with
  | last => rfl
  | inner => simp_all
  | later _ ih => simp_all

theorem adds_reach (h : Adds size t m after) : reach after ≤ reach m + size ∧ reach m ≤ reach after := by
  induction h with
  | behind => simp [reach]
  | inside room => simp only [reach]; omega
  | later _ ih => simp only [reach]; omega

theorem frees_reach (h : Frees m after) : reach after ≤ reach m := by
  induction h with
  | last => simp [reach]
  | inner => simp only [reach]; omega
  | later _ ih => simp only [reach]; omega

theorem staying_reach (m : Memory) : staying m ≤ reach m := by
  induction m with
  | nil => simp [staying, reach]
  | cons b rest ih =>
    simp only [staying, reach]
    split <;> omega

theorem staying_all (m : Memory) (all : ∀ b ∈ m, b.temporary = false) : staying m = reach m := by
  induction m with
  | nil => rfl
  | cons b rest ih =>
    have own := all b (List.mem_cons_self ..)
    simp only [staying, reach, own, ih fun c h => all c (List.mem_cons_of_mem _ h)]
    simp

theorem adds_staying (h : Adds size true m after) : staying after ≤ staying m := by
  induction h with
  | behind => simp [staying]
  | @inside b rest room =>
    by_cases t : b.temporary = true ∧ rest.all (·.temporary) = true
    · simp [staying, t]
    · simp only [staying, List.all_cons, Bool.and_eq_true, true_and, t, ite_false]
      omega
  | later adds ih =>
    simp only [staying, adds_others adds]
    split <;> omega

theorem frees_staying (h : Frees m after) : staying after ≤ staying m := by
  induction h with
  | last => simp [staying]
  | @inner b next rest =>
    by_cases t : next.temporary = true ∧ rest.all (·.temporary) = true
    · simp [staying, t]
    · simp only [staying, List.all_cons, Bool.and_eq_true, and_false, t, ite_false]
      omega
  | later frees ih =>
    have := frees_others frees
    simp only [staying]
    (repeat' split) <;> simp_all <;> omega

/-- Whatever the allocator chooses, the blocks do not reach further than the sum
    of the requests. -/
theorem reading_reach (h : Reading kept borrowed m) : reach m ≤ kept + borrowed ∧ staying m ≤ kept := by
  induction h with
  | start => simp [reach, staying]
  | @keep _ _ _ after _ adds ih =>
    have := adds_reach adds
    have := staying_reach after
    omega
  | borrow _ adds ih =>
    have := adds_reach adds
    have := adds_staying adds
    omega
  | free _ frees ih =>
    have := frees_reach frees
    have := frees_staying frees
    omega
  | next _ all ih =>
    have := staying_all _ all
    omega

/-- A part of a conversion: the bytes of the blocks which can stay until later
    parts, and of all others -/
abbrev Part (α : Type) := α × α

/-- The memory for some parts, if this much is in use before -/
def forParts {α : Type} [Add α] [Sub α] [Mul α] [Div α] [Number α] (before : α) : List (Part α) → α
  | [] => before
  | (kept, borrowed) :: rest => larger (before + kept + borrowed) (forParts (before + kept) rest)

/-- The requests up to now are what the first parts have at most, and a part of
    the next one. -/
def Within (before kept borrowed : Nat) : List (Part Nat) → Prop
  | [] => False
  | (k, b) :: rest => (kept ≤ before + k ∧ borrowed ≤ b) ∨ Within (before + k) kept borrowed rest

theorem within_parts (parts : List (Part Nat)) (h : Within before kept borrowed parts) :
    kept + borrowed ≤ forParts before parts := by
  induction parts generalizing before with
  | nil => exact h.elim
  | cons part rest ih =>
    show _ ≤ max (before + part.1 + part.2) (forParts (before + part.1) rest)
    rcases h with now | later
    · omega
    · have := ih later
      omega

/-- No request fails which follows the plan. `start` is the address where the
    memory for blocks begins, and `size` belongs to one of the two sums. -/
theorem reading_works (parts : List (Part Nat)) (h : Reading kept borrowed m)
    (plan : Within start (start + kept + a) (borrowed + b) parts) (own : size ≤ a + b)
    (room : forParts start parts ≤ limit) : ¬ fails (limit - start) size m := by
  intro ⟨_, full⟩
  have := within_parts parts plan
  have := (reading_reach h).1
  omega

/- ---- Writing ---- -/

/- When a file is written, everything else is free already. Only few blocks
   are left, but the free memory can be in front of them. A larger block than
   such a gap must go behind them. Nothing is freed any more, so there are
   never more gaps. -/
inductive Writing (left : Memory) : Nat → Memory → Prop
  | start : Writing left 0 left
  | add {sum size t m after} : Writing left sum m → Adds size t m after → Writing left (sum + size) after

theorem adds_used (h : Adds size t m after) : used after = used m + size := by
  induction h with
  | behind => simp [used]
  | inside => simp only [used]; omega
  | later _ ih => simp only [used]; omega

theorem adds_gaps (h : Adds size t m after) : gaps after ≤ gaps m := by
  induction h with
  | behind => simp [gaps]
  | @inside b rest room =>
    show 0 + ((if b.gap - size = 0 then 0 else 1) + gaps rest) ≤ (if b.gap = 0 then 0 else 1) + gaps rest
    (repeat' split) <;> omega
  | later _ ih => simp only [gaps]; omega

theorem gaps_length (m : Memory) : gaps m ≤ m.length := by
  induction m with
  | nil => simp [gaps]
  | cons b rest ih =>
    simp only [gaps, List.length_cons]
    split <;> omega

theorem writing_used (h : Writing left sum m) : used m = used left + sum ∧ gaps m ≤ left.length := by
  induction h with
  | start => exact ⟨rfl, gaps_length left⟩
  | add _ adds ih =>
    have := adds_used adds
    have := adds_gaps adds
    omega

/-- The gaps count as if each of them were as large as the largest one. -/
theorem reach_gaps (m : Memory) (small : ∀ b ∈ m, b.gap ≤ most) : reach m ≤ used m + gaps m * most := by
  induction m with
  | nil => simp [reach]
  | cons b rest ih =>
    have own := small b (List.mem_cons_self ..)
    have others := ih fun c h => small c (List.mem_cons_of_mem _ h)
    simp only [reach, used, gaps, Nat.add_mul]
    split <;> omega

/-- The memory for a file, if `kept` bytes in at most `blocks` blocks are left.
    All later requests have `written` bytes, and none more than `largest`. -/
def forFile {α : Type} [Add α] [Sub α] [Mul α] [Div α] [Number α] (blocks kept written largest : α) : α :=
  kept + written + blocks * largest

theorem writing_works (h : Writing left sum m) (blocks : left.length ≤ count) (bytes : used left ≤ kept)
    (all : sum + size ≤ written) (one : size ≤ largest) (some : smallest ≤ largest)
    (room : forFile count (start + kept) written largest ≤ limit) : ¬ fails (limit - start) size m := by
  intro ⟨small, full⟩
  have ⟨sums, few⟩ := writing_used h
  have := reach_gaps m (most := largest) fun b h => by
    have := small b h
    omega
  have := Nat.mul_le_mul_right largest (Nat.le_trans few blocks)
  have : start + kept + written + count * largest ≤ limit := room
  omega

/- ---- What the code requests ---- -/

/- These rules have the sums for a file of n bytes, a picture of w × h pixels,
   and a result of outW × outH pixels, before any rotation. Each block needs at
   most 16 bytes more than its size. All small blocks count as a part of the
   start. -/

/-- The memory of the module, where its data and its stack end, and a JPEG
    result. Random noise needs 20 million bytes. -/
def memory := 64 * 2 ^ 20
def firstAddress := 1052000
def mostJpeg := 25000000

section
variable {α : Type} [Add α] [Sub α] [Mul α] [Div α] [Number α]

/-- Where blocks can begin, and enough for the small ones -/
def start : α := num firstAddress + 150000

def profile : α := num mostProfile + 100

/-- What resize_new() allocates: the weights, and the rows which it needs. There
    are at most 3 * w / outW + 4 pairs of weights for a new pixel. -/
def tables (w h outW outH : α) : α :=
  8 * (outW + 3) * (3 * (w / outW) + 4) + 8 * (outH + 3) * (3 * (h / outH) + 4) +
  40 * (outW + 3) * (3 * (h / outH) + 4) + 8 * (w + 5) + 4 * (outW + 3) + 300

/-- The same for a picture that may be turned -/
def resizer (w h outW outH : α) : α := larger (tables w h outW outH) (tables h w outH outW)

/-- What the resizers for animations allocate: they take the average of areas. -/
def areas (w h outW outH : α) : α :=
  8 * (outW + 3) * (w / outW + 2) + 8 * (outH + 3) * (h / outH + 2) + 16 * (larger w h + 5) +
  4 * (larger outW outH + 3) + 1000

def frame (outW outH : α) : α := 4 * (outW * outH)

/-- Brightness and colors, in complete macroblocks -/
def planes (outW outH : α) : α := 3 * ((outW + 15) * (outH + 15)) / 2

/-- The rows and pictures of libwebp's decoder, whose files can have a code for
    each block of 4 × 4 pixels, but at most 65536 codes -/
def lossless (w h : α) : α :=
  let blocks := (w + 3) / 4 * ((h + 3) / 4)
  4 * pick (w * h) 2101248 (w * h) 2101248 + 68 * larger w h + 12 * blocks +
  pick (20480 * blocks) 4194304 (20480 * blocks) 4194304 + 12 * pick blocks 65536 blocks 65536 + 100000

def lossy (w h : α) : α := 260 * larger w h + 10000

/-- png-reader.c or libpng -/
def readPng (n w h outW outH : α) : List (Part α) :=
  [(n + 100 * larger w h + 3300000 + (resizer w h outW outH + frame outW outH), 44 * larger w h + 1048576)]

/-- jpeg-reader.c, with a part of the coefficients and a copy for each scan. If
    the result is in planes, and the encoder needs too much memory, they become
    pixels. -/
def readJpeg (n w h outW outH : α) : List (Part α) :=
  let s := larger w h
  [(n + 2 * profile + 40 * s + 30000 + (resizer w h outW outH + larger (frame outW outH) (planes outW outH)),
    32 * s + 4194304 + 128 * 30000 + 3 * (96 * (s + 96) + 2 * ((s / 8 + 35) * (s / 8 + 97)))),
   (frame outW outH, 0)]

/-- libjpeg-turbo, with all coefficients if there are several scans. Larger files
    of this kind can fail. It keeps a copy of some segments, and a color profile
    can be there once more. -/
def readRareJpeg (n w h outW outH : α) : List (Part α) :=
  [(3 * n + 2 * profile + pick (w * h) (num mostRarePixels) (8 * ((w + 32) * (h + 32))) 0 +
      400 * larger w h + (resizer w h outW outH + frame outW outH), 12 * larger w h)]

def readWebp (n w h outW outH : α) : List (Part α) :=
  [(n + profile + (resizer w h outW outH + frame outW outH), lossless w h + lossy w h)]

/-- An animated WebP file with a single frame -/
def readWebpFrame (n w h outW outH : α) : List (Part α) :=
  [(n + profile + 4 * (w * h), lossless w h + lossy w h), (resizer w h outW outH + frame outW outH, 0)]

/-- Large ones stay as they are in the file, with one byte for each pixel. -/
def readGif (n w h outW outH : α) : List (Part α) :=
  [(n + 30000 + pick (w * h) 1048576 (8 * (w * h)) (w * h) + (resizer w h outW outH + frame outW outH), 4 * w)]

/-- What libtiff needs to decode a strip or tile of w × h pixels: at most 8 bytes
    for each of them, and in its decoder either all coefficients of a JPEG file
    or the pixels of a WebP file -/
def strip (w h : α) : α :=
  8 * (w * h) + larger (8 * ((w + 32) * (h + 32))) (lossless w h + lossy w h) + 300000

/-- The tags of the file and a copy of a strip are not larger than the file. -/
def readTiff (n w h outW outH stripW stripH : α) : List (Part α) :=
  [(2 * n + 4 * (w * h) + 20 * larger w h, strip stripW stripH), (resizer w h outW outH + frame outW outH, 0)]

/-- From another module -/
def readPixels (w h outW outH : α) : List (Part α) :=
  [(4 * (w * h) + (resizer w h outW outH + frame outW outH), 0)]

/-- output.c adds pieces of this size. -/
def pieces (bytes : α) : α := (bytes / 65536 + 1) * 65572

/-- A WebP file that is written in the simple way is not larger, nor any PNG
    file. -/
def rawFile (outW outH : α) : α := 5 * (outW * outH) + 100000

/-- The simple way needs nothing else, except to add a color profile. -/
def writeWebp (outW outH bytes : α) : α :=
  forFile 4 (start + profile + frame outW outH) (pieces (bytes + profile) + profile + 300) (profile + 300)

/-- The tables of zlib-ng and the buffers of libpng -/
def deflater : α := 350300 + 8 * 12000

def writePng (outW outH bytes : α) : α :=
  forFile 4 (start + profile + frame outW outH) (pieces (bytes + profile) + 2 * profile + deflater) 350300

def writeJpeg (outW outH unit bytes : α) : α :=
  let row := coefficientRow outW unit + 16
  forFile 4 (start + profile + frame outW outH)
    (extraRows outW outH unit * row + 12 * 65572 + pieces (bytes + profile)) (larger row 65572)

/-- The simple way for animations, whose output has a fixed place: two pictures
    and some more bytes -/
def movie (outW outH : α) : α := 2 * frame outW outH + 17332 + 12582932 + 131072 + 2 * 65572

/-- The canvas, the one before, and the pixels of a frame -/
def gifFrames (n w h : α) : α :=
  n + 30000 + 8 * (w * h) + pick (w * h) 1048576 (4 * (w * h)) (pick (w * h) 4194304 4194304 (w * h))

def gifMovie (n w h outW outH : α) : List (Part α) :=
  [(gifFrames n w h + areas w h outW outH + movie outW outH, 0)]

def webpMovie (n w h outW outH : α) : List (Part α) :=
  [(n + 100000 + profile + 4 * (w * h) + areas w h outW outH + movie outW outH, lossless w h + lossy w h)]

/-- With frames from another module -/
def pixelMovie (w h outW outH : α) : List (Part α) :=
  [(4 * (w * h) + areas w h outW outH + movie outW outH, 0)]

/-- For writers in other modules, this one resizes each frame of a GIF file, and
    makes a PNG file of it. -/
def gifPictures (n w h outW outH : α) : List (Part α) :=
  [(gifFrames n w h, 4 * (w * h) + (resizer w h outW outH + frame outW outH)),
   (0, 2 * frame outW outH + deflater + pieces (rawFile outW outH))]

def webpPictures (n w h outW outH : α) : List (Part α) :=
  [(n + 100000 + 4 * (w * h), lossless w h + lossy w h),
   (0, 4 * (w * h) + (resizer w h outW outH + frame outW outH)),
   (0, 2 * frame outW outH + deflater + pieces (rawFile outW outH))]
end

/- ---- 64 MiB are enough ---- -/

/-- A file that the readers accept, for a result that has at most `most` pixels -/
structure Accepted (n w h outW outH pixels most : Nat) : Prop where
  file : n ≤ mostFile
  width : 1 ≤ w ∧ w ≤ 8192
  height : 1 ≤ h ∧ h ≤ 8192
  area : w * h ≤ pixels
  outWidth : 1 ≤ outW ∧ outW ≤ w
  outHeight : 1 ≤ outH ∧ outH ≤ h
  result : outW * outH ≤ most
  /-- The result has the same proportions, up to a pixel. -/
  across : outW * h < outH * w + max w h
  down : outH * w < outW * h + max w h

theorem fit_proportions (w h x y : Nat) (hw : 1 ≤ w) (hh : 1 ≤ h) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    fitWidth w h x y * h < fitHeight w h x y * w + max w h ∧
    fitHeight w h x y * w < fitWidth w h x y * h + max w h := by
  show (if x * h ≤ y * w then x else max 1 (w * y / h)) * h <
      (if x * h ≤ y * w then max 1 (h * x / w) else y) * w + max w h ∧
    (if x * h ≤ y * w then max 1 (h * x / w) else y) * w <
      (if x * h ≤ y * w then x else max 1 (w * y / h)) * h + max w h
  have a := less_than_a_pixel (h * x) w (Nat.mul_pos hh hx) hw
  have b := less_than_a_pixel (w * y) h (Nat.mul_pos hw hy) hh
  rw [Nat.mul_comm h x, Nat.add_mul, Nat.one_mul] at a
  rw [Nat.mul_comm w y, Nat.add_mul, Nat.one_mul] at b
  rw [Nat.mul_comm h x, Nat.mul_comm w y]
  split <;> omega

/-- dimensions_limit() accepts nothing else. -/
theorem accepted (n w h x y pixels : Nat) (file : n ≤ mostFile) (ok : acceptable w h pixels = 1) :
    let outW := fitWidth w h (bounded w x) (bounded h y)
    let outH := fitHeight w h (bounded w x) (bounded h y)
    outW * outH ≤ mostResult → Accepted n w h outW outH pixels mostResult := by
  rw [acceptable_iff] at ok
  have a := bounded_le w x ok.1
  have b := bounded_le h y ok.2.2.1
  have fit := fit_bounded w h x y ok.1 ok.2.2.1
  have same := fit_proportions w h _ _ ok.1 ok.2.2.1 a.1 b.1
  dsimp only at fit ⊢
  intro result
  exact ⟨file, ⟨ok.1, ok.2.1⟩, ⟨ok.2.2.1, ok.2.2.2.1⟩, ok.2.2.2.2, by omega, by omega, result, same.1, same.2⟩

/-- The result has no more pixels than the source. -/
theorem Accepted.smaller (a : Accepted n w h outW outH pixels most) :
    Accepted n w h outW outH pixels (min most pixels) :=
  { a with result := Nat.le_min.mpr ⟨a.result, Nat.le_trans (Nat.mul_le_mul a.outWidth.2 a.outHeight.2) a.area⟩ }

theorem Accepted.turned (a : Accepted n w h outW outH pixels most) : Accepted n h w outH outW pixels most where
  file := a.file
  width := a.height
  height := a.width
  area := Nat.mul_comm w h ▸ a.area
  outWidth := a.outHeight
  outHeight := a.outWidth
  result := Nat.mul_comm outW outH ▸ a.result
  across := Nat.max_comm w h ▸ a.down
  down := Nat.max_comm w h ▸ a.across

/- The numbers in the rules are natural numbers. The parentheses keep simp from
   leaving these steps to the kernel, which would count up to large numbers. -/
theorem literal (n : Nat) : (@OfNat.ofNat Nat n ⟨num n⟩) = @OfNat.ofNat Nat n (instOfNatNat n) := (rfl)
theorem number (n : Nat) : (num n : Nat) = n := (rfl)
theorem maximum (a b : Nat) : larger a b = max a b := (rfl)
theorem choice (a b x y : Nat) : pick a b x y = if a ≤ b then x else y := (rfl)

theorem expand (a b : Nat) (k : Nat) : (a + 3) * (3 * b + k) = 3 * (a * b) + k * a + 9 * b + 3 * k := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm a k]
  omega

/-- New pixels times the source rows below each of them -/
theorem rows_most (a : Accepted n w h outW outH pixels most) : outW * (h / outH) ≤ w + max w h / outH := by
  have pos := a.outHeight.1
  have rest := Nat.lt_mul_div_succ (max w h) pos
  have whole := Nat.mul_le_mul_left outW (Nat.mul_div_le h outH)
  have across := a.across
  have : outH * (outW * (h / outH)) < outH * (w + max w h / outH + 1) := by
    rw [Nat.mul_left_comm] at whole
    rw [Nat.mul_add, Nat.mul_add] at *
    omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)

theorem tables_most (a : Accepted n w h outW outH pixels most) :
    tables w h outW outH ≤ 8450000 ∧ (8 ≤ outW → 8 ≤ outH → tables w h outW outH ≤ 4000000) := by
  have ⟨w1, w2⟩ := a.width
  have ⟨h1, h2⟩ := a.height
  have := a.outWidth
  have := a.outHeight
  have c := Nat.mul_div_le w outW
  have d := Nat.mul_div_le h outH
  have e := rows_most a
  have f := Nat.div_le_self w outW
  have g := Nat.div_le_self h outH
  have i := Nat.div_le_self (max w h) outH
  simp only [tables, literal, Nat.mul_assoc, expand]
  constructor
  · omega
  · intro wide high
    have : w / outW ≤ w / 8 := Nat.div_le_div_left wide (by decide)
    have : h / outH ≤ h / 8 := Nat.div_le_div_left high (by decide)
    have : max w h / outH ≤ max w h / 8 := Nat.div_le_div_left high (by decide)
    omega

/-- A strong reduction needs larger tables, but its result is small. -/
theorem resizer_most (a : Accepted n w h outW outH pixels most) :
    resizer w h outW outH ≤ 8450000 ∧
    resizer w h outW outH + frame outW outH ≤ max (4 * most + 4000000) 8700000 := by
  have x := tables_most a
  have y := tables_most a.turned
  have ⟨w1, w2⟩ := a.width
  have ⟨h1, h2⟩ := a.height
  have := a.outWidth
  have := a.outHeight
  have result := a.result
  simp only [resizer, frame, literal, maximum]
  refine ⟨by omega, ?_⟩
  by_cases wide : 8 ≤ outW
  · by_cases high : 8 ≤ outH
    · have := x.2 wide high
      have := y.2 high wide
      omega
    · have := Nat.mul_le_mul (show outW ≤ 8192 by omega) (show outH ≤ 7 by omega)
      omega
  · have := Nat.mul_le_mul (show outW ≤ 7 by omega) (show outH ≤ 8192 by omega)
    omega

theorem areas_most (a : Accepted n w h outW outH pixels most) : areas w h outW outH ≤ 960000 := by
  have ⟨w1, w2⟩ := a.width
  have ⟨h1, h2⟩ := a.height
  have := a.outWidth
  have := a.outHeight
  have c := Nat.mul_div_le w outW
  have d := Nat.mul_div_le h outH
  have f := Nat.div_le_self w outW
  have g := Nat.div_le_self h outH
  simp only [areas, literal, maximum, Nat.mul_assoc]
  have (a b : Nat) : (a + 3) * (b + 2) = a * b + 2 * a + 3 * b + 6 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm a 2]
    omega
  simp only [this]
  omega

/-- What is known of a picture that is accepted, or of a strip or tile -/
structure Sides (w h pixels : Nat) : Prop where
  width : w ≤ 8192
  height : h ≤ 8192
  area : w * h ≤ pixels

theorem Accepted.sides (a : Accepted n w h outW outH pixels most) : Sides w h pixels :=
  ⟨a.width.2, a.height.2, a.area⟩

theorem sides_most (s : Sides w h pixels) (k : Nat) : (w + k) * (h + k) ≤ pixels + 16384 * k + k * k := by
  have ⟨w2, h2, area⟩ := s
  have := Nat.mul_le_mul_right k (show w + h ≤ 16384 by omega)
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm k h]
  rw [Nat.add_mul] at this
  omega

theorem planes_most (a : Accepted n w h outW outH pixels mostResult) : planes outW outH ≤ 9375000 := by
  have ⟨_, _⟩ := a.width
  have ⟨_, _⟩ := a.height
  have := a.outWidth
  have := a.outHeight
  have := blocks_most outH outW 15 (by omega) (by omega) (Nat.mul_comm outW outH ▸ a.result) (by decide)
  simp only [planes, literal]
  omega

theorem lossless_most (s : Sides w h pixels) :
    lossless w h + lossy w h ≤ 4 * min pixels 2101248 + 3 * (pixels / 4) + 7850000 := by
  have ⟨_, _, area⟩ := s
  have blocks := blocks_area (w + 3) (h + 3) 4
  have := sides_most s 3
  simp only [lossless, lossy, literal, maximum, choice]
  generalize (w + 3) / 4 * ((h + 3) / 4) = b at *
  generalize w * h = p at *
  (repeat' split) <;> omega

theorem strip_most (s : Sides w h 2097152) : strip w h ≤ 38100000 := by
  have sum (all a b : Nat) (area : all ≤ 2097152) (jpeg : a ≤ 2097152 + 16384 * 32 + 32 * 32)
      (webp : b ≤ 4 * min 2097152 2101248 + 3 * (2097152 / 4) + 7850000) :
      8 * all + max (8 * a) b + 300000 ≤ 38100000 := by omega
  simp only [strip, literal, maximum]
  exact sum _ _ _ s.area (sides_most s 32) (lossless_most s)

/-- The numbers behind the names -/
theorem limits : mostFile = 8388608 ∧ mostProfile = 262144 ∧ mostPixels = 12000000 ∧ mostRarePixels = 2097152 ∧
    mostCanvas = 6000000 ∧ mostResult = 6000000 ∧ mostJpeg = 25000000 ∧ firstAddress = 1052000 := by decide

/-- The parts can be proven one after the other. -/
theorem no_parts (before most : Nat) : forParts before [] ≤ most ↔ before ≤ most := Iff.rfl
theorem next_part (before kept borrowed most : Nat) (rest : List (Part Nat)) :
    forParts before ((kept, borrowed) :: rest) ≤ most ↔
    before + kept + borrowed ≤ most ∧ forParts (before + kept) rest ≤ most := Nat.max_le

/- The theorems for each kind of conversion. All sizes that are accepted are
   allowed, unless another limit is written here. -/

section
variable {n w h outW outH pixels : Nat}

theorem png_fits (a : Accepted n w h outW outH pixels mostResult) :
    forParts start (readPng n w h outW outH) ≤ memory := by
  have ⟨_, _⟩ := a.width
  have ⟨_, _⟩ := a.height
  have file := a.file
  have := resizer_most a
  simp only [no_parts, next_part, readPng, start, memory, limits, literal, number, maximum] at *
  refine ⟨?_, ?_⟩ <;> omega

theorem jpeg_fits (a : Accepted n w h outW outH pixels mostResult) :
    forParts start (readJpeg n w h outW outH) ≤ memory := by
  have ⟨_, _⟩ := a.width
  have ⟨_, _⟩ := a.height
  have file := a.file
  have := resizer_most a
  have := planes_most a
  have frame : frame outW outH ≤ 4 * mostResult := Nat.mul_le_mul_left 4 a.result
  have rows := Nat.mul_le_mul (show max w h / 8 + 35 ≤ 1059 by omega) (show max w h / 8 + 97 ≤ 1121 by omega)
  simp only [no_parts, next_part, readJpeg, start, memory, profile, limits, literal, maximum, number] at *
  refine ⟨?_, ?_⟩ <;> omega

theorem rare_jpeg_fits (a : Accepted n w h outW outH pixels mostResult) :
    forParts start (readRareJpeg n w h outW outH) ≤ memory := by
  have ⟨_, _⟩ := a.width
  have ⟨_, _⟩ := a.height
  have file := a.file
  have := resizer_most a
  have few : w * h ≤ mostRarePixels → _ := fun area => resizer_most (Accepted.smaller { a with area := area })
  have sides : w * h ≤ mostRarePixels → _ := fun area => sides_most { a.sides with area } 32
  simp only [no_parts, next_part, readRareJpeg, start, memory, profile, limits, literal, maximum, choice, number] at *
  split
  · rename_i area
    have := few area
    have := sides area
    omega
  · omega

theorem webp_fits (a : Accepted n w h outW outH mostPixels mostResult) :
    forParts start (readWebp n w h outW outH) ≤ memory := by
  have file := a.file
  have := resizer_most a
  have := lossless_most a.sides
  simp only [no_parts, next_part, readWebp, start, memory, profile, limits, literal, number] at *
  refine ⟨?_, ?_⟩ <;> omega

theorem webp_frame_fits (a : Accepted n w h outW outH mostCanvas mostResult) :
    forParts start (readWebpFrame n w h outW outH) ≤ memory := by
  have file := a.file
  have area := a.area
  have := resizer_most a
  have := lossless_most a.sides
  simp only [no_parts, next_part, readWebpFrame, start, memory, profile, limits, literal, number] at *
  refine ⟨?_, ?_⟩ <;> omega

theorem gif_fits (a : Accepted n w h outW outH mostPixels mostResult) :
    forParts start (readGif n w h outW outH) ≤ memory := by
  have ⟨_, _⟩ := a.width
  have file := a.file
  have area := a.area
  have := resizer_most a
  simp only [no_parts, next_part, readGif, start, memory, limits, literal, number, choice] at *
  split <;> omega

/-- Larger ones can fail, up to mostTiffPixels. -/
theorem tiff_fits (a : Accepted n w h outW outH mostRarePixels mostResult) (s : Sides stripW stripH mostRarePixels) :
    forParts start (readTiff n w h outW outH stripW stripH) ≤ memory := by
  have := strip_most s
  have ⟨_, _⟩ := a.width
  have ⟨_, _⟩ := a.height
  have file := a.file
  have area := a.area
  have := resizer_most a
  simp only [no_parts, next_part, readTiff, start, memory, limits, literal, number, maximum] at *
  refine ⟨?_, ?_⟩ <;> omega

theorem pixels_fit (a : Accepted n w h outW outH (4 * 2 ^ 20) mostResult) :
    forParts start (readPixels w h outW outH) ≤ memory := by
  have area := a.area
  have := resizer_most a
  simp only [no_parts, next_part, readPixels, start, memory, limits, literal, number] at *
  refine ⟨?_, ?_⟩ <;> omega

theorem gif_movie_fits (a : Accepted n w h outW outH mostRarePixels mostResult) :
    forParts start (gifMovie n w h outW outH) ≤ memory := by
  have file := a.file
  have area := a.area
  have := areas_most a
  have result := a.smaller.result
  simp only [no_parts, next_part, gifMovie, gifFrames, movie, frame, start, memory, limits, literal, number,
    choice] at *
  (repeat' split) <;> omega

theorem webp_movie_fits (a : Accepted n w h outW outH mostRarePixels mostResult) :
    forParts start (webpMovie n w h outW outH) ≤ memory := by
  have file := a.file
  have area := a.area
  have := areas_most a
  have := lossless_most a.sides
  have result := a.smaller.result
  simp only [no_parts, next_part, webpMovie, movie, frame, start, memory, profile, limits, literal, number] at *
  refine ⟨?_, ?_⟩ <;> omega

theorem pixel_movie_fits (a : Accepted n w h outW outH mostRarePixels mostResult) :
    forParts start (pixelMovie w h outW outH) ≤ memory := by
  have area := a.area
  have := areas_most a
  have result := a.smaller.result
  simp only [no_parts, next_part, pixelMovie, movie, frame, start, memory, limits, literal, number] at *
  refine ⟨?_, ?_⟩ <;> omega

theorem gif_pictures_fit (a : Accepted n w h outW outH mostRarePixels mostResult) :
    forParts start (gifPictures n w h outW outH) ≤ memory := by
  have file := a.file
  have area := a.area
  have := resizer_most a.smaller
  have result := a.smaller.result
  simp only [no_parts, next_part, gifPictures, gifFrames, rawFile, pieces, deflater, frame, start, memory, limits,
    literal, choice, number] at *
  (repeat' split) <;> omega

theorem webp_pictures_fit (a : Accepted n w h outW outH mostRarePixels mostResult) :
    forParts start (webpPictures n w h outW outH) ≤ memory := by
  have file := a.file
  have area := a.area
  have := resizer_most a.smaller
  have := lossless_most a.sides
  have result := a.smaller.result
  simp only [no_parts, next_part, webpPictures, rawFile, pieces, deflater, frame, start, memory, limits, literal,
    number] at *
  refine ⟨?_, ?_⟩ <;> omega

theorem write_webp_fits (result : outW * outH ≤ mostResult) (small : bytes ≤ rawFile outW outH) :
    writeWebp outW outH bytes ≤ memory := by
  simp only [writeWebp, forFile, rawFile, pieces, frame, start, memory, profile, limits, literal, number] at *
  omega

theorem write_png_fits (result : outW * outH ≤ mostResult) (small : bytes ≤ rawFile outW outH) :
    writePng outW outH bytes ≤ memory := by
  simp only [writePng, forFile, rawFile, pieces, deflater, frame, start, memory, profile, limits, literal,
    number] at *
  omega

theorem write_jpeg_fits (width : 1 ≤ outW ∧ outW ≤ 8192) (height : 1 ≤ outH ∧ outH ≤ 8192)
    (result : outW * outH ≤ mostResult) (ok : unit = 8 ∨ unit = 16) (small : bytes ≤ mostJpeg) :
    writeJpeg outW outH unit bytes ≤ memory := by
  have ⟨_, pos, most⟩ := row_ok outW unit width ok
  have extra := extra_most outW outH unit pos
  have all := coefficients_most outW outH unit width.2 height.2 result ok
  have rows : mcuRows outH unit ≤ 1024 := (rows_ok outH unit height.2 ok).2
  have few : extraRows outW outH unit ≤ mcuRows outH unit := by
    show max (mcuRows outH unit) (4 * outW * outH / coefficientRow outW unit) -
      4 * outW * outH / coefficientRow outW unit ≤ mcuRows outH unit
    generalize 4 * outW * outH / coefficientRow outW unit = fits
    omega
  have row : coefficientRow outW unit ≤ 393216 := most
  have largest : max (coefficientRow outW unit + 16) 65572 ≤ 393232 := Nat.max_le.mpr ⟨by omega, by decide⟩
  simp only [writeJpeg, forFile, pieces, frame, start, memory, profile, limits, literal, maximum, number,
    Nat.mul_assoc] at *
  rw [Nat.mul_add]
  generalize max (coefficientRow outW unit + 16) 65572 = most at *
  omega
end

/- ---- The text in JavaScript ---- -/

def script : String :=
  let name (s : String) : Script := ⟨name s⟩
  let n := name "n"; let w := name "w"; let h := name "h"; let x := name "outW"; let y := name "outH"
  let sides := ["w", "h", "outW", "outH"]
  let file (f : String) (parts : List (Part Script)) := exported f ("n" :: sides) (forParts start parts)
  let pixels (f : String) (parts : List (Part Script)) := exported f sides (forParts start parts)
  "// Generated by lean --run Write.lean memory-plans.mjs. Memory.lean explains these rules.\n" ++
  s!"\nexport const firstAddress = {firstAddress};\n" ++
  file "readPng" (readPng n w h x y) ++
  file "readJpeg" (readJpeg n w h x y) ++
  file "readRareJpeg" (readRareJpeg n w h x y) ++
  file "readWebp" (readWebp n w h x y) ++
  file "readWebpFrame" (readWebpFrame n w h x y) ++
  file "readGif" (readGif n w h x y) ++
  exported "readTiff" ("n" :: sides ++ ["stripW", "stripH"])
    (forParts start (readTiff n w h x y (name "stripW") (name "stripH"))) ++
  pixels "readPixels" (readPixels w h x y) ++
  exported "rawFile" ["outW", "outH"] (rawFile x y) ++
  exported "writeWebp" ["outW", "outH", "bytes"] (writeWebp x y (name "bytes")) ++
  exported "writePng" ["outW", "outH", "bytes"] (writePng x y (name "bytes")) ++
  exported "writeJpeg" ["outW", "outH", "unit", "bytes"] (writeJpeg x y (name "unit") (name "bytes")) ++
  file "gifMovie" (gifMovie n w h x y) ++
  file "webpMovie" (webpMovie n w h x y) ++
  pixels "pixelMovie" (pixelMovie w h x y) ++
  file "gifPictures" (gifPictures n w h x y) ++
  file "webpPictures" (webpPictures n w h x y)

end Proxy.Memory
