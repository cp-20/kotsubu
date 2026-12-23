import Std

/- Which sources the readers accept, how large the result is, how far a JPEG
   file is reduced while decoding it, what the resizer accepts, and where the
   JPEG writer puts its coefficients.

   Each rule has a single definition here. The theorems hold for all sizes:
   the resizer accepts whatever a reader passes on, and no step overflows.
   Write.lean writes the same definitions as geometry.h, and some of them as
   src/engine/geometry.mjs. -/
namespace Proxy.Geometry

/- The rules work with any kind of number. There are three: natural numbers
   for the theorems, numbers that know whether C could compute them, and
   the text of an expression in C. -/
class Number (α : Type) [Add α] [Sub α] [Mul α] [Div α] where
  num : Nat → α
  larger : α → α → α
  /-- x if a ≤ b, else y -/
  pick (a b x y : α) : α
  /-- 1 if a ≤ b holds for each of these pairs, else 0 -/
  all : List (α × α) → α

open Number

section
variable {α : Type} [Add α] [Sub α] [Mul α] [Div α] [Number α]

instance (priority := low) (n : Nat) : OfNat α n := ⟨num n⟩

/- ---- The rules ---- -/

/-- The most bytes of a file, and of a color profile, which is ignored if it is
    larger -/
def mostFile := 8 * 2 ^ 20
def mostProfile := 256 * 2 ^ 10

/-- The most pixels of a source, of a JPEG source, of a result, and of a lossless
    one. Cameras of phones have up to 50 million pixels. A JPEG reader can leave
    out most of them before they need any memory. -/
def mostPixels := 12000000
def mostJpegPixels := 50 * 2 ^ 20
def mostResult := 6000000
def mostLossless := 2400000
/-- Up to here, there is always enough memory for sources that must be there as a
    whole, like the canvas of an animation. Memory.lean proves it. Larger ones
    are accepted, but can fail. -/
def mostRarePixels := 2 * 2 ^ 20

/-- PNG files may have more pixels if both sides and the result are small. -/
def mostPngPixels := 16 * 2 ^ 20
/-- TIFF files, and the canvas of a WebP animation, are in memory as a whole. -/
def mostTiffPixels := 4 * 2 ^ 20
def mostCanvas := 6000000

/-- The most frames of an animation, and pixels in all of its canvases, before
    and after they are reduced -/
def mostFrames := 1000
def mostFramePixels := 64 * 2 ^ 20
def mostFrameResults := 16 * 2 ^ 20

def acceptable (w h pixels : α) : α :=
  all [(1, w), (w, 8192), (1, h), (h, 8192), (w * h, pixels)]

/-- The products could be too large for C. -/
def acceptableFrames (frames w h outW outH : α) : α :=
  all [(1, frames), (frames, num mostFrames), (frames, num mostFramePixels / (w * h)),
    (frames, num mostFrameResults / (outW * outH))]

/-- A side of the picture, or the bound for it if that is smaller. 0 is none. -/
def bounded (side bound : α) : α := pick bound 0 side (pick side bound side bound)

/- The largest result inside of x × y with the proportions of w × h -/
def fitWidth (w h x y : α) : α := pick (x * h) (y * w) x (larger 1 (w * y / h))
def fitHeight (w h x y : α) : α := pick (x * h) (y * w) (larger 1 (h * x / w)) y

/- The blocks of a JPEG file have eight samples in each direction, of which
   the decoder can compute fewer. This many are enough for the result. -/
def leastSamples (w h outW outH : α) : α :=
  larger (8 * (outW - 1) / w + 1) (8 * (outH - 1) / h + 1)

/-- The next number of samples that the JPEG reader has a transform for -/
def nextSamples (least : α) : α := pick least 1 1 (pick least 2 2 (pick least 4 4 8))

/-- A side of the picture if blocks have only this many samples -/
def reduced (side samples : α) : α := (side * samples + 7) / 8

/-- What the last sample covers behind the picture, in eighths of a sample -/
def padding (side samples : α) : α := 8 * reduced side samples - side * samples

def resizable (w h outW outH orientation padX padY : α) : α :=
  all [(1, outW), (outW, w), (w, 8192), (1, outH), (outH, h), (h, 8192),
    (1, orientation), (orientation, 8), (0, padX), (padX, 7), (0, padY), (padY, 7)]

/- The JPEG writer keeps the coefficients of the whole picture. Most rows of
   MCUs replace pixels which it has read, instead of using more memory. An MCU
   has unit × unit pixels: 8 with all colors, and 16 with colors at half the
   size. -/

def mcuRows (h unit : α) : α := (h + unit - 1) / unit

/-- The bytes of the coefficients in a row of MCUs: 128 for each block -/
def coefficientRow (w unit : α) : α := pick unit 8 (384 * ((w + 7) / 8)) (768 * ((w + 15) / 16))

/-- The first rows need their own memory if there is less for the pixels than
    for the coefficients. -/
def extraRows (w h unit : α) : α :=
  larger (mcuRows h unit) (4 * w * h / coefficientRow w unit) - 4 * w * h / coefficientRow w unit

end

/- ---- Natural numbers ---- -/

def ordered : List (Nat × Nat) → Nat
  | [] => 1
  | (a, b) :: rest => if a ≤ b then ordered rest else 0

instance : Number Nat where
  num n := n
  larger := max
  pick a b x y := if a ≤ b then x else y
  all := ordered

theorem ordered_iff (l : List (Nat × Nat)) : ordered l = 1 ↔ ∀ p ∈ l, p.1 ≤ p.2 := by
  induction l with
  | nil => simp [ordered]
  | cons p rest ih =>
    simp only [ordered, List.forall_mem_cons]
    split <;> rename_i first
    · exact ih.trans ⟨fun others => ⟨first, others⟩, And.right⟩
    · exact ⟨fun wrong => by simp at wrong, fun wrong => absurd wrong.1 first⟩

theorem acceptable_iff (w h pixels : Nat) : acceptable w h pixels = 1 ↔
    1 ≤ w ∧ w ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192 ∧ w * h ≤ pixels := by
  show ordered [(1, w), (w, 8192), (1, h), (h, 8192), (w * h, pixels)] = 1 ↔ _
  simp [ordered_iff]

theorem resizable_iff (w h outW outH orientation padX padY : Nat) :
    resizable w h outW outH orientation padX padY = 1 ↔
    1 ≤ outW ∧ outW ≤ w ∧ w ≤ 8192 ∧ 1 ≤ outH ∧ outH ≤ h ∧ h ≤ 8192 ∧
    1 ≤ orientation ∧ orientation ≤ 8 ∧ padX ≤ 7 ∧ padY ≤ 7 := by
  show ordered [(1, outW), (outW, w), (w, 8192), (1, outH), (outH, h), (h, 8192),
    (1, orientation), (orientation, 8), (0, padX), (padX, 7), (0, padY), (padY, 7)] = 1 ↔ _
  simp [ordered_iff]

theorem acceptable_frames_iff (frames w h outW outH : Nat) (hw : 1 ≤ w) (hh : 1 ≤ h) (hx : 1 ≤ outW) (hy : 1 ≤ outH) :
    acceptableFrames frames w h outW outH = 1 ↔
    1 ≤ frames ∧ frames ≤ mostFrames ∧ frames * (w * h) ≤ mostFramePixels ∧
    frames * (outW * outH) ≤ mostFrameResults := by
  show ordered [(1, frames), (frames, mostFrames), (frames, mostFramePixels / (w * h)),
    (frames, mostFrameResults / (outW * outH))] = 1 ↔ _
  simp [ordered_iff, Nat.le_div_iff_mul_le (Nat.mul_pos hw hh), Nat.le_div_iff_mul_le (Nat.mul_pos hx hy)]

theorem bounded_le (side bound : Nat) (pos : 1 ≤ side) :
    1 ≤ bounded side bound ∧ bounded side bound ≤ side ∧
    (1 ≤ bound → bounded side bound ≤ bound) := by
  show 1 ≤ (if bound ≤ 0 then side else if side ≤ bound then side else bound) ∧
    (if bound ≤ 0 then side else if side ≤ bound then side else bound) ≤ side ∧
    (1 ≤ bound → (if bound ≤ 0 then side else if side ≤ bound then side else bound) ≤ bound)
  split <;> (try split) <;> omega

theorem fit_le (w h x y : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    1 ≤ fitWidth w h x y ∧ fitWidth w h x y ≤ x ∧
    1 ≤ fitHeight w h x y ∧ fitHeight w h x y ≤ y := by
  show 1 ≤ (if x * h ≤ y * w then x else max 1 (w * y / h)) ∧
    (if x * h ≤ y * w then x else max 1 (w * y / h)) ≤ x ∧
    1 ≤ (if x * h ≤ y * w then max 1 (h * x / w) else y) ∧
    (if x * h ≤ y * w then max 1 (h * x / w) else y) ≤ y
  split
  · rename_i wide
    have : h * x / w ≤ y := Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm h, Nat.mul_comm w]; exact wide)
    omega
  · rename_i high
    have : w * y / h ≤ x := Nat.div_le_of_le_mul (by
      rw [Nat.mul_comm w, Nat.mul_comm h]; omega)
    omega

/- Results stay inside of the bounds and never become larger than the source. -/
theorem fit_bounded (w h x y : Nat) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    let outW := fitWidth w h (bounded w x) (bounded h y)
    let outH := fitHeight w h (bounded w x) (bounded h y)
    1 ≤ outW ∧ outW ≤ w ∧ (1 ≤ x → outW ≤ x) ∧
    1 ≤ outH ∧ outH ≤ h ∧ (1 ≤ y → outH ≤ y) := by
  have a := bounded_le w x hw
  have b := bounded_le h y hh
  have := fit_le w h _ _ a.1 b.1
  dsimp only
  omega

/- The same picture lying on its side has the same result. So it makes no
   difference whether the orientation of a photo is applied before or after. -/
theorem fit_exchange (w h x y : Nat) (hw : 1 ≤ w) (hh : 1 ≤ h) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    fitWidth h w y x = fitHeight w h x y ∧ fitHeight h w y x = fitWidth w h x y := by
  show (if y * w ≤ x * h then y else max 1 (h * x / w)) = (if x * h ≤ y * w then max 1 (h * x / w) else y) ∧
    (if y * w ≤ x * h then max 1 (w * y / h) else x) = (if x * h ≤ y * w then x else max 1 (w * y / h))
  rcases Nat.lt_trichotomy (x * h) (y * w) with less | same | more
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    exact ⟨rfl, rfl⟩
  · have a : h * x / w = y := by
      rw [Nat.mul_comm h, same]
      exact Nat.mul_div_cancel y hw
    have b : w * y / h = x := by
      rw [Nat.mul_comm w, ← same]
      exact Nat.mul_div_cancel x hh
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), a, b]
    omega
  · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]
    exact ⟨rfl, rfl⟩

/- The shorter side differs from the exact one by less than a pixel, even if
   that is less than one pixel. -/
theorem less_than_a_pixel (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    max 1 (a / b) * b < a + b ∧ a < (max 1 (a / b) + 1) * b := by
  have low := Nat.div_mul_le_self a b
  have high := Nat.lt_mul_div_succ a hb
  rw [Nat.mul_comm b] at high
  rcases Nat.le_total 1 (a / b) with h | h
  · rw [Nat.max_eq_right h]
    omega
  · have := Nat.mul_le_mul_right b (Nat.add_le_add_right h 1)
    rw [Nat.max_eq_left h, Nat.one_mul]
    omega

/- Any number of samples from the least one on is enough. -/
theorem enough (side out samples : Nat) (pos : 1 ≤ side) (some : 1 ≤ out)
    (least : 8 * (out - 1) / side + 1 ≤ samples) (most : samples ≤ 8) :
    out ≤ reduced side samples ∧ reduced side samples ≤ side ∧ padding side samples ≤ 7 := by
  show out ≤ (side * samples + 7) / 8 ∧ (side * samples + 7) / 8 ≤ side ∧
    8 * ((side * samples + 7) / 8) - side * samples ≤ 7
  have : side * samples ≤ side * 8 := Nat.mul_le_mul_left side most
  have : 8 * (out - 1) < side * samples :=
    Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ _ pos) (Nat.mul_le_mul_left side least)
  omega

theorem least_most (side out : Nat) (some : 1 ≤ out) (smaller : out ≤ side) :
    8 * (out - 1) / side + 1 ≤ 8 := by
  have : 8 * (out - 1) / side < 8 := Nat.div_lt_of_lt_mul (by omega)
  omega

theorem next_enough (least : Nat) (most : least ≤ 8) :
    least ≤ nextSamples least ∧ nextSamples least ≤ 8 := by
  show least ≤ (if least ≤ 1 then 1 else if least ≤ 2 then 2 else if least ≤ 4 then 4 else 8) ∧
    (if least ≤ 1 then 1 else if least ≤ 2 then 2 else if least ≤ 4 then 4 else 8) ≤ 8
  split <;> (try split) <;> (try split) <;> omega

/- The resizer accepts every picture that the readers accept, for any bounds
   and any limit of pixels. -/
theorem resizes (w h pixels x y orientation : Nat) (ok : acceptable w h pixels = 1)
    (turn : 1 ≤ orientation ∧ orientation ≤ 8) :
    let outW := fitWidth w h (bounded w x) (bounded h y)
    let outH := fitHeight w h (bounded w x) (bounded h y)
    resizable w h outW outH orientation 0 0 = 1 := by
  rw [acceptable_iff] at ok
  have := fit_bounded w h x y ok.1 ok.2.2.1
  dsimp only at this ⊢
  rw [resizable_iff]
  omega

/- The same is true for what the decoders of JPEG make of it: nextSamples()
   or any other number from the least one to 8. -/
theorem resizes_jpeg (w h pixels x y orientation : Nat) (ok : acceptable w h pixels = 1)
    (turn : 1 ≤ orientation ∧ orientation ≤ 8) :
    let outW := fitWidth w h (bounded w x) (bounded h y)
    let outH := fitHeight w h (bounded w x) (bounded h y)
    let least := leastSamples w h outW outH
    least ≤ nextSamples least ∧ nextSamples least ≤ 8 ∧
    ∀ samples, least ≤ samples → samples ≤ 8 →
      resizable (reduced w samples) (reduced h samples) outW outH orientation
        (padding w samples) (padding h samples) = 1 := by
  rw [acceptable_iff] at ok
  have fit := fit_bounded w h x y ok.1 ok.2.2.1
  dsimp only at fit ⊢
  generalize fitWidth w h (bounded w x) (bounded h y) = outW at fit ⊢
  generalize fitHeight w h (bounded w x) (bounded h y) = outH at fit ⊢
  have most : leastSamples w h outW outH ≤ 8 :=
    Nat.max_le.mpr ⟨least_most w outW (by omega) (by omega), least_most h outH (by omega) (by omega)⟩
  refine ⟨(next_enough _ most).1, (next_enough _ most).2, fun samples least below => ?_⟩
  have both := Nat.max_le.mp least
  have across := enough w outW samples (by omega) (by omega) both.1 below
  have down := enough h outH samples (by omega) (by omega) both.2 below
  rw [resizable_iff]
  omega

theorem rows_cover (h unit : Nat) (pos : 1 ≤ unit) : h ≤ mcuRows h unit * unit := by
  have := Nat.lt_div_mul_add (a := h + unit - 1) pos
  show h ≤ (h + unit - 1) / unit * unit
  omega

/- When the coefficients of a row of MCUs replace pixels, they end before the
   first one which is still needed: the writer has read all rows of pixels up to
   the next row of MCUs, or up to the end. -/
theorem pixels_remain (w h unit row : Nat) (pos : 1 ≤ unit) (some : row < mcuRows h unit)
    (own : extraRows w h unit ≤ row) :
    (row - extraRows w h unit + 1) * coefficientRow w unit ≤ 4 * w * min h ((row + 1) * unit) := by
  have cover := Nat.mul_le_mul_left (4 * w) (rows_cover h unit pos)
  revert own
  show max (mcuRows h unit) (4 * w * h / coefficientRow w unit) - 4 * w * h / coefficientRow w unit ≤ row → _
  have : extraRows w h unit = max (mcuRows h unit) (4 * w * h / coefficientRow w unit) - 4 * w * h / coefficientRow w unit := rfl
  rw [this]
  clear this
  have fit := Nat.div_mul_le_self (4 * w * h) (coefficientRow w unit)
  generalize mcuRows h unit = rows at *
  generalize coefficientRow w unit = c at *
  generalize 4 * w * h / c = fits at *
  intro own
  -- At most this many rows are there in place of the pixels.
  have inside : (row - (max rows fits - fits) + 1) * c ≤ fits * c := Nat.mul_le_mul_right c (by omega)
  rw [Nat.min_def]
  split
  · omega
  · rw [Nat.mul_left_comm (4 * w)] at cover ⊢
    rcases Nat.le_total c (4 * w * unit) with less | more
    · exact Nat.mul_le_mul (by omega) less
    · -- The rows behind this one would need more memory than their pixels.
      have rest := Nat.mul_le_mul_left (rows - (row + 1)) more
      have all : rows * (4 * w * unit) = (rows - (row + 1)) * (4 * w * unit) + (row + 1) * (4 * w * unit) := by
        rw [← Nat.add_mul]
        congr 1
        omega
      have := Nat.mul_le_mul_right c (show row - (max rows fits - fits) + 1 + (rows - (row + 1)) ≤ fits by omega)
      rw [Nat.add_mul] at this
      omega

theorem blocks_most (w h side : Nat) (hw : w ≤ 8192) (hh : h ≤ 8192) (area : w * h ≤ mostResult)
    (small : side ≤ 15) : (h + side) * (w + side) ≤ 6250000 := by
  have a := Nat.mul_le_mul hw small
  have b := Nat.mul_le_mul small hh
  have c := Nat.mul_le_mul small small
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm h w, Nat.mul_comm h side, Nat.mul_comm side w]
  simp only [mostResult] at area
  omega

theorem blocks_area (a b n : Nat) : (a / n * (b / n)) * (n * n) ≤ a * b := by
  have := Nat.mul_le_mul (Nat.div_mul_le_self a n) (Nat.div_mul_le_self b n)
  rwa [Nat.mul_mul_mul_comm] at this

/- All coefficients of a result, wherever they are -/
theorem coefficients_most (w h unit : Nat) (hw : w ≤ 8192) (hh : h ≤ 8192) (area : w * h ≤ mostResult)
    (ok : unit = 8 ∨ unit = 16) : mcuRows h unit * coefficientRow w unit ≤ 37500000 := by
  rcases ok with rfl | rfl
  · have size := blocks_most w h 7 hw hh area (by decide)
    have blocks := blocks_area (h + 7) (w + 7) 8
    show (h + 7) / 8 * (384 * ((w + 7) / 8)) ≤ 37500000
    rw [Nat.mul_left_comm _ 384]
    omega
  · have size := blocks_most w h 15 hw hh area (by decide)
    have blocks := blocks_area (h + 15) (w + 15) 16
    show (h + 15) / 16 * (768 * ((w + 15) / 16)) ≤ 37500000
    rw [Nat.mul_left_comm _ 768]
    omega

/- Together with the pixels, the extra rows need at most one row more than all
   coefficients. -/
theorem extra_most (w h unit : Nat) (pos : 1 ≤ coefficientRow w unit) :
    4 * w * h + extraRows w h unit * coefficientRow w unit ≤
      max (4 * w * h) (mcuRows h unit * coefficientRow w unit + coefficientRow w unit) := by
  show 4 * w * h + (max (mcuRows h unit) (4 * w * h / coefficientRow w unit) - 4 * w * h / coefficientRow w unit) * _ ≤ _
  have fit := Nat.lt_div_mul_add (a := 4 * w * h) pos
  generalize mcuRows h unit = rows
  generalize coefficientRow w unit = c at *
  generalize 4 * w * h / c = fits at *
  rcases Nat.le_total rows fits with enough | few
  · rw [Nat.max_eq_right enough, Nat.sub_self]
    omega
  · rw [Nat.max_eq_left few, Nat.sub_mul]
    omega

/- ---- Numbers in C ---- -/

/-- A number, and whether an int can hold it and each step on the way to it -/
structure Checked where
  value : Nat
  ok : Prop

/- Like && in C, this does not look at the pairs behind one that fails. -/
def Checked.ordered : List (Checked × Checked) → Checked
  | [] => ⟨1, True⟩
  | (a, b) :: rest => ⟨if a.value ≤ b.value then (ordered rest).value else 0,
      a.ok ∧ b.ok ∧ (a.value ≤ b.value → (ordered rest).ok)⟩

instance : Add Checked := ⟨fun a b => ⟨a.value + b.value, a.ok ∧ b.ok ∧ a.value + b.value < 2 ^ 31⟩⟩
instance : Sub Checked := ⟨fun a b => ⟨a.value - b.value, a.ok ∧ b.ok ∧ b.value ≤ a.value⟩⟩
instance : Mul Checked := ⟨fun a b => ⟨a.value * b.value, a.ok ∧ b.ok ∧ a.value * b.value < 2 ^ 31⟩⟩
instance : Div Checked := ⟨fun a b => ⟨a.value / b.value, a.ok ∧ b.ok ∧ 1 ≤ b.value⟩⟩
instance : Number Checked where
  num n := ⟨n, n < 2 ^ 31⟩
  larger a b := ⟨max a.value b.value, a.ok ∧ b.ok⟩
  pick a b x y := ⟨if a.value ≤ b.value then x.value else y.value,
    a.ok ∧ b.ok ∧ (a.value ≤ b.value → x.ok) ∧ (b.value < a.value → y.ok)⟩
  all := Checked.ordered

def int (n : Nat) : Checked := ⟨n, n < 2 ^ 31⟩

/- These are the values that the theorems above are about. -/
example (w h p : Nat) : (acceptable (int w) (int h) (int p)).value = acceptable w h p := rfl
example (f w h x y : Nat) : (acceptableFrames (int f) (int w) (int h) (int x) (int y)).value =
    acceptableFrames f w h x y := rfl
example (n b : Nat) : (bounded (int n) (int b)).value = bounded n b := rfl
example (w h x y : Nat) : (fitWidth (int w) (int h) (int x) (int y)).value = fitWidth w h x y := rfl
example (w h x y : Nat) : (fitHeight (int w) (int h) (int x) (int y)).value = fitHeight w h x y := rfl
example (w h x y : Nat) :
    (leastSamples (int w) (int h) (int x) (int y)).value = leastSamples w h x y := rfl
example (n : Nat) : (nextSamples (int n)).value = nextSamples n := rfl
example (n s : Nat) : (reduced (int n) (int s)).value = reduced n s := rfl
example (n s : Nat) : (padding (int n) (int s)).value = padding n s := rfl
example (h u : Nat) : (mcuRows (int h) (int u)).value = mcuRows h u := rfl
example (w u : Nat) : (coefficientRow (int w) (int u)).value = coefficientRow w u := rfl
example (w h u : Nat) : (extraRows (int w) (int h) (int u)).value = extraRows w h u := rfl

namespace Checked
variable (a b x y : Checked) (l : List (Checked × Checked)) (n : Nat)
theorem value_num : (no_index (OfNat.ofNat n) : Checked).value = (OfNat.ofNat n : Nat) := rfl
theorem ok_num : (no_index (OfNat.ofNat n) : Checked).ok = ((OfNat.ofNat n : Nat) < 2 ^ 31) := rfl
theorem value_int : (int n).value = n := rfl
theorem ok_int : (int n).ok = (n < 2 ^ 31) := rfl
theorem value_add : (a + b).value = a.value + b.value := rfl
theorem ok_add : (a + b).ok = (a.ok ∧ b.ok ∧ a.value + b.value < 2 ^ 31) := rfl
theorem value_sub : (a - b).value = a.value - b.value := rfl
theorem ok_sub : (a - b).ok = (a.ok ∧ b.ok ∧ b.value ≤ a.value) := rfl
theorem value_mul : (a * b).value = a.value * b.value := rfl
theorem ok_mul : (a * b).ok = (a.ok ∧ b.ok ∧ a.value * b.value < 2 ^ 31) := rfl
theorem value_div : (a / b).value = a.value / b.value := rfl
theorem ok_div : (a / b).ok = (a.ok ∧ b.ok ∧ 1 ≤ b.value) := rfl
theorem value_larger : (larger a b).value = max a.value b.value := rfl
theorem ok_larger : (larger a b).ok = (a.ok ∧ b.ok) := rfl
theorem ok_pick : (pick a b x y).ok =
    (a.ok ∧ b.ok ∧ (a.value ≤ b.value → x.ok) ∧ (b.value < a.value → y.ok)) := rfl
theorem ok_none : (all [] : Checked).ok = True := rfl
theorem ok_all : (all ((a, b) :: l)).ok =
    (a.ok ∧ b.ok ∧ (a.value ≤ b.value → (all l).ok)) := rfl
end Checked

/-- Turn the claim that a rule does not overflow into arithmetic. -/
macro "steps" rule:ident : tactic => `(tactic| simp only [$rule:ident, Checked.value_num, Checked.ok_num,
  Checked.value_int, Checked.ok_int, Checked.value_add, Checked.ok_add, Checked.value_sub, Checked.ok_sub,
  Checked.value_mul, Checked.ok_mul, Checked.value_div, Checked.ok_div, Checked.value_larger, Checked.ok_larger,
  Checked.ok_pick, Checked.ok_none, Checked.ok_all, implies_true, and_true])

theorem product (a b : Nat) (ha : a ≤ 8192) (hb : b ≤ 8192) : a * b ≤ 8192 * 8192 := Nat.mul_le_mul ha hb

/- This one is for whatever a file claims. -/
theorem acceptable_ok (w h pixels : Nat) (hw : w < 2 ^ 31) (hh : h < 2 ^ 31) (hp : pixels < 2 ^ 31) :
    (acceptable (int w) (int h) (int pixels)).ok := by
  have := product w h
  steps acceptable
  omega

theorem frames_ok (frames w h outW outH : Nat) (hf : frames < 2 ^ 31) (hw : 1 ≤ w ∧ w ≤ 8192) (hh : 1 ≤ h ∧ h ≤ 8192)
    (hx : 1 ≤ outW ∧ outW ≤ 8192) (hy : 1 ≤ outH ∧ outH ≤ 8192) :
    (acceptableFrames (int frames) (int w) (int h) (int outW) (int outH)).ok := by
  have a := product w h hw.2 hh.2
  have b := product outW outH hx.2 hy.2
  have c := Nat.mul_pos hw.1 hh.1
  have d := Nat.mul_pos hx.1 hy.1
  steps acceptableFrames
  simp only [num, mostFrames, mostFramePixels, mostFrameResults]
  omega

theorem bounded_ok (side bound : Nat) (hs : side < 2 ^ 31) (hb : bound < 2 ^ 31) :
    (bounded (int side) (int bound)).ok := by
  steps bounded
  omega

theorem fit_ok (w h x y : Nat) (hw : 1 ≤ w ∧ w ≤ 8192) (hh : 1 ≤ h ∧ h ≤ 8192) (hx : x ≤ 8192) (hy : y ≤ 8192) :
    (fitWidth (int w) (int h) (int x) (int y)).ok ∧ (fitHeight (int w) (int h) (int x) (int y)).ok := by
  have a := product x h hx hh.2
  have b := product y w hy hw.2
  have c := product w y hw.2 hy
  have d := product h x hh.2 hx
  constructor
  · steps fitWidth
    omega
  · steps fitHeight
    omega

theorem samples_ok (w h outW outH : Nat) (hw : 1 ≤ w ∧ w ≤ 8192) (hh : 1 ≤ h ∧ h ≤ 8192)
    (across : 1 ≤ outW ∧ outW ≤ 8192) (down : 1 ≤ outH ∧ outH ≤ 8192) :
    (leastSamples (int w) (int h) (int outW) (int outH)).ok := by
  have a := Nat.div_le_self (8 * (outW - 1)) w
  have b := Nat.div_le_self (8 * (outH - 1)) h
  steps leastSamples
  omega

theorem next_ok (least : Nat) (small : least ≤ 8) : (nextSamples (int least)).ok := by
  steps nextSamples
  omega

theorem reduced_ok (side samples : Nat) (hs : side ≤ 8192) (small : samples ≤ 8) :
    (reduced (int side) (int samples)).ok ∧ (padding (int side) (int samples)).ok := by
  have a := product side samples hs (by omega)
  constructor
  · steps reduced
    omega
  · steps padding
    steps reduced
    omega

theorem resizable_ok (w h outW outH orientation padX padY : Nat) (hw : w < 2 ^ 31) (hh : h < 2 ^ 31)
    (hx : outW < 2 ^ 31) (hy : outH < 2 ^ 31) (ho : orientation < 2 ^ 31) (px : padX < 2 ^ 31) (py : padY < 2 ^ 31) :
    (resizable (int w) (int h) (int outW) (int outH) (int orientation) (int padX) (int padY)).ok := by
  steps resizable
  omega

theorem rows_ok (h unit : Nat) (hh : h ≤ 8192) (ok : unit = 8 ∨ unit = 16) :
    (mcuRows (int h) (int unit)).ok ∧ (mcuRows (int h) (int unit)).value ≤ 1024 := by
  constructor
  · steps mcuRows
    omega
  · show (h + unit - 1) / unit ≤ 1024
    rcases ok with rfl | rfl <;> omega

theorem row_ok (w unit : Nat) (hw : 1 ≤ w ∧ w ≤ 8192) (ok : unit = 8 ∨ unit = 16) :
    (coefficientRow (int w) (int unit)).ok ∧ 1 ≤ (coefficientRow (int w) (int unit)).value ∧
    (coefficientRow (int w) (int unit)).value ≤ 393216 := by
  constructor
  · steps coefficientRow
    omega
  · show 1 ≤ (if unit ≤ 8 then 384 * ((w + 7) / 8) else 768 * ((w + 15) / 16)) ∧
      (if unit ≤ 8 then 384 * ((w + 7) / 8) else 768 * ((w + 15) / 16)) ≤ 393216
    split <;> omega

theorem extra_ok (w h unit : Nat) (hw : 1 ≤ w ∧ w ≤ 8192) (hh : h ≤ 8192) (ok : unit = 8 ∨ unit = 16) :
    (extraRows (int w) (int h) (int unit)).ok := by
  have a := rows_ok h unit hh ok
  have b := row_ok w unit hw ok
  have pixels : 4 * w * h ≤ 4 * 8192 * 8192 := Nat.mul_le_mul (by omega) hh
  have fits := Nat.div_le_self (4 * w * h) (coefficientRow (int w) (int unit)).value
  steps extraRows
  simp only [a.1, b.1, true_and]
  omega

/- ---- The text in C ---- -/

/-- An expression, and how strongly its last operator binds -/
structure Code where
  text : String
  level : Nat

def Code.within (c : Code) (level : Nat) : String :=
  if c.level < level then s!"({c.text})" else c.text

def operator (sign : String) (level : Nat) (a b : Code) : Code :=
  ⟨s!"{a.within level} {sign} {b.within (level + 1)}", level⟩

def conditions (list : List String) : String :=
  (list.foldl (fun (text, column) next =>
    if column = 0 then (next, next.length)
    else if column + next.length > 80 then (s!"{text} &&\n\t\t{next}", next.length)
    else (s!"{text} && {next}", column + next.length + 4)) ("", 0)).1

instance : Add Code := ⟨operator "+" 4⟩
instance : Sub Code := ⟨operator "-" 4⟩
instance : Mul Code := ⟨operator "*" 5⟩
instance : Div Code := ⟨operator "/" 5⟩
instance : Number Code where
  num n := ⟨toString n, 6⟩
  larger a b := ⟨s!"larger({a.text}, {b.text})", 6⟩
  pick a b x y := ⟨s!"{a.within 4} <= {b.within 4} ? {x.within 2} : {y.within 1}", 1⟩
  all pairs := ⟨conditions (pairs.map fun (a, b) => s!"{a.within 4} <= {b.within 4}"), 2⟩

def function (name : String) (parameters : List String) (body : Code) : String :=
  let list := ", ".intercalate (parameters.map ("int " ++ ·))
  s!"\nstatic inline int\n{name}({list})\n\{\n\treturn {body.text};\n}\n"

def name (n : String) : Code := ⟨n, 6⟩
def function1 (f : String) (a : String) (rule : Code → Code) :=
  function f [a] (rule (name a))
def function2 (f : String) (a b : String) (rule : Code → Code → Code) :=
  function f [a, b] (rule (name a) (name b))
def function3 (f : String) (a b c : String) (rule : Code → Code → Code → Code) :=
  function f [a, b, c] (rule (name a) (name b) (name c))
def function4 (f : String) (a b c d : String) (rule : Code → Code → Code → Code → Code) :=
  function f [a, b, c, d] (rule (name a) (name b) (name c) (name d))
def function5 (f : String) (a b c d e : String) (rule : Code → Code → Code → Code → Code → Code) :=
  function f [a, b, c, d, e] (rule (name a) (name b) (name c) (name d) (name e))
def function7 (f : String) (a b c d e g h : String)
    (rule : Code → Code → Code → Code → Code → Code → Code → Code) :=
  function f [a, b, c, d, e, g, h] (rule (name a) (name b) (name c) (name d) (name e) (name g) (name h))

def header : String :=
  "/* Generated by lean --run Write.lean geometry.h. Geometry.lean explains and proves these rules. */\n" ++
  "#pragma once\n" ++
  s!"\nenum \{\n\tMOST_FILE = {mostFile},\n\tMOST_PROFILE = {mostProfile},\n" ++
  s!"\tMOST_PIXELS = {mostPixels},\n\tMOST_JPEG_PIXELS = {mostJpegPixels},\n" ++
  s!"\tMOST_RARE_PIXELS = {mostRarePixels},\n\tMOST_PNG_PIXELS = {mostPngPixels},\n" ++
  s!"\tMOST_TIFF_PIXELS = {mostTiffPixels},\n\tMOST_CANVAS = {mostCanvas},\n" ++
  s!"\tMOST_RESULT = {mostResult},\n\tMOST_LOSSLESS = {mostLossless},\n\tMOST_FRAMES = {mostFrames},\n};\n" ++
  "\nstatic inline int\nlarger(int a, int b)\n{\n\treturn a > b ? a : b;\n}\n" ++
  function3 "acceptable" "w" "h" "pixels" acceptable ++
  function5 "acceptable_frames" "frames" "w" "h" "out_w" "out_h" acceptableFrames ++
  function2 "bounded" "side" "bound" bounded ++
  function4 "fit_width" "w" "h" "x" "y" fitWidth ++
  function4 "fit_height" "w" "h" "x" "y" fitHeight ++
  function4 "least_samples" "w" "h" "out_w" "out_h" leastSamples ++
  function1 "next_samples" "least" nextSamples ++
  function2 "reduced" "side" "samples" reduced ++
  function2 "padding" "side" "samples" padding ++
  function7 "resizable" "w" "h" "out_w" "out_h" "orientation" "pad_x" "pad_y" resizable ++
  function2 "mcu_rows" "h" "unit" mcuRows ++
  function2 "coefficient_row" "w" "unit" coefficientRow ++
  function3 "extra_rows" "w" "h" "unit" extraRows

/- ---- The text in JavaScript ---- -/

/-- Its numbers are exact up to 2 ^ 53, and only differ in how they divide. -/
structure Script where
  code : Code

instance : Add Script := ⟨fun a b => ⟨a.code + b.code⟩⟩
instance : Sub Script := ⟨fun a b => ⟨a.code - b.code⟩⟩
instance : Mul Script := ⟨fun a b => ⟨a.code * b.code⟩⟩
instance : Div Script := ⟨fun a b => ⟨⟨s!"Math.floor({(a.code / b.code).text})", 6⟩⟩⟩
instance : Number Script where
  num n := ⟨num n⟩
  larger a b := ⟨⟨s!"Math.max({a.code.text}, {b.code.text})", 6⟩⟩
  pick a b x y := ⟨pick a.code b.code x.code y.code⟩
  all pairs := ⟨all (pairs.map fun (a, b) => (a.code, b.code))⟩

def exported (name : String) (parameters : List String) (body : Script) : String :=
  s!"\nexport function {name}({", ".intercalate parameters}) \{\n    return {body.code.text};\n}\n"

def script : String :=
  "// Generated by lean --run Write.lean geometry.mjs. Geometry.lean explains and proves these rules.\n" ++
  s!"\nexport const mostFrameResults = {mostFrameResults};\n" ++
  exported "bounded" ["side", "bound"] (bounded ⟨name "side"⟩ ⟨name "bound"⟩) ++
  exported "fitWidth" ["w", "h", "x", "y"] (fitWidth ⟨name "w"⟩ ⟨name "h"⟩ ⟨name "x"⟩ ⟨name "y"⟩) ++
  exported "fitHeight" ["w", "h", "x", "y"] (fitHeight ⟨name "w"⟩ ⟨name "h"⟩ ⟨name "x"⟩ ⟨name "y"⟩)

end Proxy.Geometry
