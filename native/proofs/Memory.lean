import Exact
import Allocation

/- Proofs that 64 MiB are enough for each plan -/
namespace Kotsubu.Proofs
open Rules Claims Number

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

/-- The same for a picture of which only a part stays, which can be all of it. What resizes it only sees the part. -/
structure Cut (n w h cutW cutH outW outH pixels most : Nat) : Prop where
  file : n ≤ mostFile
  width : 1 ≤ w ∧ w ≤ 8192
  height : 1 ≤ h ∧ h ≤ 8192
  area : w * h ≤ pixels
  smaller : cutW * cutH ≤ w * h
  part : Accepted n cutW cutH outW outH pixels most

/-- This is all that is needed of what the checks let through. -/
theorem accepted {r : Request} (ok : r.Accepted pixels) :
    Cut r.bytes r.w r.h r.cutW r.cutH r.outW r.outH pixels mostResult := by
  have sides := (acceptable_iff _ _ _).mp ok.picture
  have fit := fits r sides.1 sides.2.2.1
  have smaller : r.cutW * r.cutH ≤ r.w * r.h := Nat.mul_le_mul (by omega) (by omega)
  have same : r.outW * r.cutH < r.outH * r.cutW + max r.cutW r.cutH ∧ r.outH * r.cutW < r.outW * r.cutH + max r.cutW r.cutH := by
    simp only [Request.outW, Request.outH, Request.cutW, Request.cutH]
    split <;> rename_i cover
    · exact part_proportions r.w r.h r.x r.y sides.1 sides.2.2.1 (ok.box cover).1 (ok.box cover).2
    · exact fit_proportions r.w r.h _ _ sides.1 sides.2.2.1 (bounded_le r.w r.x sides.1).1 (bounded_le r.h r.y sides.2.2.1).1
  exact ⟨ok.file, ⟨sides.1, sides.2.1⟩, ⟨sides.2.2.1, sides.2.2.2.1⟩, sides.2.2.2.2, smaller,
    ⟨ok.file, by omega, by omega, Nat.le_trans smaller sides.2.2.2.2, by omega, by omega, ok.result, same.1, same.2⟩⟩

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

/- The numbers in the rules are natural numbers, see `literal`. -/
theorem number (n : Nat) : (num n : Nat) = n := (rfl)
theorem maximum (a b : Nat) : larger a b = max a b := (rfl)
@[plan_entries] theorem same (name : String) (x : Nat) : named name x = x := (rfl)
theorem choice (a b x y : Nat) : pick a b x y = if a ≤ b then x else y := (rfl)

/- ---- Sums ---- -/

theorem cost_nil : cost ([] : List (Blocks Nat)) = 0 := (rfl)

theorem cost_cons (n s : Nat) (rest : List (Blocks Nat)) : cost (⟨n, s⟩ :: rest) = n * s + 40 * n + cost rest := by
  show n * s + bytesOf rest + 40 * (n + numberOf rest) = n * s + 40 * n + (bytesOf rest + 40 * numberOf rest)
  omega

theorem cost_append (a b : List (Blocks Nat)) : cost (a ++ b) = cost a + cost b := by
  induction a with
  | nil => exact (Nat.zero_add _).symm
  | cons x a ih =>
    rcases x with ⟨n, s⟩
    rw [List.cons_append, cost_cons, cost_cons, ih]
    omega

theorem most_nil (before most : Nat) : mostFrom before [] ≤ most ↔ before ≤ most := Iff.rfl

theorem most_cons (before most : Nat) (stay pass : List (Blocks Nat)) (rest : List (Part Nat)) :
    mostFrom before (⟨stay, pass⟩ :: rest) ≤ most ↔
    before + cost stay + cost pass ≤ most ∧ mostFrom (before + cost stay) rest ≤ most := Nat.max_le

/-- A plan that starts in a new instance has all of the memory behind the data and the stack. -/
theorem alone_fits (parts : List (Part Nat)) : Stage.needs ⟨[], parts⟩ ≤ memory ↔ mostFrom 0 parts ≤ 65758736 := by
  show 1350000 + 128 + 0 + 0 * (Stage.largest ⟨[], parts⟩ + 56) + mostFrom 0 parts ≤ 67108864 ↔ _
  omega

/-- The numbers behind the names -/
theorem limits_are : mostFile = 8388608 ∧ mostProfile = 262144 ∧ mostPixels = 12000000 ∧ mostRarePixels = 2097152 ∧
    mostCanvas = 6000000 ∧ mostResult = 6000000 ∧ mostJpegFile = 38000000 ∧
    mostMovie = 12582912 ∧ mostPiece = 65557 := by decide

/- ---- Tables of the resizers ---- -/

theorem expand (a b k : Nat) : (a + 3) * (3 * b + k) = 3 * (a * b) + k * a + 9 * b + 3 * k := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm a k]
  omega

theorem expand_strips (a b k : Nat) : (a + 15) * (3 * b + k) = 3 * (a * b) + k * a + 45 * b + 15 * k := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm a k]
  omega

/-- New pixels times the source rows below each of them -/
theorem rows_below (a : Accepted n w h outW outH pixels most) : outW * (h / outH) ≤ w + max w h / outH := by
  have pos := a.outHeight.1
  have rest := Nat.lt_mul_div_succ (max w h) pos
  have whole := Nat.mul_le_mul_left outW (Nat.mul_div_le h outH)
  have across := a.across
  have : outH * (outW * (h / outH)) < outH * (w + max w h / outH + 1) := by
    rw [Nat.mul_left_comm] at whole
    rw [Nat.mul_add, Nat.mul_add] at *
    omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)

/-- What the tables need if there are at most k old samples for each new one -/
theorem tables_most (a : Accepted n w h outW outH pixels most) (x : w / outW ≤ k) (y : h / outH ≤ k)
    (z : max w h / outH ≤ k) : cost (resizer w h outW outH) ≤ 4025900 + 960 * k := by
  have ⟨_, _⟩ := a.width
  have ⟨_, _⟩ := a.height
  have := a.outWidth
  have := a.outHeight
  have := Nat.mul_div_le w outW
  have := Nat.mul_div_le h outH
  have := rows_below a
  simp only [resizer, cost_cons, cost_nil, literal, expand_strips, plan_entries]
  simp only [expand]
  omega

/-- A strong reduction needs larger tables, but its result is small. -/
theorem resizer_most (a : Accepted n w h outW outH pixels most) :
    cost (resizer w h outW outH) ≤ 11890220 ∧
    cost (resizer w h outW outH) + frame outW outH ≤ max (4 * most + 4056620) 12906036 := by
  have ⟨_, _⟩ := a.width
  have ⟨_, _⟩ := a.height
  have := a.outWidth
  have := a.outHeight
  have result := a.result
  have all := tables_most (k := 8192) a (Nat.le_trans (Nat.div_le_self ..) (by omega))
    (Nat.le_trans (Nat.div_le_self ..) (by omega)) (Nat.le_trans (Nat.div_le_self ..) (by omega))
  refine ⟨all, ?_⟩
  simp only [frame, literal]
  have below (k j : Nat) (_ : 0 < k) (_ : 8192 / k ≤ j) (large : k ≤ outW ∧ k ≤ outH) :
      cost (resizer w h outW outH) ≤ 4025900 + 960 * j :=
    have most (s : Nat) (_ : s ≤ 8192) : s / k ≤ j := Nat.le_trans (Nat.div_le_div_right ‹_›) ‹_›
    tables_most a (Nat.le_trans (Nat.div_le_div_left large.1 ‹_›) (most w (by omega)))
      (Nat.le_trans (Nat.div_le_div_left large.2 ‹_›) (most h (by omega)))
      (Nat.le_trans (Nat.div_le_div_left large.2 ‹_›) (most (max w h) (by omega)))
  by_cases huge : 256 ≤ outW ∧ 256 ≤ outH
  · have := below 256 32 (by decide) (by decide) huge
    omega
  have less : outW * outH ≤ 255 * 8192 := by
    rcases Nat.lt_or_ge outW 256 with less | _
    · exact Nat.mul_le_mul (by omega) (by omega)
    · rw [Nat.mul_comm]
      exact Nat.mul_le_mul (by omega) (by omega)
  by_cases large : 32 ≤ outW ∧ 32 ≤ outH
  · have := below 32 256 (by decide) (by decide) large
    omega
  · have small : outW * outH ≤ 31 * 8192 := by
      rcases Nat.lt_or_ge outW 32 with less | _
      · exact Nat.mul_le_mul (by omega) (by omega)
      · rw [Nat.mul_comm]
        exact Nat.mul_le_mul (by omega) (by omega)
    omega

theorem areas_most (a : Accepted n w h outW outH pixels most) : cost (areas w h outW outH) ≤ 1016720 := by
  have ⟨_, _⟩ := a.width
  have ⟨_, _⟩ := a.height
  have := a.outWidth
  have := a.outHeight
  have := Nat.mul_div_le w outW
  have := Nat.mul_div_le h outH
  have := Nat.div_le_self w outW
  have := Nat.div_le_self h outH
  have (a b : Nat) : (a + 3) * (b + 2) = a * b + 2 * a + 3 * b + 6 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm a 2]
    omega
  simp only [areas, cost_cons, cost_nil, literal, this, plan_entries]
  omega

/-- The tables are smaller if the result isn't. -/
theorem areas_or_half (a : Accepted n w h outW outH pixels most) :
    cost (areas w h outW outH) ≤ 492368 ∨ 2 * (outW * outH) ≤ w * h := by
  have ⟨_, _⟩ := a.width
  have ⟨_, _⟩ := a.height
  have ⟨_, _⟩ := a.outWidth
  have ⟨_, _⟩ := a.outHeight
  have across := Nat.mul_div_le w outW
  have down := Nat.mul_div_le h outH
  by_cases wide : 2 ≤ w / outW
  · right
    have := Nat.mul_le_mul_left outW wide
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (by omega)
  by_cases high : 2 ≤ h / outH
  · right
    have := Nat.mul_le_mul_left outH high
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul (by omega) (by omega)
  left
  have (a b : Nat) : (a + 3) * (b + 2) = a * b + 2 * a + 3 * b + 6 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm a 2]
    omega
  simp only [areas, cost_cons, cost_nil, literal, this, plan_entries]
  omega

/-- The tables for brightness and colors -/
theorem plane_tables (a : Accepted n w h outW outH pixels most) (x : w / outW ≤ j) (y : h / outH ≤ k) :
    cost (planeTables w h outW outH) ≤ 3446034 + 342 * outW + 318 * outH + 1062 * j + 558 * k := by
  have ⟨_, _⟩ := a.width
  have ⟨_, _⟩ := a.height
  have := Nat.mul_div_le w outW
  have := Nat.mul_div_le h outH
  have rows (a b : Nat) : (a + 3) * (6 * b + 10) = 6 * (a * b) + 10 * a + 18 * b + 30 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm a 10]
    omega
  have down (a b : Nat) : (a + 3) * (7 * b + 11) = 7 * (a * b) + 11 * a + 21 * b + 33 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm a 11]
    omega
  have across (a b : Nat) : (a + 15) * (7 * b + 11) = 7 * (a * b) + 11 * a + 105 * b + 165 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm a 11]
    omega
  simp only [planeTables, cost_cons, cost_nil, literal, rows, down outH, across outW, plan_entries]
  omega

theorem planes_tables (a : Accepted n w h outW outH pixels most) (x : w / outW ≤ k) (y : h / outH ≤ k) :
    cost (planeTables w h outW outH) ≤ 3446034 + 342 * outW + 318 * outH + 1620 * k :=
  Nat.le_trans (plane_tables a x y) (by omega)

/- ---- What decoders need ---- -/

/-- What is known of a picture that is accepted, or of a strip or tile -/
structure Sides (w h pixels : Nat) : Prop where
  width : w ≤ 8192
  height : h ≤ 8192
  area : w * h ≤ pixels

theorem Accepted.sides (a : Accepted n w h outW outH pixels most) : Sides w h pixels :=
  ⟨a.width.2, a.height.2, a.area⟩

theorem Cut.sides (c : Cut n w h cutW cutH outW outH pixels most) : Sides w h pixels :=
  ⟨c.width.2, c.height.2, c.area⟩

theorem sides_most (s : Sides w h pixels) (k : Nat) : (w + k) * (h + k) ≤ pixels + 16384 * k + k * k := by
  have ⟨_, _, area⟩ := s
  have := Nat.mul_le_mul_right k (show w + h ≤ 16384 by omega)
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm k h]
  rw [Nat.add_mul] at this
  omega

theorem planes_most (a : Accepted n w h outW outH pixels mostResult) : planes outW outH ≤ 18750000 := by
  have ⟨_, _⟩ := a.width
  have ⟨_, _⟩ := a.height
  have := a.outWidth
  have := a.outHeight
  have := blocks_most outH outW 15 (by omega) (by omega) (Nat.mul_comm outW outH ▸ a.result) (by decide)
  exact Nat.le_trans (Nat.mul_le_mul_left 3 this) (by decide)

set_option maxHeartbeats 1000000 in
theorem lossless_most (s : Sides w h pixels) :
    cost (lossless w h) ≤ 4 * min pixels 1196032 + 5 * ((pixels + 49161) / 4) + 5715000 := by
  have ⟨_, _, area⟩ := s
  have := sides_most s 3
  simp only [lossless, lastPixels, cost_cons, cost_nil, literal, choice, plan_entries]
  generalize (w + 3) * (h + 3) = more at *
  generalize w * h = p at *
  split <;> omega

theorem lossy_most (width : w ≤ 8192) : cost (lossy w) ≤ 3191200 := by
  simp only [lossy, cost_cons, cost_nil, literal, plan_entries]
  omega

theorem sample_rows_most (width : w ≤ 8192) : cost (jpegSamples w) ≤ 15600000 := by
  simp only [jpegSamples, cost_cons, cost_nil, literal, plan_entries]
  omega

/-- The reader for a frame of an animated PNG file -/
theorem reader_most (width : w ≤ 8192) : cost (pngReader w 1) ≤ 375000 := by
  simp only [pngReader, cost_cons, cost_nil, literal, maximum, plan_entries]
  omega

theorem smaller_most (a b : Nat) : (if a ≤ b then a else b) ≤ b := by
  split <;> omega

theorem tiff_decoder (file : n ≤ mostFile) (s : Sides w h mostRarePixels) (deep : depth ≤ 16) :
    cost (tiffLines w depth) ≤ 2110000 ∧ (∀ decoder ∈ tiffDecoders n w h depth, cost decoder ≤ 38000000) ∧
    cost (tiffPlanes n w h depth) ≤ 42150000 := by
  have ⟨width, height, area⟩ := s
  have := lossless_most s
  have := sample_rows_most width
  have := lossy_most width
  have row : depth * w ≤ 16 * 8192 := Nat.mul_le_mul deep width
  have all : depth * (w * h) ≤ 16 * mostRarePixels := Nat.mul_le_mul deep area
  have samples := Nat.mul_le_mul (show max w h / 8 + 35 ≤ 1059 by omega) (show max w h / 8 + 97 ≤ 1121 by omega)
  simp only [limits_are] at *
  refine ⟨?_, fun decoder is => ?_, ?_⟩
  · clear samples all
    have : larger (depth * w) 65536 ≤ 131072 := Nat.max_le.mpr ⟨row, by decide⟩
    simp only [tiffLines, cost_append, cost_cons, cost_nil, literal, plan_entries]
    omega
  · simp only [tiffDecoders, List.mem_cons, List.not_mem_nil, or_false] at is
    rcases is with rfl | rfl | rfl | rfl | rfl
    · simp only [tiffCopy, cost_append, cost_cons, cost_nil, literal, plan_entries]
      omega
    · simp only [tiffCopy, cost_append, cost_cons, cost_nil, plan_entries]
      simp only [choice]
      simp only [literal]
      have := smaller_most (depth * (w * h) + 800) (8661792 + 2 * larger (depth * w) 65536)
      have : larger (depth * w) 65536 ≤ 131072 := Nat.max_le.mpr ⟨row, by decide⟩
      omega
    · simp only [cost_cons, cost_nil, literal, maximum, plan_entries]
      omega
    · rw [cost_append]
      simp only [cost_cons, cost_nil, plan_entries]
      clear samples all row
      omega
    · simp only [tiffCopy, cost_append, cost_cons, cost_nil, literal, plan_entries]
      omega
  · simp only [tiffPlanes, tiffCopy, cost_append, cost_cons, cost_nil, literal, plan_entries]
    omega

/- ---- Reading ---- -/

/-- The sum of a plan that starts in a new instance fits, and it isn't empty. -/
structure Good (source outW outH : Nat) (stage : Stage Nat) : Prop where
  alone : stage.left = []
  fits : mostFrom 0 stage.parts ≤ 65758736
  room : ∀ most, mostFrom 0 stage.parts ≤ most → source + frame outW outH ≤ most

theorem Good.reads {r : Request} (good : Good source r.outW r.outH stage) : Reads source r stage := by
  rcases stage with ⟨left, parts⟩
  have none : left = [] := good.alone
  subst none
  exact ⟨enough_facts ((alone_fits parts).mpr good.fits), rfl, good.room _ (Nat.le_refl _)⟩

/-- Write a plan as sums. -/
macro "sums" : tactic => `(tactic| simp only [readPng, readInterlacedPng, pngRing, readJpeg, readRareJpeg, readJpegWith, readWebp, readGif, readBmp,
  readPixels, readTiffRows, readTiffWhole, readTiffJpeg, readApng, apngMovie, apngPictures, gifMovie, webpMovie, pixelMovie,
  gifPictures, webpPictures, profiles, pngReader, apng, pngFrame, openGif, gif, webp, changes, movie, eachFrame, deflater, pieces,
  rawFile, most_cons, most_nil, cost_append, cost_cons, cost_nil, limits_are, literal, number, maximum, plan_entries] at *)

section
variable {n w h cutW cutH outW outH pixels : Nat}

theorem png_good (c : Cut n w h cutW cutH outW outH pixels mostResult) :
    Good n outW outH (readPng n w h cutW cutH outW outH) := by
  have a := c.part
  have ⟨_, _⟩ := c.width
  have file := c.file
  have := resizer_most a
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> omega

/-- The even rows are about half of the picture. -/
theorem even_rows : 4 * w * ((h + 1) / 2) ≤ 2 * (w * h) + 2 * w := by
  have := Nat.mul_le_mul_left (2 * w) (show 2 * ((h + 1) / 2) ≤ h + 1 by omega)
  rwa [← Nat.mul_assoc, Nat.mul_right_comm 2 w 2, Nat.mul_add, Nat.mul_one, Nat.mul_assoc 2 w h] at this

theorem interlaced_png_good (c : Cut n w h cutW cutH outW outH mostPixels mostResult) :
    Good n outW outH (readInterlacedPng n w h cutW cutH outW outH) := by
  have a := c.part
  have ⟨_, _⟩ := c.width
  have area := c.area
  have := even_rows (w := w) (h := h)
  have file := c.file
  have := resizer_most a
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> omega

/-- The tables are only large for a small result. -/
theorem jpeg_sizes (a : Accepted n w h outW outH pixels mostResult) :
    cost (resizer w h outW outH) + max (frame outW outH) (planes outW outH) + cost (planeTables w h outW outH) ≤
      35620000 ∧
    cost (resizer w h outW outH) + max (frame outW outH) (planes outW outH) + frame outW outH ≤ 52150000 := by
  have ⟨_, _⟩ := a.width
  have ⟨_, _⟩ := a.height
  have := a.outWidth
  have := a.outHeight
  have result := a.result
  have := planes_most a
  simp only [limits_are] at result
  by_cases large : 64 ≤ outW ∧ 64 ≤ outH
  · have across : w / outW ≤ 128 := Nat.le_trans (Nat.div_le_div_left large.1 (by decide)) (by omega)
    have down : h / outH ≤ 128 := Nat.le_trans (Nat.div_le_div_left large.2 (by decide)) (by omega)
    have := tables_most a across down (Nat.le_trans (Nat.div_le_div_left large.2 (by decide)) (by omega))
    have := planes_tables a across down
    have short : outW ≤ 2449 ∨ outH ≤ 2449 := by
      rcases Nat.lt_or_ge outW 2450 with _ | wide
      · exact .inl (by omega)
      · refine .inr (Nat.le_of_not_lt fun high => ?_)
        have := Nat.mul_le_mul wide high
        omega
    simp only [frame, literal]
    omega
  · have small : outW * outH ≤ 63 * 8192 ∧ (outW + 15) * (outH + 15) ≤ 78 * 8207 := by
      rcases Nat.lt_or_ge outW 64 with less | _
      · exact ⟨Nat.mul_le_mul (by omega) (by omega), Nat.mul_le_mul (by omega) (by omega)⟩
      · rw [Nat.mul_comm, Nat.mul_comm (outW + 15)]
        exact ⟨Nat.mul_le_mul (by omega) (by omega), Nat.mul_le_mul (by omega) (by omega)⟩
    have : planes outW outH ≤ 1920438 := by
      simp only [planes, literal]
      omega
    have := planes_tables (k := 8192) a (Nat.le_trans (Nat.div_le_self ..) (by omega))
      (Nat.le_trans (Nat.div_le_self ..) (by omega))
    have := (resizer_most a).1
    simp only [frame, literal]
    omega

/-- The same if the source is small -/
theorem small_jpeg_sizes (a : Accepted n w h outW outH mostRarePixels mostResult) :
    cost (resizer w h outW outH) + max (frame outW outH) (planes outW outH) + cost (planeTables w h outW outH) ≤
      33300000 ∧
    cost (resizer w h outW outH) + max (frame outW outH) (planes outW outH) + frame outW outH ≤ 41300000 := by
  have ⟨_, _⟩ := a.width
  have ⟨_, _⟩ := a.height
  have := a.outWidth
  have := a.outHeight
  have result := a.smaller.result
  have all : planes outW outH = 3 * (outW * outH) + 45 * outW + 45 * outH + 675 := by
    show 3 * ((outW + 15) * (outH + 15)) = _
    rw [Nat.add_mul, Nat.mul_add outW]
    omega
  have := resizer_most a.smaller
  simp only [limits_are] at *
  by_cases large : 64 ≤ outW ∧ 64 ≤ outH
  · have across : w / outW ≤ 128 := Nat.le_trans (Nat.div_le_div_left large.1 (by decide)) (by omega)
    have down : h / outH ≤ 128 := Nat.le_trans (Nat.div_le_div_left large.2 (by decide)) (by omega)
    have := tables_most a across down (Nat.le_trans (Nat.div_le_div_left large.2 (by decide)) (by omega))
    have := planes_tables a across down
    simp only [frame, literal] at *
    omega
  · have small : outW * outH ≤ 63 * 8192 ∧ (outW + 15) * (outH + 15) ≤ 78 * 8207 := by
      rcases Nat.lt_or_ge outW 64 with less | _
      · exact ⟨Nat.mul_le_mul (by omega) (by omega), Nat.mul_le_mul (by omega) (by omega)⟩
      · rw [Nat.mul_comm, Nat.mul_comm (outW + 15)]
        exact ⟨Nat.mul_le_mul (by omega) (by omega), Nat.mul_le_mul (by omega) (by omega)⟩
    have : planes outW outH ≤ 1920438 := by
      simp only [planes, literal]
      omega
    have : cost (planeTables w h outW outH) ≤ 19400000 := by
      have down : h / outH ≤ 8192 := Nat.le_trans (Nat.div_le_self ..) (by omega)
      rcases Nat.lt_or_ge outW 64 with _ | wide
      · have := plane_tables a (Nat.le_trans (Nat.div_le_self ..) (by omega) : w / outW ≤ 8192) down
        omega
      · have := plane_tables a (Nat.le_trans (Nat.div_le_div_left wide (by decide)) (by omega) : w / outW ≤ 128) down
        omega
    simp only [frame, literal] at *
    omega

theorem jpeg_good (c : Cut n w h cutW cutH outW outH pixels mostResult) :
    Good n outW outH (readJpeg n w h cutW cutH outW outH) := by
  have a := c.part
  have ⟨_, _⟩ := c.width
  have ⟨_, _⟩ := c.height
  have file := c.file
  have := jpeg_sizes a
  have rows := Nat.mul_le_mul (show max w h / 8 + 35 ≤ 1059 by omega) (show max w h / 8 + 97 ≤ 1121 by omega)
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> omega

/-- Only one side of a picture with few pixels can be long. -/
theorem short_side (a : Accepted n w h outW outH mostRarePixels mostResult) : w + h ≤ 8448 := by
  have ⟨_, _⟩ := a.width
  have ⟨_, _⟩ := a.height
  have area := a.area
  obtain ⟨i, across⟩ : ∃ i, w + i = 8192 := ⟨8192 - w, by omega⟩
  obtain ⟨j, down⟩ : ∃ j, h + j = 8192 := ⟨8192 - h, by omega⟩
  have all : (w + i) * (h + j) = 8192 * 8192 := by rw [across, down]
  have right : i * (h + j) = i * 8192 := by rw [down]
  have below : (w + i) * j = 8192 * j := by rw [across]
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add] at all
  rw [Nat.mul_add] at right
  rw [Nat.add_mul] at below
  simp only [limits_are] at area
  omega

/-- The tables are only large for a small result, and a file of a rare kind has few pixels. -/
theorem rare_sizes (a : Accepted n w h outW outH mostRarePixels mostResult) :
    cost (resizer w h outW outH) + max (frame outW outH) (planes outW outH) + cost (planeTables w h outW outH) ≤
      18130000 := by
  have ⟨_, _⟩ := a.width
  have ⟨_, _⟩ := a.height
  have ⟨_, _⟩ := a.outWidth
  have ⟨_, _⟩ := a.outHeight
  have sides := short_side a
  have result := Nat.le_trans (Nat.mul_le_mul a.outWidth.2 a.outHeight.2) a.area
  have := Nat.mul_div_le w outW
  have := Nat.mul_div_le h outH
  have := rows_below a
  have rows (a b : Nat) : (a + 3) * (6 * b + 10) = 6 * (a * b) + 10 * a + 18 * b + 30 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm a 10]
    omega
  have lower (a b : Nat) : (a + 3) * (7 * b + 11) = 7 * (a * b) + 11 * a + 21 * b + 33 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm a 11]
    omega
  have wider (a b : Nat) : (a + 15) * (7 * b + 11) = 7 * (a * b) + 11 * a + 105 * b + 165 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm a 11]
    omega
  have blocks : (outW + 15) * (outH + 15) = outW * outH + 15 * outW + 15 * outH + 225 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm outW 15]
    omega
  have across (k : Nat) (_ : 0 < k) (_ : k ≤ outW) : w / outW ≤ w / k := Nat.div_le_div_left ‹_› ‹_›
  have down (k : Nat) (_ : 0 < k) (_ : k ≤ outH) : h / outH ≤ h / k := Nat.div_le_div_left ‹_› ‹_›
  have most (k : Nat) (_ : 0 < k) (_ : k ≤ outH) : max w h / outH ≤ max w h / k := Nat.div_le_div_left ‹_› ‹_›
  simp only [limits_are] at result
  simp only [resizer, planeTables, planes, frame, cost_cons, cost_nil, literal, expand_strips, rows, lower outH, wider outW, blocks, plan_entries]
  simp only [expand]
  rcases Nat.lt_or_ge outW 8 with thin | wide <;> rcases Nat.lt_or_ge outH 8 with flat | high
  · have := Nat.mul_le_mul (show outW ≤ 7 by omega) (show outH ≤ 7 by omega)
    have := across 1 (by decide) (by omega)
    have := down 1 (by decide) (by omega)
    have := most 1 (by decide) (by omega)
    omega
  · have := Nat.mul_le_mul (show outW ≤ 7 by omega) (show outH ≤ 8192 by omega)
    have := across 1 (by decide) (by omega)
    have := down 8 (by decide) high
    have := most 8 (by decide) high
    omega
  · have := Nat.mul_le_mul (show outW ≤ 8192 by omega) (show outH ≤ 7 by omega)
    have := across 8 (by decide) wide
    have := down 1 (by decide) (by omega)
    have := most 1 (by decide) (by omega)
    omega
  · have := across 8 (by decide) wide
    have := down 8 (by decide) high
    have := most 8 (by decide) high
    omega

theorem rare_jpeg_good (c : Cut n w h cutW cutH outW outH mostRarePixels mostResult) :
    Good n outW outH (readRareJpeg n w h cutW cutH outW outH) := by
  have a := c.part
  have ⟨_, _⟩ := c.width
  have ⟨_, _⟩ := c.height
  have file := c.file
  have := rare_sizes a
  have := (jpeg_sizes a).2
  have rows := Nat.mul_le_mul (show max w h / 8 + 35 ≤ 1059 by omega) (show max w h / 8 + 97 ≤ 1121 by omega)
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> omega

theorem webp_good (c : Cut n w h cutW cutH outW outH mostPixels mostResult) :
    Good n outW outH (readWebp n w h cutW cutH outW outH) := by
  have a := c.part
  have ⟨_, _⟩ := c.width
  have file := c.file
  have := resizer_most a
  have := lossless_most c.sides
  have := lossy_most c.width.2
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> omega

theorem gif_good (c : Cut n w h cutW cutH outW outH mostPixels mostResult) :
    Good n outW outH (readGif n w h cutW cutH outW outH) := by
  have a := c.part
  have ⟨_, _⟩ := c.width
  have file := c.file
  have area := c.area
  have := resizer_most a
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> omega

theorem bmp_good (c : Cut n w h cutW cutH outW outH mostWholePixels mostResult) :
    Good n outW outH (readBmp n w h cutW cutH outW outH) := by
  have a := c.part
  have file := c.file
  have area := c.area
  have := resizer_most a.smaller
  simp only [show mostWholePixels = 4194304 from rfl] at *
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> omega

theorem pixels_good (c : Cut n w h cutW cutH outW outH mostWholePixels mostResult) :
    Good (4 * (w * h)) outW outH (readPixels w h cutW cutH outW outH) := by
  have a := c.part
  have area := c.area
  have := resizer_most a.smaller
  simp only [show mostWholePixels = 4194304 from rfl] at *
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> omega

theorem tiff_rows_good (c : Cut n w h cutW cutH outW outH mostRarePixels mostResult) (s : Sides w partH mostRarePixels)
    (deep : depth ≤ 16) :
    ∀ decoder ∈ tiffDecoders n w partH depth, Good n outW outH (readTiffRows n w h cutW cutH outW outH depth decoder) := by
  intro decoder is
  have a := c.part
  have ⟨_, _⟩ := c.width
  have file := c.file
  have ⟨_, most, _⟩ := tiff_decoder file s deep
  have := most decoder is
  have := resizer_most a.smaller
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> omega

theorem tiff_whole_good (c : Cut n w h cutW cutH outW outH mostRarePixels mostResult) (s : Sides partW partH mostRarePixels)
    (deep : depth ≤ 16) :
    ∀ decoder ∈ tiffPlanes n partW partH depth :: tiffDecoders n partW partH depth, Good n outW outH (readTiffWhole n w h cutW cutH outW outH partW depth decoder) := by
  intro decoder is
  have a := c.part
  have file := c.file
  have area := c.area
  have ⟨_, most, planes⟩ := tiff_decoder file s deep
  have : cost decoder ≤ 42150000 := by
    rcases List.mem_cons.mp is with rfl | other
    · exact planes
    · exact Nat.le_trans (most decoder other) (by decide)
  have := resizer_most a.smaller
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> omega

theorem tiff_jpeg_good (c : Cut n w h cutW cutH outW outH mostRarePixels mostResult) :
    Good n outW outH (readTiffJpeg n w h cutW cutH outW outH) := by
  have a := c.part
  have ⟨_, _⟩ := c.width
  have ⟨_, _⟩ := c.height
  have file := c.file
  have := small_jpeg_sizes a
  have := rare_sizes a
  have rows := Nat.mul_le_mul (show max w h / 8 + 35 ≤ 1059 by omega) (show max w h / 8 + 97 ≤ 1121 by omega)
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> omega

theorem apng_good (c : Cut n w h cutW cutH outW outH mostRarePixels mostResult) :
    Good n outW outH (readApng n w h cutW cutH outW outH) := by
  have a := c.part
  have file := c.file
  have area := c.area
  have := reader_most c.width.2
  have := resizer_most a.smaller
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> omega

/- ---- Animations ---- -/

/-- A bit for each pixel, in words of 16 bits for each row -/
theorem marks_most (w h : Nat) : 16 * ((w + 15) / 16 * h) ≤ w * h + 15 * h := by
  rw [← Nat.mul_assoc, ← Nat.add_mul]
  exact Nat.mul_le_mul_right h (by omega)

theorem gif_movie_good (c : Cut n w h cutW cutH outW outH mostRarePixels mostResult) :
    Good n outW outH (gifMovie n w h cutW cutH outW outH) := by
  have a := c.part
  have ⟨_, _⟩ := c.width
  have := marks_most w h
  have ⟨_, _⟩ := c.height
  have : outH ≤ 8192 := Nat.le_trans a.outHeight.2 a.height.2
  have := marks_most outW outH
  have file := c.file
  have area := c.area
  have := areas_most a
  have result := a.smaller.result
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> simp only [choice, frame, literal] at * <;>
    (repeat' split) <;> omega

theorem webp_movie_good (c : Cut n w h cutW cutH outW outH mostRarePixels mostResult) :
    Good n outW outH (webpMovie n w h cutW cutH outW outH) := by
  have a := c.part
  have ⟨_, _⟩ := c.width
  have := marks_most w h
  have ⟨_, _⟩ := c.height
  have : outH ≤ 8192 := Nat.le_trans a.outHeight.2 a.height.2
  have := marks_most outW outH
  have file := c.file
  have area := c.area
  have := areas_most a
  have := lossless_most c.sides
  have := lossy_most c.width.2
  have result := a.smaller.result
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> simp only [choice, frame, literal] at * <;>
    (repeat' split) <;> omega

theorem apng_movie_good (c : Cut n w h cutW cutH outW outH mostRarePixels mostResult) :
    Good n outW outH (apngMovie n w h cutW cutH outW outH) := by
  have a := c.part
  have ⟨_, _⟩ := c.width
  have := marks_most w h
  have ⟨_, _⟩ := c.height
  have : outH ≤ 8192 := Nat.le_trans a.outHeight.2 a.height.2
  have := marks_most outW outH
  have file := c.file
  have area := c.area
  have := areas_most a
  have := (areas_or_half a).imp_right (Nat.le_trans · c.smaller)
  have := reader_most c.width.2
  have result := a.smaller.result
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> simp only [choice, frame, literal] at * <;>
    (repeat' split) <;> omega

theorem pixel_movie_good (c : Cut n w h cutW cutH outW outH mostRarePixels mostResult) :
    Good (4 * (w * h)) outW outH (pixelMovie w h cutW cutH outW outH) := by
  have a := c.part
  have area := c.area
  have := areas_most a
  have result := a.smaller.result
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> simp only [choice, frame, literal] at * <;>
    (repeat' split) <;> omega

theorem gif_pictures_good (c : Cut n w h cutW cutH outW outH mostRarePixels mostResult) :
    Good n outW outH (gifPictures n w h cutW cutH outW outH) := by
  have a := c.part
  have ⟨_, _⟩ := c.width
  have := marks_most w h
  have ⟨_, _⟩ := c.height
  have : outH ≤ 8192 := Nat.le_trans a.outHeight.2 a.height.2
  have := marks_most outW outH
  have file := c.file
  have area := c.area
  have := areas_most a
  have result := a.smaller.result
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> simp only [frame, literal] at * <;> omega

theorem webp_pictures_good (c : Cut n w h cutW cutH outW outH mostRarePixels mostResult) :
    Good n outW outH (webpPictures n w h cutW cutH outW outH) := by
  have a := c.part
  have ⟨_, _⟩ := c.width
  have := marks_most w h
  have ⟨_, _⟩ := c.height
  have : outH ≤ 8192 := Nat.le_trans a.outHeight.2 a.height.2
  have := marks_most outW outH
  have file := c.file
  have area := c.area
  have := areas_most a
  have := lossless_most c.sides
  have := lossy_most c.width.2
  have result := a.smaller.result
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> simp only [frame, literal] at * <;> omega

theorem apng_pictures_good (c : Cut n w h cutW cutH outW outH mostRarePixels mostResult) :
    Good n outW outH (apngPictures n w h cutW cutH outW outH) := by
  have a := c.part
  have ⟨_, _⟩ := c.width
  have := marks_most w h
  have ⟨_, _⟩ := c.height
  have : outH ≤ 8192 := Nat.le_trans a.outHeight.2 a.height.2
  have := marks_most outW outH
  have file := c.file
  have area := c.area
  have := areas_most a
  have := reader_most c.width.2
  have result := a.smaller.result
  refine ⟨rfl, ?_, fun most le => ?_⟩ <;> sums <;> simp only [frame, literal] at * <;> omega

end

/- ---- Writing ---- -/

theorem largest_nil (most : Nat) : largestOf ([] : List (Blocks Nat)) ≤ most ↔ True := iff_true_intro (Nat.zero_le _)
theorem largest_cons (n s : Nat) (rest : List (Blocks Nat)) (most : Nat) :
    largestOf (⟨n, s⟩ :: rest) ≤ most ↔ s ≤ most ∧ largestOf rest ≤ most := Nat.max_le
theorem largest_append (a b : List (Blocks Nat)) (most : Nat) :
    largestOf (a ++ b) ≤ most ↔ largestOf a ≤ most ∧ largestOf b ≤ most := by
  induction a with
  | nil => simp only [List.nil_append, largest_nil, true_and]
  | cons x a ih =>
    rcases x with ⟨n, s⟩
    rw [List.cons_append, largest_cons, largest_cons, ih, and_assoc]

/-- The sum of a plan that starts behind a picture and its profile fits. -/
theorem write_behind {outW outH bytes picture large sum : Nat} {part : Part Nat} (all : frame outW outH ≤ picture)
    (largest : largestOf (part.stay ++ part.pass) ≤ large) (most : cost part.stay + cost part.pass ≤ sum)
    (fits : picture + 2 * large + sum ≤ 65496480) (room : bytes ≤ cost part.stay + cost part.pass) :
    Writes outW outH bytes ⟨[⟨1, picture⟩, ⟨1, mostProfile⟩], [part]⟩ := by
  refine ⟨enough_facts ?_, ⟨Nat.le_refl 2, ?_⟩, ?_⟩
  · have : Stage.largest ⟨[⟨1, picture⟩, ⟨1, mostProfile⟩], [part]⟩ ≤ large := by
      show largestOf (part.stay ++ part.pass ++ []) ≤ large
      rwa [List.append_nil]
    show 1350000 + 128 + (1 * picture + (1 * 262144 + 0)) + 2 * (_ + 56) +
      max (0 + cost part.stay + cost part.pass) (0 + cost part.stay) ≤ 67108864
    omega
  · show frame outW outH + 262144 ≤ 1 * picture + (1 * 262144 + 0)
    omega
  · show bytes ≤ max (0 + cost part.stay + cost part.pass) (0 + cost part.stay)
    omega

theorem write_good {outW outH bytes large sum : Nat} {part : Part Nat}
    (largest : largestOf (part.stay ++ part.pass) ≤ large) (most : cost part.stay + cost part.pass ≤ sum)
    (fits : frame outW outH + 2 * large + sum ≤ 65496416) (room : bytes ≤ cost part.stay + cost part.pass) :
    Writes outW outH bytes ⟨result outW outH, [part]⟩ :=
  write_behind (Nat.le_add_right _ 64) largest most (by omega) room

theorem write_webp (result : outW * outH ≤ mostResult) (small : bytes ≤ rawFile outW outH) :
    Writes outW outH bytes (writeWebp outW outH bytes) := by
  refine write_good (large := 262244) (sum := 31000000) ?_ ?_ ?_ ?_ <;>
    simp only [pieces, rawFile, largest_cons, largest_append, largest_nil, cost_append, cost_cons, cost_nil, frame,
      limits_are, literal, number, and_true, plan_entries] at * <;> omega

theorem write_png (result : outW * outH ≤ mostResult) (small : bytes ≤ rawFile outW outH) :
    Writes outW outH bytes (writePng outW outH bytes) := by
  refine write_good (large := 1272000) (sum := 33300000) ?_ ?_ ?_ ?_
  · simp only [pieces, deflater, largest_cons, largest_append, largest_nil, limits_are, literal, number, and_true, plan_entries]
    omega
  · simp only [pieces, deflater, rawFile, cost_append, cost_cons, cost_nil, limits_are, literal, number, plan_entries] at *
    omega
  · simp only [frame, limits_are, literal] at *
    omega
  · simp only [pieces, deflater, cost_append, cost_cons, cost_nil, limits_are, literal, number, plan_entries]
    omega

theorem cost_has {b : Blocks Nat} : ∀ {blocks : List (Blocks Nat)}, b ∈ blocks → b.number * b.size ≤ cost blocks
  | ⟨n, s⟩ :: rest, mem => by
    rw [cost_cons]
    rcases List.mem_cons.mp mem with rfl | mem
    · show n * s ≤ _
      omega
    · have := cost_has mem
      omega

theorem jpeg_picture (width : aSide outW) (height : aSide outH) (area : outW * outH ≤ mostResult) :
    larger (frame outW outH + 64) (planes outW outH) ≤ 24000064 := by
  have samples := blocks_most outH outW 15 height.2 width.2 (Nat.mul_comm outW outH ▸ area) (by decide)
  have frames : frame outW outH ≤ 24000000 := Nat.le_trans (Nat.mul_le_mul_left 4 area) (by decide)
  have planes : planes outW outH ≤ 24000000 := Nat.le_trans (Nat.mul_le_mul_left 3 samples) (by decide)
  exact Nat.max_le.mpr ⟨by omega, by omega⟩

theorem write_jpeg (width : aSide outW) (height : aSide outH) (area : outW * outH ≤ mostResult)
    (small : bytes ≤ mostJpegFile) : Writes outW outH bytes (writeJpeg outW outH bytes) := by
  have picture := jpeg_picture width height area
  have all : frame outW outH ≤ larger (frame outW outH + 64) (planes outW outH) :=
    Nat.le_trans (Nat.le_add_right _ 64) (Nat.le_max_left _ _)
  have blocks : rowOfBlocks outW ≤ 3075 := by
    have ⟨_, _⟩ := width
    show 3 * ((outW + 15) / 8) ≤ 3075
    omega
  have side := width.2
  have file : bytes ≤ 38000000 := small
  clear width height area small
  unfold writeJpeg
  generalize larger (frame outW outH + 64) (planes outW outH) = left at *
  generalize rowOfBlocks outW = row at *
  have room : bytes ≤ (bytes / 65000 + 8) * mostPiece := by
    simp only [limits_are]
    omega
  refine write_behind (large := 397696) (sum := 40600000) all ?_ ?_ (by omega) ?_
  · simp only [largest_cons, largest_append, largest_nil, limits_are, literal, number, and_true, plan_entries]
    omega
  · simp only [cost_cons, cost_nil, limits_are, literal, number, plan_entries]
    omega
  · refine Nat.le_trans (Nat.le_trans room (cost_has (b := ⟨bytes / 65000 + 8, mostPiece⟩) ?_)) (Nat.le_add_right _ _)
    simp only [number, List.mem_cons, true_or, or_true]

theorem write_pixels (width : aSide outW) (height : aSide outH) (area : outW * outH ≤ mostResult) :
    Writes outW outH 0 (writePixels outW outH) := by
  have picture := jpeg_picture width height area
  have all : frame outW outH ≤ larger (frame outW outH + 64) (planes outW outH) :=
    Nat.le_trans (Nat.le_add_right _ 64) (Nat.le_max_left _ _)
  unfold writePixels
  exact write_behind (large := 100) (sum := 140) all (by decide) (by decide) (by omega) (Nat.zero_le _)

/- ---- The claims ---- -/

theorem tiff_sides (ok : acceptable partW partH mostRarePixels = 1) : Sides partW partH mostRarePixels :=
  have ⟨_, w, _, h, area⟩ := (acceptable_iff _ _ _).mp ok
  ⟨w, h, area⟩

theorem memories : Memories where
  png _ ok := (png_good (accepted ok)).reads
  interlacedPng _ ok := (interlaced_png_good (accepted ok)).reads
  jpeg _ ok := (jpeg_good (accepted ok)).reads
  rareJpeg _ ok := (rare_jpeg_good (accepted ok)).reads
  webp _ ok := (webp_good (accepted ok)).reads
  gif _ ok := (gif_good (accepted ok)).reads
  bmp _ ok := (bmp_good (accepted ok)).reads
  apng _ ok := (apng_good (accepted ok)).reads
  tiffRows _ _ _ ok part deep decoder is := (tiff_rows_good (accepted ok) (tiff_sides part) deep decoder is).reads
  tiffWhole _ _ _ _ ok part deep decoder is := (tiff_whole_good (accepted ok) (tiff_sides part) deep decoder is).reads
  tiffJpeg _ ok := (tiff_jpeg_good (accepted ok)).reads
  pixels _ ok := (pixels_good (accepted ok)).reads
  gifMovie _ ok := (gif_movie_good (accepted ok)).reads
  webpMovie _ ok := (webp_movie_good (accepted ok)).reads
  apngMovie _ ok := (apng_movie_good (accepted ok)).reads
  pixelMovie _ ok := (pixel_movie_good (accepted ok)).reads
  gifPictures _ ok := (gif_pictures_good (accepted ok)).reads
  webpPictures _ ok := (webp_pictures_good (accepted ok)).reads
  apngPictures _ ok := (apng_pictures_good (accepted ok)).reads
  writeWebp _ _ _ _ _ result small := write_webp result small
  writePng _ _ _ _ _ result small := write_png result small
  writeJpeg _ _ _ width height result small := write_jpeg width height result small
  writePixels _ _ width height result := write_pixels width height result
  notAny := not_any

end Kotsubu.Proofs
