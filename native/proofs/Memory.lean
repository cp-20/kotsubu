import Exact

/- Proofs of the claims about memory -/
namespace Kotsubu.Proofs
open Rules Claims Number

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

/-- A conversion that follows a plan reaches at most as far as its sum. -/
theorem within_parts (before kept borrowed : Nat) (plan : List (Part Nat)) (h : Within kept borrowed plan) :
    before + kept + borrowed ≤ forParts before plan := by
  obtain ⟨earlier, part, later, rfl, a, b⟩ := h
  induction earlier generalizing before kept with
  | nil =>
    show _ ≤ max (before + part.kept + part.borrowed) _
    simp at a
    omega
  | cons first rest ih =>
    show _ ≤ max _ (forParts (before + first.kept) (rest ++ part :: later))
    simp only [List.map_cons, List.sum_cons] at a
    rcases Nat.le_total first.kept kept with some | none
    · have := ih (before + first.kept) (kept - first.kept) (by omega)
      omega
    · have := ih (before + first.kept) 0 (by omega)
      omega

theorem reading_works (plan : List (Part Nat)) (room : forParts start plan ≤ memory) : Enough plan := by
  intro kept borrowed size m h agrees ⟨_, full⟩
  have := (reading_reach h).1
  rcases agrees with ⟨none, plan⟩ | plan
  · have := within_parts start _ _ _ plan
    omega
  · have := within_parts start _ _ _ plan
    omega

/-- How many gaps there are between them -/
def gaps : Memory → Nat
  | [] => 0
  | b :: rest => (if b.gap = 0 then 0 else 1) + gaps rest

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

theorem writing_works (plan : Writer Nat) (some : smallest ≤ plan.largest) (room : forWriter plan ≤ memory) :
    EnoughToWrite plan := by
  intro left sum size m h blocks bytes all one ⟨small, full⟩
  have ⟨sums, few⟩ := writing_used h
  have := reach_gaps m (most := plan.largest) fun b h => by
    have := small b h
    omega
  have := Nat.mul_le_mul_right plan.largest (Nat.le_trans few blocks)
  have : plan.kept + plan.written + plan.blocks * plan.largest ≤ memory := room
  omega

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

/-- This is all that is needed of what the checks let through. -/
theorem accepted {r : Request} (ok : r.Accepted pixels) :
    Accepted r.bytes r.w r.h r.outW r.outH pixels mostResult := by
  have sides := (acceptable_iff _ _ _).mp ok.picture
  have a := bounded_le r.w r.x sides.1
  have b := bounded_le r.h r.y sides.2.2.1
  have fit := fits r sides.1 sides.2.2.1
  have same := fit_proportions r.w r.h _ _ sides.1 sides.2.2.1 a.1 b.1
  exact ⟨ok.file, ⟨sides.1, sides.2.1⟩, ⟨sides.2.2.1, sides.2.2.2.1⟩, sides.2.2.2.2, by omega, by omega, ok.result,
    same.1, same.2⟩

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
    forParts before (⟨kept, borrowed⟩ :: rest) ≤ most ↔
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
    forWriter (writeWebp outW outH bytes) ≤ memory := by
  simp only [writeWebp, forWriter, rawFile, pieces, frame, start, memory, profile, limits, literal, number] at *
  omega

theorem write_png_fits (result : outW * outH ≤ mostResult) (small : bytes ≤ rawFile outW outH) :
    forWriter (writePng outW outH bytes) ≤ memory := by
  simp only [writePng, forWriter, rawFile, pieces, deflater, frame, start, memory, profile, limits, literal,
    number] at *
  omega

theorem write_jpeg_fits (width : 1 ≤ outW ∧ outW ≤ 8192) (height : 1 ≤ outH ∧ outH ≤ 8192)
    (result : outW * outH ≤ mostResult) (ok : unit = 8 ∨ unit = 16) (small : bytes ≤ mostJpeg) :
    forWriter (writeJpeg outW outH unit bytes) ≤ memory := by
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
  simp only [writeJpeg, forWriter, pieces, frame, start, memory, profile, limits, literal, maximum, number,
    Nat.mul_assoc] at *
  rw [Nat.mul_add]
  generalize max (coefficientRow outW unit + 16) 65572 = most at *
  omega
end

/- ---- The claims ---- -/

theorem memories : Memories where
  png _ ok := reading_works _ (png_fits (accepted ok))
  jpeg _ ok := reading_works _ (jpeg_fits (accepted ok))
  rareJpeg _ ok := reading_works _ (rare_jpeg_fits (accepted ok))
  webp _ ok := reading_works _ (webp_fits (accepted ok))
  webpFrame _ ok := reading_works _ (webp_frame_fits (accepted ok))
  gif _ ok := reading_works _ (gif_fits (accepted ok))
  tiff _ _ _ ok w h area := reading_works _ (tiff_fits (accepted ok) ⟨w, h, area⟩)
  pixels _ ok := reading_works _ (pixels_fit (accepted ok))
  gifMovie _ ok := reading_works _ (gif_movie_fits (accepted ok))
  webpMovie _ ok := reading_works _ (webp_movie_fits (accepted ok))
  pixelMovie _ ok := reading_works _ (pixel_movie_fits (accepted ok))
  gifPictures _ ok := reading_works _ (gif_pictures_fit (accepted ok))
  webpPictures _ ok := reading_works _ (webp_pictures_fit (accepted ok))
  writeWebp _ _ _ result small := writing_works _ (show 2064 ≤ 262144 + 100 + 300 by decide) (write_webp_fits result small)
  writePng _ _ _ result small := writing_works _ (show 2064 ≤ 350300 by decide) (write_png_fits result small)
  writeJpeg _ _ _ _ width height result ok small :=
    writing_works _ (Nat.le_trans (by decide) (Nat.le_max_right _ _)) (write_jpeg_fits width height result ok small)

end Kotsubu.Proofs
