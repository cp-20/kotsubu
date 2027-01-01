import Claims

/- Proofs of the claims about sizes, and of what other files need for theirs. -/
namespace Kotsubu.Proofs
open Rules Claims Number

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

theorem acceptable_large_iff (w h pixels : Nat) : acceptableLarge w h pixels = 1 ↔
    1 ≤ w ∧ w ≤ 16384 ∧ 1 ≤ h ∧ h ≤ 16384 ∧ w * h ≤ pixels := by
  show ordered [(1, w), (w, 16384), (1, h), (h, 16384), (w * h, pixels)] = 1 ↔ _
  simp [ordered_iff]

theorem resizable_iff (w h outW outH orientation padX padY : Nat) :
    resizable w h outW outH orientation padX padY = 1 ↔
    1 ≤ outW ∧ outW ≤ w ∧ outW ≤ 8192 ∧ w ≤ 16384 ∧ w ≤ 8192 * outW ∧
    1 ≤ outH ∧ outH ≤ h ∧ outH ≤ 8192 ∧ h ≤ 16384 ∧ h ≤ 8192 * outH ∧
    1 ≤ orientation ∧ orientation ≤ 8 ∧ padX ≤ 7 ∧ padY ≤ 7 := by
  show ordered [(1, outW), (outW, w), (outW, 8192), (w, 16384), (w, 8192 * outW),
    (1, outH), (outH, h), (outH, 8192), (h, 16384), (h, 8192 * outH),
    (1, orientation), (orientation, 8), (0, padX), (padX, 7), (0, padY), (padY, 7)] = 1 ↔ _
  simp [ordered_iff]

theorem acceptable_pictures_iff (frames w h outW outH : Nat) (hw : 1 ≤ w) (hh : 1 ≤ h) (hx : 1 ≤ outW) (hy : 1 ≤ outH) :
    acceptablePictures frames w h outW outH = 1 ↔
    1 ≤ frames ∧ frames ≤ mostFrames ∧ frames * (w * h) ≤ mostPicturePixels ∧
    frames * (outW * outH) ≤ mostFrameResults := by
  show ordered [(1, frames), (frames, mostFrames), (frames, mostPicturePixels / (w * h)),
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

/- ---- The part that fills a box ---- -/

theorem part_is (w h x y : Nat) : partSide w h x y = if w * y ≤ h * x then w else max 1 ((2 * (h * x) + y) / (2 * y)) := by
  rw [← Nat.mul_assoc]
  rfl

/-- The rounded side of a part, for a quotient below the whole side -/
theorem part_near (a w y : Nat) (less : a < w * y) :
    max 1 ((2 * a + y) / (2 * y)) ≤ w ∧
    2 * a ≤ 2 * (max 1 ((2 * a + y) / (2 * y)) * y) + y ∧
    (max 1 ((2 * a + y) / (2 * y)) = 1 ∨ 2 * (max 1 ((2 * a + y) / (2 * y)) * y) ≤ 2 * a + y) := by
  have pos : 0 < y := Nat.pos_of_ne_zero fun zero => by rw [zero] at less; omega
  have some : 0 < w := Nat.pos_of_ne_zero fun zero => by rw [zero, Nat.zero_mul] at less; omega
  have low := Nat.div_mul_le_self (2 * a + y) (2 * y)
  have high := Nat.lt_mul_div_succ (2 * a + y) (show 0 < 2 * y by omega)
  have most : (2 * a + y) / (2 * y) < w + 1 := Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm y w]
    omega)
  generalize (2 * a + y) / (2 * y) = q at *
  rw [Nat.mul_left_comm] at low
  rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm y q] at high
  rcases Nat.eq_zero_or_pos q with zero | more
  · subst zero
    rw [Nat.max_eq_left (by omega), Nat.one_mul]
    omega
  · rw [Nat.max_eq_right more]
    omega

theorem part_le (w h x y : Nat) (hw : 1 ≤ w) : 1 ≤ partSide w h x y ∧ partSide w h x y ≤ w := by
  rw [part_is]
  split
  · omega
  · have := part_near (h * x) w y (by omega)
    omega

theorem part_fills (w h x y : Nat) (hy : 1 ≤ y) (wide : x ≤ w) (high : y ≤ h) : x ≤ partSide w h x y := by
  rw [part_is]
  split
  · exact wide
  · have ⟨_, near, _⟩ := part_near (h * x) w y (by omega)
    generalize max 1 _ = p at *
    refine Nat.le_of_not_lt fun less => ?_
    have a := Nat.mul_le_mul_right y (show p + 1 ≤ x from less)
    have b := Nat.mul_le_mul_right x high
    rw [Nat.add_mul, Nat.one_mul] at a
    rw [Nat.mul_comm y x] at b
    omega

/-- Two sides that have nearly the shape of a box lose nearly the same share of their length in it. -/
theorem part_close (p q x y : Nat) (hp : 1 ≤ p) (hq : 1 ≤ q) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (below : 2 * (q * x) ≤ 2 * (p * y) + y) (above : p = 1 ∨ 2 * (p * y) ≤ 2 * (q * x) + y) :
    min p x * q < min q y * p + max p q ∧ min q y * p < min p x * q + max p q := by
  have turned := Nat.mul_comm p q
  rcases Nat.lt_or_ge x p with wide | thin <;> rcases Nat.lt_or_ge y q with high | flat
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), Nat.mul_comm x q, Nat.mul_comm y p]
    omega
  · rw [Nat.min_eq_right (by omega), Nat.min_eq_left flat, Nat.mul_comm x q]
    have a := Nat.mul_le_mul_right y (show x + 1 ≤ p from wide)
    have b := Nat.mul_le_mul_right x flat
    rw [Nat.add_mul, Nat.one_mul] at a
    rw [Nat.mul_comm y x] at b
    omega
  · rw [Nat.min_eq_left thin, Nat.min_eq_right (by omega), Nat.mul_comm y p]
    have a := Nat.mul_le_mul_left p (show y ≤ q by omega)
    refine ⟨?_, by omega⟩
    rcases Nat.lt_or_ge p x with less | same
    · have b := Nat.mul_le_mul_left q (show p + 1 ≤ x from less)
      rw [Nat.mul_add, Nat.mul_one] at b
      omega
    · have : p = x := by omega
      subst this
      omega
  · rw [Nat.min_eq_left thin, Nat.min_eq_left flat]
    omega

theorem bounded_is (side bound : Nat) (pos : 1 ≤ bound) : bounded side bound = min side bound := by
  show (if bound ≤ 0 then side else if side ≤ bound then side else bound) = _
  split
  · omega
  · split <;> omega

/-- The result has nearly the shape of the part. -/
theorem part_proportions (w h x y : Nat) (hw : 1 ≤ w) (hh : 1 ≤ h) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    let p := partSide w h x y
    let q := partSide h w y x
    bounded p x * q < bounded q y * p + max p q ∧ bounded q y * p < bounded p x * q + max p q := by
  have one := part_le w h x y hw
  have two := part_le h w y x hh
  simp only [bounded_is _ _ hx, bounded_is _ _ hy]
  rcases Nat.lt_trichotomy (w * y) (h * x) with less | same | more
  · have whole : partSide w h x y = w := by rw [part_is, ite_eq_left (by omega)]
    have near := part_near (w * y) h x less
    have rest : partSide h w y x = max 1 ((2 * (w * y) + x) / (2 * x)) := by rw [part_is, ite_eq_right (by omega)]
    rw [← rest] at near
    rw [whole] at one ⊢
    have := part_close (partSide h w y x) w y x two.1 hw hy hx near.2.1 near.2.2
    rw [Nat.max_comm] at this
    exact ⟨this.2, this.1⟩
  · rw [show partSide w h x y = w by rw [part_is, ite_eq_left (by omega)], show partSide h w y x = h by rw [part_is, ite_eq_left (by omega)]]
    exact part_close w h x y hw hh hx hy (by omega) (.inr (by omega))
  · have whole : partSide h w y x = h := by rw [part_is, ite_eq_left (by omega)]
    have near := part_near (h * x) w y more
    have rest : partSide w h x y = max 1 ((2 * (h * x) + y) / (2 * y)) := by rw [part_is, ite_eq_right (by omega)]
    rw [← rest] at near
    rw [whole] at two ⊢
    exact part_close (partSide w h x y) h x y one.1 hh hx hy near.2.1 near.2.2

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
theorem own_sample (side out samples : Nat) (pos : 1 ≤ side) (some : 1 ≤ out)
    (least : (8 * out - 1) / side + 1 ≤ samples) : 8 * out ≤ side * samples := by
  have : 8 * out - 1 < side * samples :=
    Nat.lt_of_lt_of_le (Nat.lt_mul_div_succ _ pos) (Nat.mul_le_mul_left side least)
  omega

theorem enough (side out samples : Nat) (pos : 1 ≤ side) (some : 1 ≤ out)
    (least : (8 * out - 1) / side + 1 ≤ samples) (most : samples ≤ 8) :
    out ≤ reduced side samples ∧ reduced side samples ≤ side ∧ padding side samples ≤ 7 := by
  show out ≤ (side * samples + 7) / 8 ∧ (side * samples + 7) / 8 ≤ side ∧
    8 * ((side * samples + 7) / 8) - side * samples ≤ 7
  have : side * samples ≤ side * 8 := Nat.mul_le_mul_left side most
  have := own_sample side out samples pos some least
  omega

theorem least_most (side out : Nat) (some : 1 ≤ out) (smaller : out ≤ side) :
    (8 * out - 1) / side + 1 ≤ 8 := by
  have : (8 * out - 1) / side < 8 := Nat.div_lt_of_lt_mul (by omega)
  omega

theorem next_enough (least : Nat) (most : least ≤ 8) :
    least ≤ nextSamples least ∧ nextSamples least ≤ 8 := by
  show least ≤ (if least ≤ 1 then 1 else if least ≤ 2 then 2 else if least ≤ 4 then 4 else 8) ∧
    (if least ≤ 1 then 1 else if least ≤ 2 then 2 else if least ≤ 4 then 4 else 8) ≤ 8
  split <;> (try split) <;> (try split) <;> omega

theorem blocks_most (w h side : Nat) (hw : w ≤ 8192) (hh : h ≤ 8192) (area : w * h ≤ mostResult)
    (small : side ≤ 15) : (h + side) * (w + side) ≤ 6250000 := by
  have a := Nat.mul_le_mul hw small
  have b := Nat.mul_le_mul small hh
  have c := Nat.mul_le_mul small small
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm h w, Nat.mul_comm h side, Nat.mul_comm side w]
  simp only [mostResult] at area
  omega


/- ---- The claims ---- -/

theorem animations (frames pixels results : Nat) : acceptableFrames frames pixels results = 1 ↔
    1 ≤ frames ∧ frames ≤ 2000 ∧ pixels ≤ mostFramePixels ∧ results ≤ mostFrameResults := by
  show ordered [(1, frames), (frames, 2000), (pixels, mostFramePixels), (results, mostFrameResults)] = 1 ↔ _
  simp [ordered_iff]

theorem add_frame (sum canvas part most : Nat) :
    addFrame sum canvas part most = min (most + 1) (sum + min canvas (part + canvas / 16)) := by
  show (if most + 1 ≤ sum + (if canvas ≤ part + canvas / 16 then canvas else part + canvas / 16) then most + 1
    else sum + (if canvas ≤ part + canvas / 16 then canvas else part + canvas / 16)) = _
  repeat' split
  all_goals omega

/-- Once the sum is above the limit, it stays there. -/
theorem sums_from (canvas most : Nat) (parts : List Nat) : ∀ sum, sum ≤ most + 1 →
    parts.foldl (addFrame · canvas · most) sum =
      min (most + 1) (sum + (parts.map fun part => min canvas (part + canvas / 16)).sum) := by
  induction parts with
  | nil => intro sum small; simp; omega
  | cons part rest ih =>
    intro sum _
    show List.foldl (addFrame · canvas · most) (addFrame sum canvas part most) rest = _
    rw [add_frame, ih _ (Nat.min_le_left _ _), List.map_cons, List.sum_cons]
    omega

theorem sums (canvas most : Nat) (parts : List Nat) :
    parts.foldl (addFrame · canvas · most) 0 =
      min (most + 1) (parts.map fun part => min canvas (part + canvas / 16)).sum := by
  simpa using sums_from canvas most parts 0 (Nat.zero_le _)

theorem at_most_whole (canvas : Nat) (parts : List Nat) :
    (parts.map fun part => min canvas (part + canvas / 16)).sum ≤ parts.length * canvas := by
  induction parts with
  | nil => simp
  | cons part rest ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]
    omega

theorem whole (canvas most : Nat) (parts : List Nat) (few : parts.length * canvas ≤ most) :
    parts.foldl (addFrame · canvas · most) 0 ≤ most := by
  have := at_most_whole canvas parts
  rw [sums]
  omega

theorem avif (frames w h outW outH : Nat) (hw : 1 ≤ w) (hh : 1 ≤ h) (hx : 1 ≤ outW) (hy : 1 ≤ outH) :
    acceptablePictures frames w h outW outH = 1 ↔
    1 ≤ frames ∧ frames ≤ 2000 ∧ frames * (w * h) ≤ mostPicturePixels ∧ frames * (outW * outH) ≤ mostFrameResults :=
  acceptable_pictures_iff frames w h outW outH hw hh hx hy

theorem fits (r : Request) (hw : 1 ≤ r.w) (hh : 1 ≤ r.h) :
    1 ≤ r.outW ∧ r.outW ≤ r.cutW ∧ r.cutW ≤ r.w ∧ (1 ≤ r.x → r.outW ≤ r.x) ∧
    1 ≤ r.outH ∧ r.outH ≤ r.cutH ∧ r.cutH ≤ r.h ∧ (1 ≤ r.y → r.outH ≤ r.y) := by
  simp only [Request.outW, Request.outH, Request.cutW, Request.cutH]
  split
  · have one := part_le r.w r.h r.x r.y hw
    have two := part_le r.h r.w r.y r.x hh
    have a := bounded_le _ r.x one.1
    have b := bounded_le _ r.y two.1
    omega
  · have a := bounded_le r.w r.x hw
    have b := bounded_le r.h r.y hh
    have := fit_le r.w r.h _ _ a.1 b.1
    omega

theorem fills (r : Request) (cover : r.cover) (hx : 1 ≤ r.x) (hy : 1 ≤ r.y) (wide : r.x ≤ r.w) (high : r.y ≤ r.h) :
    r.outW = r.x ∧ r.outH = r.y := by
  have a := part_fills r.w r.h r.x r.y hy wide high
  have b := part_fills r.h r.w r.y r.x hx high wide
  simp only [Request.outW, Request.outH, Request.cutW, Request.cutH, cover, ite_true, bounded_is _ _ hx, bounded_is _ _ hy]
  omega

theorem part (r : Request) (cover : r.cover) :
    (r.cutH = r.h ∧ (r.cutW = r.w ∨ r.cutW = max 1 ((2 * (r.h * r.x) + r.y) / (2 * r.y)))) ∨
    (r.cutW = r.w ∧ r.cutH = max 1 ((2 * (r.w * r.y) + r.x) / (2 * r.x))) := by
  simp only [Request.cutW, Request.cutH, cover, ite_true, part_is]
  rcases Nat.lt_trichotomy (r.w * r.y) (r.h * r.x) with less | same | more
  · right
    exact ⟨ite_eq_left (by omega), ite_eq_right (by omega)⟩
  · left
    exact ⟨ite_eq_left (by omega), .inl (ite_eq_left (by omega))⟩
  · left
    exact ⟨ite_eq_left (by omega), .inr (ite_eq_right (by omega))⟩

/- The numbers in the rules are natural numbers. The parentheses keep simp from
   leaving these steps to the kernel, which would count up to large numbers. -/
theorem literal (n : Nat) : (@OfNat.ofNat Nat n ⟨num n⟩) = @OfNat.ofNat Nat n (instOfNatNat n) := (rfl)

theorem begins_is (side part place : Nat) : partBegins side part place = ((side - part) * place + 32768) / 65536 := by
  simp only [partBegins, literal]

theorem begins (side part place : Nat) (small : part ≤ side) (most : place ≤ 65536) :
    partBegins side part place + part ≤ side ∧ partBegins side part 0 = 0 ∧ partBegins side part 65536 = side - part := by
  simp only [begins_is]
  have := Nat.mul_le_mul_left (side - part) most
  omega

theorem proportions (r : Request) (all : r.cover = false) :
    (r.outW = bounded r.w r.x ∧ r.outH = max 1 (r.h * r.outW / r.w)) ∨
    (r.outH = bounded r.h r.y ∧ r.outW = max 1 (r.w * r.outH / r.h)) := by
  simp only [Request.outW, Request.outH, all, Bool.false_eq_true, ite_false]
  generalize bounded r.w r.x = x
  generalize bounded r.h r.y = y
  show ((if x * r.h ≤ y * r.w then x else max 1 (r.w * y / r.h)) = x ∧
      (if x * r.h ≤ y * r.w then max 1 (r.h * x / r.w) else y) =
        max 1 (r.h * (if x * r.h ≤ y * r.w then x else max 1 (r.w * y / r.h)) / r.w)) ∨
    ((if x * r.h ≤ y * r.w then max 1 (r.h * x / r.w) else y) = y ∧
      (if x * r.h ≤ y * r.w then x else max 1 (r.w * y / r.h)) =
        max 1 (r.w * (if x * r.h ≤ y * r.w then max 1 (r.h * x / r.w) else y) / r.h))
  split
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

theorem turned (r : Request) (hw : 1 ≤ r.w) (hh : 1 ≤ r.h) :
    let side : Request := ⟨r.bytes, r.h, r.w, r.y, r.x, r.cover⟩
    side.cutW = r.cutH ∧ side.cutH = r.cutW ∧ side.outW = r.outH ∧ side.outH = r.outW := by
  simp only [Request.outW, Request.outH, Request.cutW, Request.cutH]
  split
  · simp only [and_self]
  · exact ⟨trivial, trivial, fit_exchange r.w r.h _ _ hw hh (bounded_le r.w r.x hw).1 (bounded_le r.h r.y hh).1⟩

theorem resizes (r : Request) (pixels orientation : Nat) (ok : acceptableLarge r.w r.h pixels = 1)
    (wide : r.outW ≤ 8192 ∧ r.cutW ≤ 8192 * r.outW) (tall : r.outH ≤ 8192 ∧ r.cutH ≤ 8192 * r.outH) (low : 1 ≤ orientation) (high : orientation ≤ 8) :
    resizable r.cutW r.cutH r.outW r.outH orientation 0 0 = 1 := by
  rw [acceptable_large_iff] at ok
  have := fits r ok.1 ok.2.2.1
  rw [resizable_iff]
  omega

theorem samples_most (r : Request) (ok : acceptableLarge r.w r.h pixels = 1) :
    leastSamples r.cutW r.cutH r.outW r.outH ≤ 8 := by
  rw [acceptable_large_iff] at ok
  have fit := fits r ok.1 ok.2.2.1
  exact Nat.max_le.mpr ⟨least_most r.cutW r.outW (by omega) (by omega), least_most r.cutH r.outH (by omega) (by omega)⟩

theorem resizes_reduced (r : Request) (pixels orientation samples : Nat) (ok : acceptableLarge r.w r.h pixels = 1)
    (wide : r.outW ≤ 8192 ∧ r.cutW ≤ 8192 * r.outW) (tall : r.outH ≤ 8192 ∧ r.cutH ≤ 8192 * r.outH) (low : 1 ≤ orientation) (high : orientation ≤ 8) (least : leastSamples r.cutW r.cutH r.outW r.outH ≤ samples)
    (most : samples ≤ 8) :
    resizable (reduced r.cutW samples) (reduced r.cutH samples) r.outW r.outH orientation
      (padding r.cutW samples) (padding r.cutH samples) = 1 := by
  rw [acceptable_large_iff] at ok
  have fit := fits r ok.1 ok.2.2.1
  have both := Nat.max_le.mp least
  have across := enough r.cutW r.outW samples (by omega) (by omega) both.1 most
  have down := enough r.cutH r.outH samples (by omega) (by omega) both.2 most
  rw [resizable_iff]
  omega

theorem samples_own (r : Request) (pixels samples : Nat) (ok : acceptableLarge r.w r.h pixels = 1)
    (least : leastSamples r.cutW r.cutH r.outW r.outH ≤ samples) : 8 * r.outW ≤ r.cutW * samples ∧ 8 * r.outH ≤ r.cutH * samples := by
  rw [acceptable_large_iff] at ok
  have fit := fits r ok.1 ok.2.2.1
  have both := Nat.max_le.mp least
  exact ⟨own_sample r.cutW r.outW samples (by omega) (by omega) both.1, own_sample r.cutH r.outH samples (by omega) (by omega) both.2⟩

theorem transform (least : Nat) (most : least ≤ 8) :
    least ≤ nextSamples least ∧ nextSamples least ∈ [1, 2, 4, 8] := by
  refine ⟨(next_enough least most).1, ?_⟩
  show (if least ≤ 1 then 1 else if least ≤ 2 then 2 else if least ≤ 4 then 4 else 8) ∈ [1, 2, 4, 8]
  split <;> (try split) <;> (try split) <;> simp

theorem sizes : Sizes where
  pictures := acceptable_iff
  largePictures := acceptable_large_iff
  animations := animations
  sums := sums
  whole := whole
  avif := avif
  fits := fits
  fills := fills
  part r cover _ _ := part r cover
  begins := begins
  proportions r all _ _ := proportions r all
  turned := turned
  resizes := resizes
  resizesReduced := resizes_reduced
  transform r _ ok := transform _ (samples_most r ok)
  samples := samples_own

end Kotsubu.Proofs
