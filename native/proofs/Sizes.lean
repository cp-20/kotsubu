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

theorem resizable_iff (w h outW outH orientation padX padY : Nat) :
    resizable w h outW outH orientation padX padY = 1 ↔
    1 ≤ outW ∧ outW ≤ w ∧ w ≤ 8192 ∧ 1 ≤ outH ∧ outH ≤ h ∧ h ≤ 8192 ∧
    1 ≤ orientation ∧ orientation ≤ 8 ∧ padX ≤ 7 ∧ padY ≤ 7 := by
  show ordered [(1, outW), (outW, w), (w, 8192), (1, outH), (outH, h), (h, 8192),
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
    1 ≤ r.outW ∧ r.outW ≤ r.w ∧ (1 ≤ r.x → r.outW ≤ r.x) ∧
    1 ≤ r.outH ∧ r.outH ≤ r.h ∧ (1 ≤ r.y → r.outH ≤ r.y) := by
  have a := bounded_le r.w r.x hw
  have b := bounded_le r.h r.y hh
  have := fit_le r.w r.h _ _ a.1 b.1
  simp only [Request.outW, Request.outH]
  omega

theorem proportions (r : Request) :
    (r.outW = bounded r.w r.x ∧ r.outH = max 1 (r.h * r.outW / r.w)) ∨
    (r.outH = bounded r.h r.y ∧ r.outW = max 1 (r.w * r.outH / r.h)) := by
  simp only [Request.outW, Request.outH]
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
    let side : Request := ⟨r.bytes, r.h, r.w, r.y, r.x⟩
    side.outW = r.outH ∧ side.outH = r.outW :=
  fit_exchange r.w r.h _ _ hw hh (bounded_le r.w r.x hw).1 (bounded_le r.h r.y hh).1

theorem resizes (r : Request) (pixels orientation : Nat) (ok : acceptable r.w r.h pixels = 1)
    (low : 1 ≤ orientation) (high : orientation ≤ 8) :
    resizable r.w r.h r.outW r.outH orientation 0 0 = 1 := by
  rw [acceptable_iff] at ok
  have := fits r ok.1 ok.2.2.1
  rw [resizable_iff]
  omega

theorem samples_most (r : Request) (ok : acceptable r.w r.h pixels = 1) :
    leastSamples r.w r.h r.outW r.outH ≤ 8 := by
  rw [acceptable_iff] at ok
  have fit := fits r ok.1 ok.2.2.1
  exact Nat.max_le.mpr ⟨least_most r.w r.outW (by omega) (by omega), least_most r.h r.outH (by omega) (by omega)⟩

theorem resizes_reduced (r : Request) (pixels orientation samples : Nat) (ok : acceptable r.w r.h pixels = 1)
    (low : 1 ≤ orientation) (high : orientation ≤ 8) (least : leastSamples r.w r.h r.outW r.outH ≤ samples)
    (most : samples ≤ 8) :
    resizable (reduced r.w samples) (reduced r.h samples) r.outW r.outH orientation
      (padding r.w samples) (padding r.h samples) = 1 := by
  rw [acceptable_iff] at ok
  have fit := fits r ok.1 ok.2.2.1
  have both := Nat.max_le.mp least
  have across := enough r.w r.outW samples (by omega) (by omega) both.1 most
  have down := enough r.h r.outH samples (by omega) (by omega) both.2 most
  rw [resizable_iff]
  omega

theorem samples_own (r : Request) (pixels samples : Nat) (ok : acceptable r.w r.h pixels = 1)
    (least : leastSamples r.w r.h r.outW r.outH ≤ samples) : 8 * r.outW ≤ r.w * samples ∧ 8 * r.outH ≤ r.h * samples := by
  rw [acceptable_iff] at ok
  have fit := fits r ok.1 ok.2.2.1
  have both := Nat.max_le.mp least
  exact ⟨own_sample r.w r.outW samples (by omega) (by omega) both.1, own_sample r.h r.outH samples (by omega) (by omega) both.2⟩

theorem transform (least : Nat) (most : least ≤ 8) :
    least ≤ nextSamples least ∧ nextSamples least ∈ [1, 2, 4, 8] := by
  refine ⟨(next_enough least most).1, ?_⟩
  show (if least ≤ 1 then 1 else if least ≤ 2 then 2 else if least ≤ 4 then 4 else 8) ∈ [1, 2, 4, 8]
  split <;> (try split) <;> (try split) <;> simp

theorem sizes : Sizes where
  pictures := acceptable_iff
  animations := animations
  sums := sums
  whole := whole
  avif := avif
  fits := fits
  proportions r _ _ := proportions r
  turned := turned
  resizes := resizes
  resizesReduced := resizes_reduced
  transform r _ ok := transform _ (samples_most r ok)
  samples := samples_own

end Kotsubu.Proofs
