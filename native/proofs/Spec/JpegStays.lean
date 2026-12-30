import Spec.JpegChecked

/-! # A yes of `square_stays()` means that a square with samples behind white and black is right

JpegChecked.lean has the calculation of the check with whole numbers. Here is what follows from a yes: some values that look the same as
those of the decoder keep both rules (`yes_is_right`). The numbers of the check aren't exact, and this adds up all of their errors. -/

namespace Kotsubu.Spec.JpegWritten

open JpegPushed JpegLimits JpegSquares

/-- The tables of the check: only for brightness -/
def checkOfQuality (quality : Nat) : Check :=
  { scale := fun k => (524288 / larger k + 1 / 2).floor
    eight := fun k => 8 * (jpegSteps quality false)[k]!
    half := fun k => if k = 0 then 0 else 2 * (20 * (standardSteps quality false)[k]!).floor / 5
    rest := (256 * 64 * rest quality ^ 2).floor
    mean := (128 * (allowance quality - 52 / 100 - 1 / 2 - 3 / 10 / 8)).floor }

/- ---- Whole numbers ---- -/

theorem saturated_same {x : Int} (h : x.natAbs ≤ 32767) : saturated x = x := by unfold saturated; omega

theorem wrapped_same {x : Int} (h : x.natAbs ≤ 32767) : wrapped x = x := by unfold wrapped; omega

/-- If a number doesn't fit in 16 bits, the wave loses too much anyway. -/
theorem lost_saturated (c : Check) (wave k : Nat) (x : Int) (small : c.half k ≤ 2048) :
    c.lost wave (saturated x).natAbs k = c.lost wave x.natAbs k := by unfold Check.lost saturated; omega

theorem lost_saturated_twice (c : Check) (wave k : Nat) (x part : Int) (small : c.half k ≤ 2048) (less : part.natAbs ≤ 8000) :
    c.lost wave (saturated (saturated x - part)).natAbs k = c.lost wave (x - part).natAbs k := by unfold Check.lost saturated; omega

theorem lost_more (c : Check) (wave k : Nat) {a b : Nat} (h : a ≤ b) : c.lost wave a k ≤ c.lost wave b k := by unfold Check.lost; omega

theorem lost_positive (c : Check) (wave off k : Nat) : 0 ≤ c.lost wave off k := by unfold Check.lost; omega

theorem size_whole (x : Int) : size (x : Rat) = (x.natAbs : Nat) := by
  unfold size
  have positive : (0 : Rat) ≤ (x.natAbs : Nat) := Rat.natCast_nonneg
  rcases Int.natAbs_eq x with h | h
  · have h : (x : Rat) = (x.natAbs : Nat) := (congrArg (fun x : Int => (x : Rat)) h).trans (Rat.intCast_natCast _)
    grind
  · have h : (x : Rat) = -(x.natAbs : Nat) := (congrArg (fun x : Int => (x : Rat)) h).trans (by rw [Rat.intCast_neg, Rat.intCast_natCast])
    grind

theorem cast_max (a b : Int) : ((max a b : Int) : Rat) = max (a : Rat) b := by
  rcases Int.le_total a b with h | h
  · rw [Int.max_eq_right h]; have := cast_le h; grind
  · rw [Int.max_eq_left h]; have := cast_le h; grind

theorem cast_min (a b : Int) : ((min a b : Int) : Rat) = min (a : Rat) b := by
  rcases Int.le_total a b with h | h
  · rw [Int.min_eq_left h]; have := cast_le h; grind
  · rw [Int.min_eq_right h]; have := cast_le h; grind

/-- What the check counts is 16 times what the definition says, up to the most that it counts for a wave. -/
theorem lost_is (c : Check) (wave x : Int) (k : Nat) :
    (c.lost wave.natAbs x.natAbs k : Rat) / 16 = min (beyond (c.half k / 16) (wave / 16) (x / 16)) largest := by
  unfold Check.lost beyond largest
  rw [cast_min, cast_max, Rat.intCast_sub, cast_min, Rat.intCast_natCast, Rat.intCast_natCast, ← size_whole, ← size_whole,
    show ((4095 : Int) : Rat) = 4095 from rfl, show ((0 : Int) : Rat) = 0 from rfl]
  have a : size ((x : Rat) / 16) = size x / 16 := by unfold size; grind
  have b : size ((wave : Rat) / 16) = size wave / 16 := by unfold size; grind
  rw [a, b]
  grind

/- ---- Waves ---- -/

theorem halves_near (quality : Nat) {k : Nat} (h : k < 64) :
    0 ≤ (checkOfQuality quality).half k ∧ (checkOfQuality quality).half k ≤ 2040 ∧ ((checkOfQuality quality).half k : Rat) / 16 ≤ halfStep quality false k ∧
    0 ≤ halfStep quality false k ∧ halfStep quality false k ≤ 255 / 2 := by
  have standard : 1 ≤ (standardSteps quality false)[k]! ∧ (standardSteps quality false)[k]! ≤ 255 := by
    rw [standardAt_eq quality false k h]; unfold standardAt; grind
  show 0 ≤ (if k = 0 then 0 else 2 * (20 * (standardSteps quality false)[k]!).floor / 5 : Int) ∧ (if k = 0 then 0 else 2 * (20 * (standardSteps quality false)[k]!).floor / 5 : Int) ≤ 2040 ∧
    ((if k = 0 then 0 else 2 * (20 * (standardSteps quality false)[k]!).floor / 5 : Int) : Rat) / 16 ≤ _ ∧ _
  unfold halfStep
  by_cases zero : k = 0
  · simp only [zero, ite_true]
    refine ⟨by omega, by omega, ?_, ?_, ?_⟩ <;> (try rw [show ((0 : Int) : Rat) = 0 from rfl]) <;> grind
  · simp only [zero, ite_false]
    generalize (standardSteps quality false)[k]! = s at *
    have near := floor_near (20 * s)
    have low : 20 ≤ (20 * s).floor := Rat.le_floor_iff.mpr (by rw [show ((20 : Int) : Rat) = 20 from rfl]; grind)
    have high : (20 * s).floor ≤ 5100 := by
      have : (20 * s).floor < 5101 := Rat.floor_lt_iff.mpr (by rw [show ((5101 : Int) : Rat) = 5101 from rfl]; grind)
      omega
    have down := cast_le (show 5 * (2 * (20 * s).floor / 5) ≤ 2 * (20 * s).floor by omega)
    rw [Rat.intCast_mul, Rat.intCast_mul, show ((5 : Int) : Rat) = 5 from rfl, show ((2 : Int) : Rat) = 2 from rfl] at down
    refine ⟨by omega, by omega, by grind, by grind, by grind⟩

/-- 16 times a wave, from its strength -/
theorem wave_near (quality : Nat) (strength : Nat → Int) {k : Nat} (h : k < 64) (range : size (strength k) ≤ 32768) :
    size ((((checkOfQuality quality).wave strength k : Int) : Rat) / 16 - strength k / larger k) ≤ 1 / 32 + size (strength k) / 1048576 := by
  obtain ⟨large, _⟩ := larger_near k (List.mem_range.mpr h)
  have whole := floor_near (524288 / larger k + 1 / 2)
  have scales : 0 ≤ (524288 / larger k + 1 / 2).floor ∧ (524288 / larger k + 1 / 2).floor ≤ 32767 := by
    have positive : 0 < larger k := by grind
    have high : 524288 / larger k ≤ 30000 := by rw [div_le positive]; grind
    have low : 0 ≤ 524288 / larger k := by rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) (inverse_positive positive)
    refine ⟨Rat.le_floor_iff.mpr (by rw [show ((0 : Int) : Rat) = 0 from rfl]; grind), ?_⟩
    have : (((524288 / larger k + 1 / 2).floor : Int) : Rat) ≤ ((32767 : Int) : Rat) := by rw [show ((32767 : Int) : Rat) = 32767 from rfl]; grind
    exact Rat.intCast_le_intCast.mp this
  have bounds : -32768 ≤ strength k ∧ strength k ≤ 32768 := by
    rw [size_le] at range
    have a : (strength k : Rat) ≤ ((32768 : Int) : Rat) := by rw [show ((32768 : Int) : Rat) = 32768 from rfl]; exact range.1
    have b : ((-32768 : Int) : Rat) ≤ strength k := by rw [show ((-32768 : Int) : Rat) = -32768 from rfl]; grind
    exact ⟨Rat.intCast_le_intCast.mp b, Rat.intCast_le_intCast.mp a⟩
  have near := times_near bounds.1 bounds.2 scales.1 (by omega) (.inr scales.2)
  show size (((times (strength k) (524288 / larger k + 1 / 2).floor : Int) : Rat) / 16 - _) ≤ _
  generalize times (strength k) (524288 / larger k + 1 / 2).floor = t at *
  generalize hx : (((524288 / larger k + 1 / 2).floor : Int) : Rat) - 524288 / larger k = x at *
  have scale : (((524288 / larger k + 1 / 2).floor : Int) : Rat) = 524288 / larger k + x := by grind
  rw [scale] at near
  have product : size ((strength k : Rat) * x) ≤ size (strength k : Rat) / 2 := by
    have hx : x ≤ 1 / 2 ∧ -x ≤ 1 / 2 := by grind
    generalize (strength k : Rat) = s at *
    rcases (Rat.le_total : 0 ≤ s ∨ s ≤ 0) with sign | sign
    · have a := Rat.mul_nonneg sign (show 0 ≤ 1 / 2 - x by grind)
      have b := Rat.mul_nonneg sign (show 0 ≤ 1 / 2 + x by grind)
      rw [size_le, show size s = s by unfold size; grind]
      grind
    · have a := Rat.mul_nonneg (show 0 ≤ -s by grind) (show 0 ≤ 1 / 2 - x by grind)
      have b := Rat.mul_nonneg (show 0 ≤ -s by grind) (show 0 ≤ 1 / 2 + x by grind)
      rw [size_le, show size s = -s by unfold size; grind]
      grind
  rw [show (strength k : Rat) * (524288 / larger k + x) / 32768 = 16 * (strength k / larger k) + strength k * x / 32768 by grind] at near
  unfold size at near product ⊢
  grind

/-- The error of a wave counts twice only below half a step, where it's small. -/
theorem beyond_wave {half less exact near target other apart : Rat} (h : less ≤ half) (most : half ≤ 255 / 2)
    (close : size (near - exact) ≤ 1 / 32 + size exact / 28300) (any : size (near - exact) ≤ 1 / 16) (off : size (target - other) ≤ apart) :
    beyond half exact (target - exact) ≤ beyond less near (other - near) + 716 / 10000 + apart := by
  have way : size (target - exact) ≤ size (other - near) + size (near - exact) + apart := by unfold size at *; grind
  have longer : size near ≤ size exact + size (near - exact) := by unfold size; grind
  have some : 0 ≤ size (other - near) := by unfold size; grind
  have some' : 0 ≤ apart := Rat.le_trans (by unfold size; grind) off
  unfold beyond
  generalize size (target - exact) = a at *
  generalize size (other - near) = b at *
  generalize size (near - exact) = c at *
  generalize size near = d at *
  generalize size exact = e at *
  rcases (Rat.le_total : half ≤ e ∨ e ≤ half) with above | below
  · have : min e half = half := by grind
    rw [this]
    grind
  · have : min e half = e := by grind
    rw [this]
    grind

/-- What is behind white and black, as waves -/
theorem behind_small {values : Nat → Rat} (each : ∀ i, i < 64 → distance (values i) 0 ≤ 15) {k : Nat} (h : k < 64) : size (waveOf values k) ≤ 121 := by
  have all := waves_within (more := 151 / 10) each (by grind)
  have one := part_le (waves := List.range 64) (fun k => waveOf values k ^ 2) (fun k => square_positive _) (List.mem_range.mpr h)
  unfold Within at all
  rw [List.length_range, show ((64 : Nat) : Rat) = 64 from rfl] at all
  have most := Rat.le_trans one all
  have product (x : Rat) (h : x ^ 2 ≤ 64 * (151 / 10) ^ 2) : x ≤ 121 := by
    rcases (Rat.le_total : x ≤ 121 ∨ 121 ≤ x) with less | more
    · exact less
    · have := squared_le (a := 121) (b := x) (by grind) more
      grind
  rw [size_le]
  exact ⟨product _ most, product _ (by grind)⟩

/- ---- Errors of all waves together ---- -/

/-- By how much the check can be off for a wave: the transform of the samples counts twice, that of what is behind white and black comes
    from 8 times its values, and the rest are products with 16 bits. -/
def off (k : Nat) : Rat := 2 * precise k + 716 / 10000 + (precise k / 8 + 1 / 2 / larger k + 356 / 10000)

theorem off_within : Within (List.range 64) off (45 / 100) := by unfold Within; decide +kernel

theorem off_first : precise 0 + 1 / 16 + (precise 0 / 8 + 1 / 2 / larger 0 + 356 / 10000) ≤ 3 / 10 := by decide +kernel

/-- The sum of the squares, as a root of their mean -/
theorem sum_within {quality : Nat} {lost : Nat → Int} (h : ((List.range 64).map fun k => lost k * lost k).sum ≤ (checkOfQuality quality).rest) :
    Within (List.range 64) (fun k => (lost k : Rat) / 16) (rest quality) := by
  have h := Rat.le_trans (cast_le h) (floor_near _).1
  rw [sum_cast, List.map_map] at h
  have same : total ((List.range 64).map fun k => ((lost k : Rat) / 16) ^ 2) = 1 / 256 * total ((List.range 64).map ((fun n : Int => (n : Rat)) ∘ fun k => lost k * lost k)) := by
    rw [← total_mul]
    exact congrArg total (List.map_congr_left fun k _ => by simp only [Function.comp]; rw [Rat.intCast_mul]; grind)
  unfold Within
  rw [same, List.length_range, show ((64 : Nat) : Rat) = 64 from rfl]
  grind

/- ---- From waves back to values ---- -/

theorem patterns_near : ∀ i ∈ List.range 8, total ((List.range 8).map fun k => size (((patterns[k]![i]! : Int) : Rat) / 32768 - wave k (2 * i + 1))) ≤ 1 / 16384 ∧
    total ((List.range 8).map fun k => size (wave k (2 * i + 1))) ≤ 265 / 100 := by decide +kernel

theorem size_total (list : List Nat) (f : Nat → Rat) : size (total (list.map f)) ≤ total (list.map fun k => size (f k)) := by
  have above := total_le list f (fun k => size (f k)) fun k _ => by unfold size; grind
  have below := total_le list (fun k => -1 * f k) (fun k => size (f k)) fun k _ => by unfold size; grind
  rw [total_mul] at below
  rw [size_le]
  grind

theorem size_times (a b : Rat) : size (a * b) = size a * size b := by
  rcases (Rat.le_total : 0 ≤ a ∨ a ≤ 0) with ha | ha <;> rcases (Rat.le_total : 0 ≤ b ∨ b ≤ 0) with hb | hb
  · have := Rat.mul_nonneg ha hb
    rw [show size a = a by unfold size; grind, show size b = b by unfold size; grind]; unfold size; grind
  · have := Rat.mul_nonneg ha (show 0 ≤ -b by grind)
    rw [show size a = a by unfold size; grind, show size b = -b by unfold size; grind]; unfold size; grind
  · have := Rat.mul_nonneg (show 0 ≤ -a by grind) hb
    rw [show size a = -a by unfold size; grind, show size b = b by unfold size; grind]; unfold size; grind
  · have := Rat.mul_nonneg (show 0 ≤ -a by grind) (show 0 ≤ -b by grind)
    rw [show size a = -a by unfold size; grind, show size b = -b by unfold size; grind]; unfold size; grind

/-- If each number is off by at most so much, the sum of the waves is off by at most 2.65 times that. -/
theorem sum_near {x y : Nat → Rat} {most : Rat} {i : Nat} (hi : i < 8) (near : ∀ k, k < 8 → size (x k - y k) ≤ most) (positive : 0 ≤ most) :
    size (total ((List.range 8).map fun k => x k * wave k (2 * i + 1)) - total ((List.range 8).map fun k => y k * wave k (2 * i + 1))) ≤ 265 / 100 * most := by
  have one : total ((List.range 8).map fun k => x k * wave k (2 * i + 1)) - total ((List.range 8).map fun k => y k * wave k (2 * i + 1)) =
      total ((List.range 8).map fun k => (x k - y k) * wave k (2 * i + 1)) := by
    have := total_add (List.range 8) (fun k => (x k - y k) * wave k (2 * i + 1)) (fun k => y k * wave k (2 * i + 1))
    rw [show (fun k => (x k - y k) * wave k (2 * i + 1) + y k * wave k (2 * i + 1)) = fun k => x k * wave k (2 * i + 1) from funext fun k => by grind] at this
    grind
  rw [one]
  refine Rat.le_trans (size_total _ _) ?_
  have each := total_le (List.range 8) (fun k => size ((x k - y k) * wave k (2 * i + 1))) (fun k => most * size (wave k (2 * i + 1))) fun k hk => by
    rw [size_times]
    exact Rat.mul_le_mul_of_nonneg_right (near k (List.mem_range.mp hk)) (by unfold size; grind)
  rw [total_mul] at each
  have := Rat.mul_le_mul_of_nonneg_left (patterns_near i (List.mem_range.mpr hi)).2 positive
  grind

/-- Before it's cut to 16 bits, the sum is at most 1.5 off. -/
theorem back_near {x : Nat → Int} {i : Nat} (hi : i < 8) (small : ∀ k, k < 8 → size (x k) ≤ 16384) :
    ∃ sum : Int, back x i = saturated sum ∧ size (sum - total ((List.range 8).map fun k => (x k : Rat) * wave k (2 * i + 1))) ≤ 3 / 2 := by
  refine ⟨_, rfl, ?_⟩
  generalize hs : ((List.range 8).map fun k => patterns[k]![i]! * x k).sum = s
  have cast := congrArg (fun n : Int => (n : Rat)) hs
  simp only [sum_cast, List.map_map] at cast
  have rounded : ((32768 : Int) * ((s + 16384) >>> 15 : Int) ≤ s + (16384 : Int)) ∧ s + (16384 : Int) ≤ (32768 : Int) * ((s + 16384) >>> 15 : Int) + (32768 : Int) := by
    rw [show (s + 16384) >>> 15 = (s + 16384) / 32768 by rw [Int.shiftRight_eq_div_pow]; rfl]
    omega
  generalize (s + 16384) >>> 15 = r at *
  have low := cast_le rounded.1
  have high := cast_le rounded.2
  simp only [Rat.intCast_mul, Rat.intCast_add] at low high
  rw [show ((32768 : Int) : Rat) = 32768 from rfl, show ((16384 : Int) : Rat) = 16384 from rfl] at low high
  have apart : size (1 / 32768 * (s : Rat) - total ((List.range 8).map fun k => (x k : Rat) * wave k (2 * i + 1))) ≤ 1 := by
    have e : 1 / 32768 * (s : Rat) - total ((List.range 8).map fun k => (x k : Rat) * wave k (2 * i + 1)) =
        total ((List.range 8).map fun k => (x k : Rat) * (((patterns[k]![i]! : Int) : Rat) / 32768 - wave k (2 * i + 1))) := by
      rw [← cast, ← total_mul]
      have := total_add (List.range 8) (fun k => (x k : Rat) * (((patterns[k]![i]! : Int) : Rat) / 32768 - wave k (2 * i + 1))) (fun k => (x k : Rat) * wave k (2 * i + 1))
      rw [show (fun k => (x k : Rat) * (((patterns[k]![i]! : Int) : Rat) / 32768 - wave k (2 * i + 1)) + (x k : Rat) * wave k (2 * i + 1)) =
        fun k => 1 / 32768 * ((fun n : Int => (n : Rat)) ∘ fun k => patterns[k]![i]! * x k) k from funext fun k => by simp only [Function.comp]; rw [Rat.intCast_mul]; grind] at this
      grind
    rw [e]
    refine Rat.le_trans (size_total _ _) ?_
    have each := total_le (List.range 8) (fun k => size ((x k : Rat) * (((patterns[k]![i]! : Int) : Rat) / 32768 - wave k (2 * i + 1))))
      (fun k => 16384 * size (((patterns[k]![i]! : Int) : Rat) / 32768 - wave k (2 * i + 1))) fun k hk => by
        rw [size_times]
        exact Rat.mul_le_mul_of_nonneg_right (small k (List.mem_range.mp hk)) (by unfold size; grind)
    rw [total_mul] at each
    have := (patterns_near i (List.mem_range.mpr hi)).1
    grind
  unfold size at *
  grind

/-- Values from their waves, in two directions -/
theorem values_twice (f : Nat → Rat) {n : Nat} (hn : n < 64) :
    valuesOf f n = total ((List.range 8).map fun v => total ((List.range 8).map fun u => f (8 * v + u) * wave u (2 * (n % 8) + 1)) * wave v (2 * (n / 8) + 1)) := by
  unfold valuesOf
  rw [show List.range 64 = List.range (8 * 8) from rfl, total_groups]
  refine congrArg total (List.map_congr_left fun v hv => ?_)
  have hv := List.mem_range.mp hv
  rw [Rat.mul_comm, ← total_mul]
  refine congrArg total (List.map_congr_left fun u hu => ?_)
  have hu := List.mem_range.mp hu
  rw [pattern_eq (by omega) hn, show v * 8 + u = 8 * v + u by omega, show (8 * v + u) % 8 = u by omega, show (8 * v + u) / 8 = v by omega]
  grind

/-- 8 times the waves of a file, back to 8 times its values: what is behind white and black is known up to 0.73. -/
theorem behind_right {waves first : Nat → Int} {n : Nat} (hn : n < 64) (small : ∀ k, k < 64 → size (waves k) ≤ 16384)
    (is : ∀ x v, x < 8 → v < 8 → first (8 * x + v) = back (fun u => waves (8 * v + u)) x) (few : ∀ k, k < 64 → (first k).natAbs ≤ 16383) :
    let b := behindOf (back (fun v => first (8 * (n % 8) + v)) (n / 8))
    let value := valuesOf (fun k => (waves k : Rat) / 8) n
    (b = 0 ∨ 0 < b ∧ 12676 / 100 + (b : Rat) / 8 ≤ value ∨ b < 0 ∧ value ≤ (b : Rat) / 8 - 12776 / 100) ∧ b.natAbs ≤ 120 := by
  intro b value
  have down (v) (hv : v < 8) : size ((first (8 * (n % 8) + v) : Rat) - total ((List.range 8).map fun u => (waves (8 * v + u) : Rat) * wave u (2 * (n % 8) + 1))) ≤ 3 / 2 := by
    obtain ⟨sum, eq, near⟩ := back_near (x := fun u => waves (8 * v + u)) (i := n % 8) (by omega) fun u hu => small _ (by omega)
    have inside := few (8 * (n % 8) + v) (by omega)
    rw [is _ _ (by omega) hv, eq] at inside ⊢
    have : saturated sum = sum := by unfold saturated at *; omega
    rw [this]
    exact near
  obtain ⟨sum, eq, near⟩ := back_near (x := fun v => first (8 * (n % 8) + v)) (i := n / 8) (by omega) fun v hv => by
    have := few (8 * (n % 8) + v) (by omega)
    rw [size_whole]
    have := Rat.natCast_le_natCast.mpr this
    rw [show ((16383 : Nat) : Rat) = 16383 from rfl] at this
    grind
  have both := sum_near (x := fun v => (first (8 * (n % 8) + v) : Rat)) (y := fun v => total ((List.range 8).map fun u => (waves (8 * v + u) : Rat) * wave u (2 * (n % 8) + 1)))
    (i := n / 8) (by omega) down (by grind)
  have is8 : 8 * value = total ((List.range 8).map fun v => total ((List.range 8).map fun u => (waves (8 * v + u) : Rat) * wave u (2 * (n % 8) + 1)) * wave v (2 * (n / 8) + 1)) := by
    show 8 * valuesOf _ n = _
    rw [values_twice _ hn, ← total_mul]
    refine congrArg total (List.map_congr_left fun v _ => ?_)
    rw [show (fun u => (waves (8 * v + u) : Rat) / 8 * wave u (2 * (n % 8) + 1)) = fun u => 1 / 8 * ((waves (8 * v + u) : Rat) * wave u (2 * (n % 8) + 1)) from
      funext fun u => by grind, total_mul]
    grind
  rw [← is8] at both
  have near : size ((sum : Rat) - 8 * value) ≤ 5475 / 1000 := by unfold size at *; grind
  have bound : b = behindOf (saturated sum) := by show behindOf _ = _; rw [eq]
  refine ⟨?_, by rw [bound]; unfold behindOf; omega⟩
  have three : b = 0 ∨ 0 < b ∧ b + 1020 ≤ sum ∨ b < 0 ∧ sum ≤ b - 1028 := by rw [bound]; unfold behindOf saturated; omega
  rw [size_le] at near
  rcases three with zero | ⟨sign, h⟩ | ⟨sign, h⟩
  · exact .inl zero
  · refine .inr (.inl ⟨sign, ?_⟩)
    have h := cast_le h
    rw [Rat.intCast_add, show ((1020 : Int) : Rat) = 1020 from rfl] at h
    grind
  · refine .inr (.inr ⟨sign, ?_⟩)
    have h := cast_le h
    rw [Rat.intCast_sub, show ((1028 : Int) : Rat) = 1028 from rfl] at h
    grind

theorem within_same {α : Type} {list : List α} {f g : α → Rat} {most : Rat} (h : Within list f most) (same : ∀ k ∈ list, f k = g k) : Within list g most := by
  unfold Within at *
  rwa [List.map_congr_left fun k hk => show f k ^ 2 = g k ^ 2 by rw [same k hk]] at h

/- ---- What the check says ---- -/

/-- What the file has for the levels of a square, and which of them are left out -/
def levelIn (level kept : Nat → Int) (k : Nat) : Int := if k = 0 ∨ staysIn kept (position k) then level k else 0

/-- What z3 proves for square_stays(), if it gets these numbers and says yes. `first` and `parts` are numbers on its way: values in one
    direction, and the strengths of what is behind white and black. -/
structure Says (quality : Nat) (level kept strength first parts : Nat → Int) : Prop where
  first_is : ∀ x v, x < 8 → v < 8 → first (8 * x + v) = back (fun u => (checkOfQuality quality).inFile level kept (position (8 * v + u))) x
  /-- jpeg_behind -/
  parts_near : ∀ k, k < 64 → size (parts k - larger k * waveOf (fun n => (behindOf (back (fun v => first (8 * (n % 8) + v)) (n / 8)) : Rat) / 8) k) ≤ larger k * (precise k / 8) + 1 / 2
  yes : (checkOfQuality quality).looksRight level kept strength = true ∨
    (checkOfQuality quality).isRight strength (fun k => (checkOfQuality quality).inFile level kept (position k)) first parts = true

theorem exact_near {sample : Nat → Rat} {strength : Nat → Int} {k : Nat} (h : k < 64)
    (near : size (strength k - larger k * waveOf sample k) ≤ larger k * precise k) : size (strength k / larger k - waveOf sample k) ≤ precise k := by
  have large := (larger_near k (List.mem_range.mpr h)).1
  have positive : 0 < larger k := by grind
  rw [size_le] at near ⊢
  have back : (strength k : Rat) / larger k * larger k = strength k := by grind
  constructor <;> refine Rat.le_of_mul_le_mul_right ?_ positive <;> grind

theorem position_zero {k : Nat} (h : k < 64) : position k = 0 ↔ k = 0 := by
  have place := position_right k (List.mem_range.mpr h)
  have order := order_places (position k) (List.mem_range.mpr place.1)
  rw [place.2] at order
  exact order.2.symm

theorem mean_most (quality : Nat) : (checkOfQuality quality).mean ≤ 1400 := by
  have small : allowance quality ≤ 11 := by unfold allowance; grind
  have : (128 * (allowance quality - 52 / 100 - 1 / 2 - 3 / 10 / 8)).floor < 1401 :=
    Rat.floor_lt_iff.mpr (by rw [show ((1401 : Int) : Rat) = 1401 from rfl]; grind)
  show (128 * (allowance quality - 52 / 100 - 1 / 2 - 3 / 10 / 8)).floor ≤ 1400
  omega

theorem rest_small (quality : Nat) : rest quality < 31 := by
  have small : allowance quality ≤ 11 := by unfold allowance; grind
  unfold rest left; grind

/-- White is 127 here, and black -128. -/
def clip (x : Rat) : Rat := max (-128) (min x 127)

set_option maxHeartbeats 4000000 in
/-- **A yes means that the square is right.** The strengths are those of the samples, and the levels are small enough for 16 bits. A decoder rounds
    the values of the file, and then cuts them off. Some values that look the same keep both rules. -/
theorem yes_is_right {quality : Nat} {source sample : Nat → Rat} {level kept strength first parts decoded : Nat → Int}
    (samples : ∀ i, i < 64 → distance (source i) (sample i) ≤ 518 / 1000)
    (range : ∀ k, k < 64 → size (strength k) ≤ 32768)
    (near : ∀ k, k < 64 → size (strength k - larger k * waveOf sample k) ≤ larger k * precise k)
    (small : ∀ k, k < 64 → (2 * (level k * (8 * (jpegSteps quality false)[k]!))).natAbs ≤ 32767)
    (known : ∀ k, k < 64 → kept k = 0 ∨ kept k = -1 ∨ kept k = -2)
    (says : Says quality level kept strength first parts)
    (rounded : ∀ i, i < 64 → distance (decoded i) (valuesOf (fun k => levelIn level kept k * (jpegSteps quality false)[k]!) i) ≤ 1 / 2) :
    ∃ s : Square, s.source = source ∧ (∀ i, i < 64 → clip (s.shown i) = clip (decoded i)) ∧
      Within (List.range 64) (s.loses (halfStep quality false)) (7 / 4 * allowance quality - 1 / 1000) ∧ distance s.changes 0 ≤ 64 * allowance quality := by
  let c := checkOfQuality quality
  let w (k : Nat) : Int := c.inFile level kept (position k)
  let value : Nat → Rat := valuesOf fun k => levelIn level kept k * (jpegSteps quality false)[k]!
  let b (n : Nat) : Int := behindOf (back (fun v => first (8 * (n % 8) + v)) (n / 8))
  let W (k : Nat) : Int := c.wave strength k
  let P (k : Nat) : Int := c.wave parts k
  let x (k : Nat) : Int := 2 * w k - W k
  -- The waves of the file
  have w_is (k) (h : k < 64) : w k = levelIn level kept k * (8 * (jpegSteps quality false)[k]!) := by
    have place := position_right k (List.mem_range.mpr h)
    have zero := position_zero h
    show (if position k = 0 ∨ staysIn kept (position k) then wrapped (level places[position k]! * (8 * (jpegSteps quality false)[places[position k]!]!)) else 0) = _
    rw [place.2]
    unfold levelIn
    have := small k h
    by_cases stays : k = 0 ∨ staysIn kept (position k)
    · rw [ite_eq_left stays, ite_eq_left (by rwa [zero]), wrapped_same (by omega)]
    · rw [ite_eq_right stays, ite_eq_right (by rwa [zero])]; simp
  have w_small (k) (h : k < 64) : (2 * w k).natAbs ≤ 32767 := by
    rw [w_is k h]
    have := small k h
    unfold levelIn
    split
    · exact this
    · simp
  have w_rat (k) (h : k < 64) : (w k : Rat) / 8 = levelIn level kept k * (jpegSteps quality false)[k]! := by
    rw [w_is k h, Rat.intCast_mul, Rat.intCast_mul, show ((8 : Int) : Rat) = 8 from rfl]
    have : (((jpegSteps quality false)[k]! : Int) : Rat) = ((jpegSteps quality false)[k]! : Nat) := Rat.intCast_natCast _
    rw [this]; grind
  have value_is : value = valuesOf fun k => (w k : Rat) / 8 := by
    funext n
    exact congrArg total (List.map_congr_left fun k hk => by simp only [w_rat k (List.mem_range.mp hk)])
  have wave_value (k) (h : k < 64) : waveOf value k = (w k : Rat) / 8 := by rw [value_is, waveOf_values _ h]
  -- What is behind
  have b_small (n : Nat) : (b n).natAbs ≤ 120 := by show (behindOf _).natAbs ≤ 120; unfold behindOf; omega
  have b_rat (n : Nat) (_ : n < 64) : distance ((b n : Rat) / 8) 0 ≤ 15 := by
    have := Rat.natCast_le_natCast.mpr (b_small n)
    rw [← size_whole, show ((120 : Nat) : Rat) = 120 from rfl] at this
    rw [distance_le]; unfold size at this; grind
  let B (k : Nat) : Rat := waveOf (fun n => (b n : Rat) / 8) k
  have P_near (k) (h : k < 64) : size ((P k : Rat) / 16 - B k) ≤ precise k / 8 + 1 / 2 / larger k + 356 / 10000 ∧ (P k).natAbs ≤ 8000 := by
    obtain ⟨large, few, room, _⟩ := larger_near k (List.mem_range.mpr h)
    have bs := behind_small b_rat h
    have pn : size ((parts k : Rat) - larger k * B k) ≤ larger k * (precise k / 8) + 1 / 2 := says.parts_near k h
    have positive : 0 < larger k := by grind
    have back : (parts k : Rat) / larger k * larger k = parts k := by grind
    have half : 1 / 2 / larger k * larger k = 1 / 2 := by grind
    have one : size ((parts k : Rat) / larger k - B k) ≤ precise k / 8 + 1 / 2 / larger k := by
      rw [size_le] at pn ⊢
      constructor <;> refine Rat.le_of_mul_le_mul_right ?_ positive <;> grind
    have part : precise k / 8 + 1 / 2 / larger k ≤ 3 / 10 := by
      have : 0 ≤ precise k := (by decide +kernel : ∀ k ∈ List.range 64, 0 ≤ precise k) k (List.mem_range.mpr h)
      have : 1 / 2 / larger k * larger k ≤ 2.0002 / larger k * larger k := by grind
      have := Rat.le_of_mul_le_mul_right this positive
      grind
    have total : size (parts k : Rat) ≤ 4500 := by
      have most : size ((parts k : Rat) / larger k) ≤ 1213 / 10 := by
        rw [show B k = waveOf (fun n => (b n : Rat) / 8) k from rfl] at one
        unfold size at *; grind
      have := Rat.mul_nonneg (show 0 ≤ 37 - larger k by grind) (show 0 ≤ size ((parts k : Rat) / larger k) by unfold size; grind)
      have := Rat.mul_nonneg (show 0 ≤ 1213 / 10 - size ((parts k : Rat) / larger k) by grind) (show 0 ≤ larger k by grind)
      have e : size (parts k : Rat) = size ((parts k : Rat) / larger k) * larger k := by
        conv => lhs; rw [← back, size_times]
        rw [show size (larger k) = larger k by unfold size; grind]
      grind
    have wn := wave_near quality parts h (by grind)
    have pn : size ((P k : Rat) / 16 - parts k / larger k) ≤ 1 / 32 + size (parts k : Rat) / 1048576 := wn
    refine ⟨by unfold size at *; grind, ?_⟩
    have : size (P k : Rat) ≤ 8000 := by
      have : size (B k) ≤ 121 := bs
      unfold size at *; grind
    rw [size_whole, show (8000 : Rat) = ((8000 : Nat) : Rat) from rfl] at this
    exact Rat.natCast_le_natCast.mp this
  -- The numbers of the check, as waves
  have W_near (k) (h : k < 64) {target other apart : Rat} (off : size (target - other) ≤ apart) :
      beyond (halfStep quality false k) (waveOf sample k) (target - waveOf sample k) ≤
        beyond (c.half k / 16) (W k / 16) (other - W k / 16) + (2 * precise k + 716 / 10000 + apart) := by
    obtain ⟨large, few, _⟩ := larger_near k (List.mem_range.mpr h)
    obtain ⟨_, _, h2, _, h4⟩ := halves_near quality h
    have exact := exact_near h (near k h)
    have wn : size ((W k : Rat) / 16 - strength k / larger k) ≤ 1 / 32 + size (strength k : Rat) / 1048576 := wave_near quality strength h (range k h)
    have sized : size (strength k : Rat) ≤ 37 * size ((strength k : Rat) / larger k) := by
      have back : (strength k : Rat) / larger k * larger k = strength k := by grind
      have := Rat.mul_nonneg (show 0 ≤ 37 - larger k by grind) (show 0 ≤ size ((strength k : Rat) / larger k) by unfold size; grind)
      have e : size (strength k : Rat) = size ((strength k : Rat) / larger k) * larger k := by
        conv => lhs; rw [← back, size_times]
        rw [show size (larger k) = larger k by unfold size; grind]
      grind
    have first := beyond_near (half := halfStep quality false k) (wave := waveOf sample k) (near := strength k / larger k) (off := target - waveOf sample k)
      (other := target - strength k / larger k) Rat.le_refl
    have second := beyond_wave (half := halfStep quality false k) (less := c.half k / 16) (exact := strength k / larger k) (near := W k / 16) h2 h4
      (by have : 0 ≤ size ((strength k : Rat) / larger k) := by unfold size; grind
          grind) (by have := range k h; grind) off
    have a : size (waveOf sample k - strength k / larger k) ≤ precise k := by unfold size at *; grind
    have a' : size (target - waveOf sample k - (target - strength k / larger k)) ≤ precise k := by unfold size at *; grind
    grind
  have half_small (k) (h : k < 64) : c.half k ≤ 2048 := by have := (halves_near quality h).2.1; show (checkOfQuality quality).half k ≤ 2048; omega
  -- One way: the values of the levels
  let L (k : Nat) : Int := c.lost (W k).natAbs (saturated (wrapped (2 * w k) - W k)).natAbs k
  let O (k : Nat) : Int := c.lost (W k).natAbs (saturated (saturated (wrapped (2 * w k) - W k) - P k)).natAbs k
  have L_is (k) (h : k < 64) : (L k : Rat) / 16 = min (beyond (c.half k / 16) (W k / 16) (x k / 16)) largest := by
    show (c.lost _ _ k : Rat) / 16 = _
    rw [wrapped_same (w_small k h), lost_saturated _ _ _ _ (half_small k h), lost_is]
  have O_is (k) (h : k < 64) : (O k : Rat) / 16 = min (beyond (c.half k / 16) (W k / 16) ((x k - P k : Int) / 16)) largest := by
    show (c.lost _ _ k : Rat) / 16 = _
    rw [wrapped_same (w_small k h), lost_saturated_twice _ _ _ _ _ (half_small k h) (P_near k h).2, lost_is]
  have few := rest_small quality
  have some := rest_positive quality
  let lost (k : Nat) : Rat := beyond (c.half k / 16) (W k / 16) (x k / 16)
  let other (k : Nat) : Rat := beyond (c.half k / 16) (W k / 16) ((x k - P k : Int) / 16)
  have lost_within (h : ((List.range 64).map fun k => L k * L k).sum ≤ c.rest) : Within (List.range 64) lost (rest quality) := by
    refine nothing_cut (by simp) (Rat.le_of_lt some) few ?_
    exact within_same (sum_within h) fun k hk => L_is k (List.mem_range.mp hk)
  have other_within (h : ((List.range 64).map fun k => O k * O k).sum ≤ c.rest) : Within (List.range 64) other (rest quality) := by
    refine nothing_cut (by simp) (Rat.le_of_lt some) few ?_
    exact within_same (sum_within h) fun k hk => O_is k (List.mem_range.mp hk)
  have lost_near (k) (h : k < 64) : beyond (halfStep quality false k) (waveOf sample k) ((w k : Rat) / 8 - waveOf sample k) ≤ lost k + off k := by
    have := W_near k h (target := (w k : Rat) / 8) (other := (w k : Rat) / 8) (apart := precise k / 8 + 1 / 2 / larger k + 356 / 10000)
      (Rat.le_trans (by unfold size; grind) (Rat.le_trans (show 0 ≤ size ((P k : Rat) / 16 - B k) by unfold size; grind) (P_near k h).1))
    have e : (w k : Rat) / 8 - W k / 16 = (x k : Rat) / 16 := by show _ = ((2 * w k - W k : Int) : Rat) / 16; rw [Rat.intCast_sub, Rat.intCast_mul]; grind
    rw [e] at this
    exact this
  have other_near (k) (h : k < 64) : beyond (halfStep quality false k) (waveOf sample k) ((w k : Rat) / 8 - B k - waveOf sample k) ≤ other k + off k := by
    have := W_near k h (target := (w k : Rat) / 8 - B k) (other := (w k : Rat) / 8 - P k / 16) (apart := precise k / 8 + 1 / 2 / larger k + 356 / 10000)
      (by have := (P_near k h).1; unfold size at *; grind)
    have e : (w k : Rat) / 8 - P k / 16 - W k / 16 = ((x k - P k : Int) : Rat) / 16 := by
      show _ = ((2 * w k - W k - P k : Int) : Rat) / 16; rw [Rat.intCast_sub, Rat.intCast_sub, Rat.intCast_mul]; grind
    rw [e] at this
    exact this
  -- Any part of what is behind white and black can go
  have finish (t : Rat) (h0 : 0 ≤ t) (h1 : t ≤ 1) (safe : t = 0 ∨ ∀ k, k < 64 → (first k).natAbs ≤ 16383)
      (within : Within (List.range 64) (fun k => beyond (halfStep quality false k) (waveOf sample k) ((w k : Rat) / 8 - t * B k - waveOf sample k)) (rest quality + 45 / 100))
      (mean : size ((x 0 : Rat) / 16 - t * (P 0 / 16)) ≤ c.mean / 16) :
      ∃ s : Square, s.source = source ∧ (∀ i, i < 64 → clip (s.shown i) = clip (decoded i)) ∧
        Within (List.range 64) (s.loses (halfStep quality false)) (7 / 4 * allowance quality - 1 / 1000) ∧ distance s.changes 0 ≤ 64 * allowance quality := by
    let shown (n : Nat) : Rat := if t = 0 ∨ b n = 0 then decoded n else if 0 < b n then max 127 (value n - t * ((b n : Rat) / 8)) else min (-128) (value n - t * ((b n : Rat) / 8))
    have each (n) (h : n < 64) : distance (shown n) (value n - t * ((b n : Rat) / 8)) ≤ 1 / 2 ∧ clip (shown n) = clip (decoded n) := by
      have r := distance_le.mp (rounded n h)
      change (decoded n : Rat) - value n ≤ 1 / 2 ∧ value n - decoded n ≤ 1 / 2 at r
      by_cases none : t = 0 ∨ b n = 0
      · have : shown n = decoded n := ite_eq_left none
        rw [this]
        refine ⟨?_, rfl⟩
        have : t * ((b n : Rat) / 8) = 0 := by
          rcases none with zero | zero
          · rw [zero]; grind
          · rw [zero, show ((0 : Int) : Rat) = 0 from rfl]; grind
        rw [this, distance_le]; grind
      · have safe := safe.resolve_left fun h => none (.inl h)
        have right := (behind_right (waves := w) (first := first) h (fun k hk => by
          have := Rat.natCast_le_natCast.mpr (w_small k hk)
          rw [← size_whole, Rat.intCast_mul, show ((2 : Int) : Rat) = 2 from rfl, show ((32767 : Nat) : Rat) = 32767 from rfl] at this
          unfold size at *; grind) says.first_is safe).1
        rw [← value_is] at right
        change b n = 0 ∨ 0 < b n ∧ 12676 / 100 + (b n : Rat) / 8 ≤ value n ∨ b n < 0 ∧ value n ≤ (b n : Rat) / 8 - 12776 / 100 at right
        have shown_is : shown n = if 0 < b n then max 127 (value n - t * ((b n : Rat) / 8)) else min (-128) (value n - t * ((b n : Rat) / 8)) := ite_eq_right none
        rcases right with zero | ⟨sign, much⟩ | ⟨sign, much⟩
        · exact absurd (.inr zero) none
        · have one := cast_le (show 1 ≤ b n by omega)
          rw [show ((1 : Int) : Rat) = 1 from rfl] at one
          have scaled := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ (b n : Rat) / 8 by grind)
          have white : (127 : Int) ≤ decoded n := by
            have : ((126 : Int) : Rat) < decoded n := by rw [show ((126 : Int) : Rat) = 126 from rfl]; grind
            have := Rat.intCast_lt_intCast.mp this
            omega
          have white := cast_le white
          rw [show ((127 : Int) : Rat) = 127 from rfl] at white
          rw [shown_is, ite_eq_left sign, distance_le]
          unfold clip
          grind
        · have one := cast_le (show b n ≤ -1 by omega)
          rw [show ((-1 : Int) : Rat) = -1 from rfl] at one
          have scaled := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ -((b n : Rat) / 8) by grind)
          have black : decoded n ≤ (-128 : Int) := by
            have : (decoded n : Rat) < ((-127 : Int) : Rat) := by rw [show ((-127 : Int) : Rat) = -127 from rfl]; grind
            have := Rat.intCast_lt_intCast.mp this
            omega
          have black := cast_le black
          rw [show ((-128 : Int) : Rat) = -128 from rfl] at black
          rw [shown_is, ite_eq_right (by omega), distance_le]
          unfold clip
          grind
    let s : Square := { source, sample, file := fun n => value n - t * ((b n : Rat) / 8), shown, samples, rounded := fun n h => (each n h).1 }
    have file_wave (k) (h : k < 64) : waveOf s.file k = (w k : Rat) / 8 - t * B k := by
      show waveOf (fun n => value n - t * ((b n : Rat) / 8)) k = _
      rw [waveOf_minus, waveOf_times, wave_value k h]
    refine ⟨s, rfl, fun n h => (each n h).2, ?_, ?_⟩
    · refine loses_little (by grind) s.samples_within s.rounded_within within (fun k hk => ?_) (by unfold rest left; grind)
      rw [file_wave k (List.mem_range.mp hk)]
      exact Rat.le_refl
    · refine pushed_mean s (found := (x 0 : Rat) / 16 - t * (P 0 / 16)) ?_ ?_
      · rw [file_wave 0 (by omega)]
        have wn : size ((W 0 : Rat) / 16 - strength 0 / larger 0) ≤ 1 / 32 + size (strength 0 : Rat) / 1048576 := wave_near quality strength (by omega) (range 0 (by omega))
        have exact := exact_near (by omega) (near 0 (by omega))
        have r := range 0 (by omega)
        have pn := (P_near 0 (by omega)).1
        have all := off_first
        have e : (x 0 : Rat) = 2 * w 0 - W 0 := by show ((2 * w 0 - W 0 : Int) : Rat) = _; rw [Rat.intCast_sub, Rat.intCast_mul]; rfl
        rw [e]
        have scaled : size (t * ((P 0 : Rat) / 16 - B 0)) ≤ precise 0 / 8 + 1 / 2 / larger 0 + 356 / 10000 := by
          rw [size_times, show size t = t by unfold size; grind]
          have := Rat.mul_nonneg (show 0 ≤ 1 - t by grind) (show 0 ≤ size ((P 0 : Rat) / 16 - B 0) by unfold size; grind)
          grind
        rw [show (w 0 : Rat) / 8 - t * B 0 - waveOf s.sample 0 - ((2 * w 0 - W 0) / 16 - t * (P 0 / 16)) = (W 0 / 16 - waveOf sample 0) + t * (P 0 / 16 - B 0) by
          show (w 0 : Rat) / 8 - t * B 0 - waveOf sample 0 - _ = _; grind]
        have one : size ((W 0 : Rat) / 16 - waveOf sample 0) ≤ precise 0 + 1 / 16 := by unfold size at *; grind
        unfold size at *
        grind
      · have m := (floor_near (128 * (allowance quality - 52 / 100 - 1 / 2 - 3 / 10 / 8))).1
        change (c.mean : Rat) ≤ _ at m
        grind
  have mean_low := mean_most quality
  have alone (h : ((List.range 64).map fun k => L k * L k).sum ≤ c.rest) (mean : (saturated (wrapped (2 * w 0) - W 0)).natAbs ≤ c.mean) :
      ∃ s : Square, s.source = source ∧ (∀ i, i < 64 → clip (s.shown i) = clip (decoded i)) ∧
        Within (List.range 64) (s.loses (halfStep quality false)) (7 / 4 * allowance quality - 1 / 1000) ∧ distance s.changes 0 ≤ 64 * allowance quality := by
    refine finish 0 (by grind) (by grind) (.inl rfl) ?_ ?_
    · refine ((lost_within h).add some (by grind) off_within).less fun k hk => ⟨beyond_positive .., ?_⟩
      rw [show (w k : Rat) / 8 - 0 * B k - waveOf sample k = (w k : Rat) / 8 - waveOf sample k by grind]
      exact lost_near k (List.mem_range.mp hk)
    · rw [wrapped_same (w_small 0 (by omega))] at mean
      have same : (x 0).natAbs ≤ c.mean := by
        change _ ≤ (checkOfQuality quality).mean at mean
        show _ ≤ (checkOfQuality quality).mean
        show ((2 * w 0 - W 0).natAbs : Int) ≤ (checkOfQuality quality).mean
        unfold saturated at mean
        omega
      have same := cast_le same
      rw [Rat.intCast_natCast, ← size_whole] at same
      unfold size at *
      grind
  rcases says.yes with yes | yes
  · -- The first look: each wave loses at most what it says there
    simp only [Check.looksRight, Bool.and_eq_true, decide_eq_true_eq] at yes
    have inner (k) (h : k < 64) (stays : k = 0 ∨ staysIn kept (position k)) : wrapped (2 * wrapped (level k * c.eight k)) = wrapped (2 * w k) := by
      have e : w k = level k * (8 * (jpegSteps quality false)[k]!) := by rw [w_is k h]; unfold levelIn; rw [ite_eq_left stays]
      have := small k h
      show wrapped (2 * wrapped (level k * (8 * (jpegSteps quality false)[k]!))) = _
      rw [e, wrapped_same (x := level k * (8 * (jpegSteps quality false)[k]!)) (by omega)]
    have file0 := inner 0 (by omega) (.inl rfl)
    refine alone (Int.le_trans ?_ yes.1) (by have := yes.2; change ((saturated (wrapped (2 * wrapped (level 0 * c.eight 0)) - W 0)).natAbs : Int) ≤ c.mean at this; rwa [file0] at this)
    have more (k) (h : k < 64) : L k ≤ c.lost (W k).natAbs (max (saturated ((if k ≠ 0 ∧ kept k = 0 then 0 else wrapped (2 * wrapped (level k * c.eight k))) - W k)).natAbs (if kept k = -1 then (W k).natAbs else 0)) k := by
      refine lost_more _ _ _ ?_
      by_cases stays : k = 0 ∨ staysIn kept (position k)
      · have there : ¬(k ≠ 0 ∧ kept k = 0) := by
          rintro ⟨a, zero⟩
          have stays := stays.resolve_left a
          simp only [staysIn, (position_right k (List.mem_range.mpr h)).2, Bool.and_eq_true, decide_eq_true_eq] at stays
          have := stays.1.2
          omega
        rw [ite_eq_right there]
        rw [inner k h stays]
        omega
      · have e : w k = 0 := by rw [w_is k h]; unfold levelIn; rw [ite_eq_right stays]; simp
        have nonzero : k ≠ 0 := fun h => stays (.inl h)
        have zero : wrapped (2 * w k) = 0 := by rw [e]; rfl
        rw [zero]
        rcases known k h with is | is | is
        · rw [ite_eq_left ⟨nonzero, is⟩]
          omega
        · rw [ite_eq_left is]
          have : (saturated (0 - W k)).natAbs ≤ (W k).natAbs := by unfold saturated; omega
          omega
        · -- A strong level always stays
          exfalso
          refine stays (.inr ?_)
          have place := position_right k (List.mem_range.mpr h)
          have there : position k ≠ 0 := fun zero => nonzero ((position_zero h).mp zero)
          simp only [staysIn, place.2, is]
          simp [there]
    have cast {f g : Nat → Int} (each : ∀ k, k < 64 → 0 ≤ f k ∧ f k ≤ g k) : ((List.range 64).map fun k => f k * f k).sum ≤ ((List.range 64).map fun k => g k * g k).sum := by
      refine Rat.intCast_le_intCast.mp ?_
      rw [sum_cast, sum_cast, List.map_map, List.map_map]
      refine total_le _ _ _ fun k hk => ?_
      obtain ⟨positive, less⟩ := each k (List.mem_range.mp hk)
      exact cast_le (Int.mul_le_mul less less positive (by omega))
    exact cast fun k h => ⟨lost_positive .., more k h⟩
  · -- The second one
    simp only [Check.isRight, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at yes
    obtain ⟨⟨safe, sum⟩, mean⟩ := yes
    have safe (k) (h : k < 64) : (first k).natAbs ≤ 16383 := by
      have each (list : List Nat) (f : Nat → Nat) (start : Nat) : start ≤ (list.map f).foldl max start ∧ ∀ k ∈ list, f k ≤ (list.map f).foldl max start := by
        induction list generalizing start with
        | nil => simp
        | cons a l ih =>
          have h := ih (max start (f a))
          simp only [List.map_cons, List.foldl_cons]
          refine ⟨by omega, fun k hk => ?_⟩
          rcases List.mem_cons.mp hk with rfl | hk
          · omega
          · exact h.2 k hk
      have := (each (List.range 64) (fun k => (first k).natAbs) 0).2 k (List.mem_range.mpr h)
      omega
    have sum : ((List.range 64).map fun k => O k * O k).sum ≤ c.rest := sum
    have ow := other_within sum
    let m : Int := saturated (wrapped (2 * w 0) - W 0)
    have mean : (m - P 0).natAbs ≤ c.mean ∨ ((List.range 64).map fun k => L k * L k).sum ≤ c.rest ∧
        ((m.natAbs ≤ c.mean ∨ m < 0 ∧ 0 ≤ m - P 0) ∨ 0 ≤ m ∧ m - P 0 < 0) := mean
    have m_is (h : m.natAbs < 32767) : m = x 0 := by
      show saturated (wrapped (2 * w 0) - W 0) = 2 * w 0 - W 0
      change (saturated (wrapped (2 * w 0) - W 0)).natAbs < 32767 at h
      rw [wrapped_same (w_small 0 (by omega))] at h ⊢
      unfold saturated at *
      omega
    rcases mean with mean | ⟨fits, mean⟩
    · -- Without all that is behind
      refine finish 1 (by grind) (by grind) (.inr safe) ?_ ?_
      · refine (ow.add some (by grind) off_within).less fun k hk => ⟨beyond_positive .., ?_⟩
        rw [show (w k : Rat) / 8 - 1 * B k - waveOf sample k = (w k : Rat) / 8 - B k - waveOf sample k by grind]
        exact other_near k (List.mem_range.mp hk)
      · have less := (P_near 0 (by omega)).2
        have mean : (m - P 0).natAbs ≤ (checkOfQuality quality).mean := mean
        have mean : (x 0 - P 0).natAbs ≤ (checkOfQuality quality).mean := by rw [← m_is (by omega)]; exact mean
        have mean := cast_le mean
        rw [Rat.intCast_natCast, ← size_whole, Rat.intCast_sub] at mean
        change _ ≤ (c.mean : Rat) at mean
        unfold size at *
        grind
    · by_cases near : m.natAbs ≤ c.mean
      · exact alone fits near
      · -- With a part of it, the mean is exact.
        have lw := lost_within fits
        have unsaturated : m.natAbs < 32767 := by
          have one := part_le (waves := List.range 64) (fun k => ((L k : Rat) / 16) ^ 2) (fun k => square_positive _) (List.mem_range.mpr (show 0 < 64 by omega))
          have all := sum_within fits
          unfold Within at all
          have less := Rat.le_trans one all
          rw [List.length_range, show ((64 : Nat) : Rat) = 64 from rfl] at less
          have most := squared_le (Rat.le_of_lt some) (Rat.le_of_lt few)
          have : (L 0 : Rat) / 16 < 255 := by
            rcases (Rat.le_total : 255 ≤ (L 0 : Rat) / 16 ∨ (L 0 : Rat) / 16 ≤ 255) with large | small
            · have := squared_le (by grind) large; grind
            · rcases Rat.le_iff_lt_or_eq.mp small with h | h
              · exact h
              · rw [h] at less; grind
          have : (L 0 : Rat) < ((4080 : Int) : Rat) := by rw [show ((4080 : Int) : Rat) = 4080 from rfl]; grind
          have := Rat.intCast_lt_intCast.mp this
          change min 4095 (max 0 ((m.natAbs : Int) - min ((W 0).natAbs : Int) (c.half 0))) < 4080 at this
          have zero : c.half 0 = 0 := rfl
          rw [zero] at this
          omega
        have is := m_is unsaturated
        have signs : (x 0 : Rat) / 16 < 0 ∧ 0 ≤ ((x 0 - P 0 : Int) : Rat) / 16 ∨ 0 ≤ (x 0 : Rat) / 16 ∧ ((x 0 - P 0 : Int) : Rat) / 16 < 0 := by
          rw [← is]
          have low {n : Int} (h : n < 0) : (n : Rat) / 16 < 0 := by have := Rat.intCast_lt_intCast.mpr h; rw [show ((0 : Int) : Rat) = 0 from rfl] at this; grind
          have high {n : Int} (h : 0 ≤ n) : 0 ≤ (n : Rat) / 16 := by have := cast_le h; rw [show ((0 : Int) : Rat) = 0 from rfl] at this; grind
          rcases mean with (mean | ⟨a, b⟩) | ⟨a, b⟩
          · exact absurd mean near
          · exact .inl ⟨low a, high b⟩
          · exact .inr ⟨high a, low b⟩
        obtain ⟨t, h0, h1, zero⟩ := mean_between signs
        refine finish t h0 h1 (.inr safe) ?_ ?_
        · exact pushed_within (file := fun k => (w k : Rat) / 8) (behind := B) h0 h1 lw ow off_within
            (fun k hk => lost_near k (List.mem_range.mp hk)) (fun k hk => other_near k (List.mem_range.mp hk))
        · have e : (x 0 : Rat) / 16 - t * (P 0 / 16) = (x 0 : Rat) / 16 - t * ((x 0 : Rat) / 16 - ((x 0 - P 0 : Int) : Rat) / 16) := by rw [Rat.intCast_sub]; grind
          rw [e, zero]
          have positive : 0 ≤ c.mean := by
            refine Rat.le_floor_iff.mpr ?_
            have : 3 / 2 ≤ allowance quality := by unfold allowance; grind
            rw [show ((0 : Int) : Rat) = 0 from rfl]; grind
          have := cast_le positive
          rw [show ((0 : Int) : Rat) = 0 from rfl] at this
          unfold size; grind

end Kotsubu.Spec.JpegWritten
