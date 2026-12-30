import Spec.MovieRight
import Spec.WebpCounted
import Spec.ApngCounted

/-! # Time from the frames of an animation

An APNG delay is rounded to a tick, then elapsed time is rounded to a
millisecond. apng_next() retains the signed remainder in ticks. Capping an
individual duration must not move the end used for the next calculation.
A WebP delay is already in whole milliseconds. -/

namespace Kotsubu.Spec.AnimationTime

def period : Nat := 2 ^ 24
def unit : Rat := 1 / 2 ^ 24
def rounded (t : Rat) : Nat := (t + 1 / 2).floor.toNat

/-- Positive fractions, including the halfway case. -/
theorem fraction (t : Rat) (n d : Nat) (pos : 0 < d) (product : t * d = (n : Rat)) :
    rounded t = (2 * n + d) / (2 * d) := by
  let q := (2 * n + d) / (2 * d)
  have low : q * (2 * d) ≤ 2 * n + d := Nat.div_mul_le_self ..
  have high : 2 * n + d < (q + 1) * (2 * d) := by
    rw [Nat.mul_comm (q + 1)]
    exact Nat.lt_mul_div_succ _ (by omega)
  have a := Rat.natCast_le_natCast.mpr low
  have b := Rat.natCast_lt_natCast.mpr high
  simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] at a b
  have positive := Rat.natCast_pos.mpr pos
  have left : (q : Int) ≤ (t + 1 / 2).floor := by
    rw [Rat.le_floor_iff, Rat.intCast_natCast]
    exact Rat.le_of_mul_le_mul_right (by grind) positive
  have right : (t + 1 / 2).floor < (q : Int) + 1 := by
    rw [Rat.floor_lt_iff, Rat.intCast_add, Rat.intCast_natCast, Rat.intCast_one]
    exact Rat.lt_of_mul_lt_mul_right (by grind) (Rat.le_of_lt positive)
  have eq : (t + 1 / 2).floor = (q : Int) := by omega
  rw [rounded, eq, Int.toNat_natCast]

theorem unit_period : unit * (period : Rat) = 1 := by decide +kernel

/-- The expression in read_frame(), where a zero denominator has already
    been replaced by 100. -/
def pngTicks (time parts : Nat) : Nat :=
  (2000 * period * time + parts) / (2 * parts)

theorem png_ticks (time parts : Nat) (pos : 0 < parts) :
    rounded ((time * 1000 / (parts : Rat)) / unit) = pngTicks time parts := by
  have scale : ∀ x : Rat, x / unit = x * (period : Rat) := by
    intro x
    calc
      _ = x / unit * (unit * (period : Rat)) := by rw [unit_period, Rat.mul_one]
      _ = _ := by rw [← Rat.mul_assoc, Rat.div_mul_cancel (show unit ≠ 0 by decide +kernel)]
  have product : ((time * 1000 / (parts : Rat)) / unit) * parts = ((1000 * period * time : Nat) : Rat) := by
    have positive := Rat.natCast_pos.mpr pos
    have cancel := Rat.div_mul_cancel (a := (time : Rat) * 1000) (b := (parts : Rat)) (by grind)
    rw [scale]
    simp only [Rat.natCast_mul, Rat.natCast_ofNat]
    grind
  rw [fraction _ _ _ pos product, pngTicks]
  have : 2 * (1000 * period * time) = 2000 * period * time := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  rw [this]

def stop (ticks : Nat) := (ticks + 8388608) / period

theorem stop_round (ticks : Nat) : rounded (ticks * unit) = stop ticks := by
  have product : (ticks * unit) * (period : Rat) = (ticks : Rat) := by
    rw [Rat.mul_assoc, unit_period, Rat.mul_one]
  rw [fraction _ ticks period (by decide) product, stop, period]
  omega

/-- These are the arguments of Movie.ends before addition. -/
def elapsed (kind : Kind) (s : Step) :=
  if kind = .png then (rounded (s.time / unit) : Rat) * unit else s.time

theorem png_elapsed {s : Step} {time parts : Nat} (pos : 0 < parts)
    (said : s.time = time * 1000 / (parts : Rat)) :
    elapsed .png s = (pngTicks time parts : Rat) * unit := by
  simp only [elapsed, ite_true, said, png_ticks time parts pos]

theorem webp_elapsed {s : Step} {ms : Nat} (said : s.time = (ms : Rat)) :
    elapsed .webp s = ((ms * period : Nat) : Rat) * unit := by
  simp only [elapsed, reduceCtorEq, ite_false, said, Rat.natCast_mul, Rat.mul_assoc]
  rw [Rat.mul_comm (period : Rat), unit_period, Rat.mul_one]

/-- All frame ends, in the order of Movie.ends. -/
def stops (base : Nat) : List Nat → List Nat
  | [] => []
  | t :: ts => stop (base + t) :: stops (base + t) ts

theorem stops_eq (base : Nat) (ticks : List Nat) :
    (sums.go (base * unit) (ticks.map fun t : Nat => (t : Rat) * unit)).map rounded = stops base ticks := by
  induction ticks generalizing base with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, sums.go, ← Rat.add_mul, ← Rat.natCast_add, stop_round, ih, stops]

def ms (late : Int) (t : Nat) := ((late + t + 8388608) / (period : Int)).toNat

def issued (late : Int) : List Nat → List Nat
  | [] => []
  | t :: ts =>
    let shown := ms late t
    min mostTime shown :: issued (late + t - (shown : Int) * period) ts

def intervals (start : Nat) (ends : List Nat) :=
  (ends.zip (start :: ends)).map fun (x, y) => min mostTime (x - y)

theorem measured (base : Nat) (ticks : List Nat) :
    intervals (stop base) (stops base ticks) =
      issued ((base : Int) - (stop base : Int) * period) ticks := by
  induction ticks generalizing base with
  | nil => rfl
  | cons t ts ih =>
    have duration : ms ((base : Int) - (stop base : Int) * period) t = stop (base + t) - stop base := by
      simp only [ms, stop, period, Nat.reducePow]
      omega
    have remainder : (base : Int) - (stop base : Int) * period + t -
        ((stop (base + t) - stop base : Nat) : Int) * period =
        ((base + t : Nat) : Int) - (stop (base + t) : Int) * period := by
      simp only [stop, period, Nat.reducePow]
      omega
    simp only [stops, intervals, List.zip_cons_cons, List.map_cons, issued, duration, remainder]
    exact congrArg (List.cons _) (ih (base + t))

/-- The same times that MovieRight asks the animation writer to take. -/
theorem milliseconds (source : Movie) (ticks : List Nat)
    (all : source.steps.map (elapsed source.kind) = ticks.map fun t : Nat => (t : Rat) * unit) :
    MovieRight.millis source = issued 0 ticks := by
  have same : source.ends = stops 0 ticks := by
    change (sums (source.steps.map (elapsed source.kind))).map rounded = _
    rw [all, ← stops_eq, sums, show ((0 : Nat) : Rat) = 0 from rfl, Rat.zero_mul]
  unfold MovieRight.millis
  rw [same]
  exact measured 0 ticks

/-- One observable duration and the remainder passed to the next frame.
    The remainder uses the full interval even when the duration is capped. -/
def Emitted (kind : Kind) (s : Step) (before next : Int) (duration : Nat) : Prop :=
  ∃ t : Nat, elapsed kind s = (t : Rat) * unit ∧
    next = before + t - (ms before t : Int) * period ∧ duration = min mostTime (ms before t)

/-- Uniqueness of the quotient from the signed remainder maintained by apng_next. -/
theorem carry {before next : Int} {t count : Nat}
    (step : next = before + t - (count : Int) * period)
    (lo : -8388608 ≤ next) (hi : next < 8388608) : ms before t = count := by
  simp only [ms, period, Nat.reducePow] at *
  omega

/-- The time of a WebP frame is already an integer. -/
theorem integral {s : Step} {duration : Nat} (small : duration ≤ mostTime)
    (time : elapsed .webp s = ((duration * period : Nat) : Rat) * unit) :
    Emitted .webp s 0 0 duration := by
  have step : (0 : Int) = 0 + ((duration * period : Nat) : Int) - (duration : Int) * period := by
    rw [Int.natCast_mul, Int.zero_add, Int.sub_self]
  exact ⟨_, time, by rw [carry step (by decide) (by decide)]; exact step,
    by rw [carry step (by decide) (by decide), Nat.min_eq_right small]⟩

inductive Sequence (kind : Kind) : Int → List Step → List Nat → Prop
  | done (late : Int) : Sequence kind late [] []
  | more {late next : Int} {s : Step} {n : Nat} {ss : List Step} {ns : List Nat}
      (here : Emitted kind s late next n) (rest : Sequence kind next ss ns) :
      Sequence kind late (s :: ss) (n :: ns)

theorem Sequence.ticks {kind : Kind} {late : Int} {steps : List Step} {times : List Nat}
    (seq : Sequence kind late steps times) : ∃ ts : List Nat,
    steps.map (elapsed kind) = (ts.map fun t : Nat => (t : Rat) * unit) ∧ times = issued late ts := by
  induction seq with
  | done => exact ⟨[], rfl, rfl⟩
  | more here _ ih =>
    obtain ⟨t, time, next, shown⟩ := here
    obtain ⟨ts, times, rest⟩ := ih
    exact ⟨t :: ts, by simp only [List.map_cons, time, times], by simp only [issued, shown, rest, next]⟩

/-- The displayed intervals of the entire walk, including zero durations. -/
theorem Sequence.movie {source : Movie} {times : List Nat}
    (seq : Sequence source.kind 0 source.steps times) : times = MovieRight.millis source := by
  obtain ⟨ts, all, out⟩ := seq.ticks
  rw [milliseconds source ts all, out]

end Kotsubu.Spec.AnimationTime

/-! # The controls that belong to a frame

For the ANMF and fcTL headers located by the two chunk walks, compare the
time and both display choices with readAnimationFrame and frame. The latter
distinguishes a first frame with PREVIOUS from later ones. -/

namespace Kotsubu.Spec.Webp

open Followed AnimationTime
open Places (at0 at0_small)
open GifPlaces (ok_bind byte_ok)

theorem frame_time {f : File} {w h p : Nat} {c : Chunk} {step : Step} (here : At f c p)
    (read : readAnimationFrame w h c.payload = .ok step) :
    step.time = (three f (p + 20) : Rat) ∧ step.front = !(at0 f (p + 23)).testBit 1 ∧
    step.after = (if (at0 f (p + 23)).testBit 0 then .clear else .keep) := by
  unfold readAnimationFrame at read
  obtain ⟨_, _, read⟩ := ok_bind read
  obtain ⟨_, _, read⟩ := ok_bind read
  obtain ⟨_, _, read⟩ := ok_bind read
  obtain ⟨_, _, read⟩ := ok_bind read
  obtain ⟨time, ht, read⟩ := ok_bind read
  obtain ⟨flags, hf, read⟩ := ok_bind read
  obtain ⟨_, _, read⟩ := ok_bind read
  obtain ⟨_, _, read⟩ := ok_bind read
  obtain ⟨_, _, read⟩ := ok_bind read
  obtain ⟨⟨_, _, _⟩, _, read⟩ := ok_bind read
  obtain ⟨_, _, read⟩ := ok_bind read
  cases read
  obtain ⟨room, rfl⟩ := three_ok ht
  obtain ⟨last, rfl⟩ := byte_ok hf
  simp only [here.part.three room, here.part.bytes 15 last, Nat.add_assoc, Nat.reduceAdd]
  simp

theorem flags_display : ∀ n : Nat, n < 256 →
    ((Int.tmod ((n : Int).tdiv 2) 2 == 0).toNat : Int) = ((!n.testBit 1).toNat : Int) ∧
    (Int.tmod (n : Int) 2 ≠ 0 ↔ n.testBit 0 = true) := by decide +kernel

/-- The duration given to the caller is already in milliseconds. -/
theorem says_display (any : Any) (s : State) {f : File} {data : Nat → Nat} (reads : Reads f data)
    {w h p : Nat} {c : Chunk} {step : Step} (here : At f c p) (read : readAnimationFrame w h c.payload = .ok step)
    {time blend gone : Int} (says : webpSaysDisplay any s (behind data p) time blend gone ≠ 0) :
    time ≥ 0 ∧ time.toNat ≤ mostTime ∧ step.time = (time.toNat : Rat) ∧
    elapsed .webp step = ((time.toNat * period : Nat) : Rat) * unit ∧
    blend = (step.front.toNat : Int) ∧ step.after = (if gone ≠ 0 then .clear else .keep) := by
  have len := (frame_ok here read).1
  have room := here.part.inside
  have b (i : Nat) (h : i < 24) : behind data p i = at0 f (p + i) := reads _ (by omega)
  have a := at0_small f
  have t : at0 f (p + 20) + 256 * at0 f (p + 21) + 65536 * at0 f (p + 22) = three f (p + 20) := rfl
  have short := three_small f (p + 20)
  simp only [webpSaysDisplay, b 20 (by decide), b 21 (by decide), b 22 (by decide), b 23 (by decide)] at says
  rw [three_bytes (a _) (a _) (a _), t, small_int (by omega)] at says
  simp only [ne_eq, Int.natCast_eq_zero, Bool.toNat_eq_zero, Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at says
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := says
  obtain ⟨time, front, after⟩ := frame_time here read
  obtain ⟨on, off⟩ := flags_display _ (a (p + 23))
  simp only [Int.toNat_natCast, time, front, after, on, off]
  refine ⟨by omega, by unfold mostTime; omega, ?_, webp_elapsed time, ?_, ?_⟩ <;> trivial

/-- The ANMF control supplies one step of the whole animation clock. -/
theorem emitted_frame (any : Any) (s : State) {f : File} {data : Nat → Nat} (reads : Reads f data)
    {w h p : Nat} {c : Chunk} {step : Step} (here : At f c p) (read : readAnimationFrame w h c.payload = .ok step)
    {time blend gone : Int} (says : webpSaysDisplay any s (behind data p) time blend gone ≠ 0) :
    Emitted .webp step 0 0 time.toNat := by
  obtain ⟨_, small, _, time, _⟩ := says_display any s reads here read says
  exact integral small time

end Kotsubu.Spec.Webp

namespace Kotsubu.Spec.Png.Moving

open FramesFollowed AnimationTime
open GifPlaces (ok_bind rule_ok)
open Webp (behind)

def pairOf (g : File) (i : Nat) := 256 * (g.get! i).toNat + (g.get! (i + 1)).toNat

theorem pair_read {g : File} {i n : Nat} (read : big g i 2 = .ok n) : n = pairOf g i := by
  by_cases enough : i + 1 < g.size
  · have earlier : i < g.size := by omega
    simp [big, byte, enough, earlier, Bind.bind, Except.bind, pure, Except.pure] at read
    rw [pairOf, ReadFacts.get_at earlier, ReadFacts.get_at enough, Nat.mul_comm]
    exact read.symm
  · by_cases earlier : i < g.size <;> simp [big, byte, enough, earlier, Bind.bind, Except.bind, pure, Except.pure] at read

def partsOf (g : File) := if pairOf g 22 = 0 then 100 else pairOf g 22

def afterFrame (first : Bool) (code : Nat) : After :=
  if code = 0 then .keep else if code = 1 ∨ first then .clear else .restore

theorem display {l : Look} {first : Bool} {g : File} {cs : List Chunk} {step : Step}
    (read : frame l first g cs = .ok step) :
    step.time = pairOf g 20 * 1000 / (partsOf g : Rat) ∧
    step.front = decide ((g.get! 25).toNat = 1) ∧ step.after = afterFrame first (g.get! 24).toNat := by
  have size := (frame_ok read).1
  unfold frame at read
  obtain ⟨_, _, read⟩ := ok_bind read
  obtain ⟨_, _, read⟩ := ok_bind read
  obtain ⟨_, _, read⟩ := ok_bind read
  obtain ⟨_, _, read⟩ := ok_bind read
  obtain ⟨_, _, read⟩ := ok_bind read
  obtain ⟨_, _, read⟩ := ok_bind read
  obtain ⟨_, _, read⟩ := ok_bind read
  obtain ⟨time, timeRead, read⟩ := ok_bind read
  obtain ⟨unit, unitRead, read⟩ := ok_bind read
  obtain ⟨way, wayRead, read⟩ := ok_bind read
  have atByte (i n : Nat) (h : byte g i = .ok n) : (g.get! i).toNat = n := by
    obtain ⟨less, hn⟩ := GifPlaces.byte_ok h
    rw [ReadFacts.get_at less]
    simpa [Kotsubu.Spec.Places.at0, less] using hn
  rw [atByte 24 way wayRead]
  have a := pair_read timeRead
  have b := pair_read unitRead
  dsimp only at read
  split at read
  all_goals obtain ⟨after, ha, read⟩ := ok_bind read
  case h_4 => cases ha
  all_goals
    cases ha
    obtain ⟨blend, flag, read⟩ := ok_bind read
    obtain ⟨_, _, read⟩ := ok_bind read
    rw [atByte 25 blend flag]
    split at read
    · obtain ⟨_, _, read⟩ := ok_bind read
      obtain ⟨_, _, read⟩ := ok_bind read
      obtain ⟨_, _, read⟩ := ok_bind read
      obtain ⟨_, _, read⟩ := ok_bind read
      cases read
      simp [afterFrame, partsOf, a, b]
    · obtain ⟨_, _, read⟩ := ok_bind read
      obtain ⟨_, _, read⟩ := ok_bind read
      cases read
      simp [afterFrame, partsOf, a, b]

theorem says_display (any : Any) (s : State) {f : File} {data : Nat → Nat} (reads : Reads f data)
    {p : Nat} {c : Chunk} (here : Sees f c p) {l : Look} {first : Bool} {cs : List Chunk} {step : Step}
    (read : frame l first c.data cs = .ok step) {time parts : Nat} {blend gone : Int}
    (says : apngSaysDisplay any s (behind data p) time parts blend gone ≠ 0) :
    elapsed .png step = (pngTicks time parts : Rat) * unit ∧
      step.front = decide (blend = 1) ∧ step.after = afterFrame first gone.toNat := by
  have size := (frame_ok read).1
  have room := here.inside
  have byteAt (i : Nat) (hi : i < 26) : behind data p (8 + i) = (c.data.get! i).toNat := by
    rw [here.bytes i (by omega), Nat.add_assoc]
    exact reads _ (by omega)
  have pair (i : Nat) (hi : i < 25) :
      (256 * behind data p (8 + i) % 2 ^ 32 + behind data p (8 + (i + 1))) % 2 ^ 32 = pairOf c.data i := by
    rw [byteAt i (by omega), byteAt (i + 1) (by omega), pairOf]
    have := (c.data.get! i).toNat_lt
    have := (c.data.get! (i + 1)).toNat_lt
    omega
  have a := pair 20 (by decide)
  have b := pair 22 (by decide)
  have c1 := byteAt 24 (by decide)
  have c2 := byteAt 25 (by decide)
  simp only [Nat.reduceAdd] at a b c1 c2
  simp only [apngSaysDisplay, a, b, c1, c2, ne_eq, Int.natCast_eq_zero, Bool.toNat_eq_zero,
    Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at says
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := says
  obtain ⟨delay, blend, after⟩ := display read
  have pos : 0 < partsOf c.data := by unfold partsOf; split <;> omega
  have parts : (if pairOf c.data 22 != 0 then pairOf c.data 22 else 100) = partsOf c.data := by
    simp [partsOf, ite_not]
  rw [parts]
  have flag (n : Nat) : (n : Int) = 1 ↔ n = 1 := by omega
  exact ⟨png_elapsed pos delay, by simpa only [flag] using blend, by simpa using after⟩

/-- The fcTL fields and the quotient and signed remainder in apng_next. -/
theorem emitted_frame (any : Any) (s : State) {f : File} {data : Nat → Nat} (reads : Reads f data)
    {p : Nat} {c : Chunk} (here : Sees f c p) {l : Look} {first : Bool} {cs : List Chunk} {step : Step}
    (read : frame l first c.data cs = .ok step) {time parts : Nat} {blend gone : Int}
    (says : apngSaysDisplay any s (behind data p) time parts blend gone ≠ 0)
    {before next : Int} {count : Nat}
    (advance : next = before + pngTicks time parts - (count : Int) * period)
    (lo : -8388608 ≤ next) (hi : next < 8388608) :
    Emitted .png step before next (min 0xffffff count) := by
  refine ⟨_, (says_display any s reads here read says).1, ?_, ?_⟩
  · rw [carry advance lo hi]
    exact advance
  · rw [carry advance lo hi]
    rfl

end Kotsubu.Spec.Png.Moving
