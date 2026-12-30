import Spec.JpegLaneWindow
import Spec.JpegResume

/-! # Reading some of a scan in lanes and some in order

A lane can look arbitrarily far ahead of the walk. Only an accepted
block advances the walk. Its window can change at every block. The
program may give up at any such boundary and finish the scan in order.
-/

namespace Kotsubu.Spec.Jpeg.WalkFollowed.Parallel

open TablesSame
open Broken (Both Scanned)

variable {f : File} {input component : Nat → Nat} {first count : Nat} {seg : Segment}
  {o : Order} {final : Array Squares} {any : Any} {buf : ScanFollowed.Any}
  {a : Trial} {j i : Nat} {t : ScanFollowed.State} {w : State}

/-- Only what has to be checked at the point the block is accepted.
    The decoder of this window does not consult the ordinary walk. -/
structure Accepted (o : Order) (f : File) (input : Nat → Nat) (pos : Nat) (w : State)
    (a : Trial) (i : Nat) : Prop where
  loaded : a.window.Loaded f input pos
  here : w.saidWalk.bit = a.beginBit
  part : w.saidWalk.part = a.part
  kind : o.kinds[a.part]? = some i
  column : w.saidWalk.x < o.across
  row : w.saidWalk.y < o.down
  left : o.interval = 0 ∨ w.saidWalk.done < o.interval
  finished : (a.square o i).status = .complete
  inside : (a.square o i).bit ≤ 8 * a.window.used

theorem Accepted.complete {pos : Nat} (h : Accepted o f input pos w a i)
    (scan : Scanned o f input buf pos) : Complete o a i :=
  ⟨h.kind, Window.alike scan h.loaded, h.finished, h.inside⟩

/-- The program reports its running sum in 32 bits. The difference
    that the slot contributes is relative to zero, even for a part
    which has already occurred in this MCU. -/
theorem Accepted.block (h : Accepted o f input (firstData f first count) w a i)
    (order : OrderedScan f first count seg o final) (numbers : Numbers o component)
    (scan : Scanned o f input buf (firstData f first count))
    (prior : Both o component any f input buf (firstData f first count) j t w) :
    let next := a.take o component any w i
    ∃ p, Known o component final w next (stream o.segments) w.saidWalk.bit a.part i p ∧
      (∀ k, 0 < k → k < 64 → (cell final p)[k]? = some ((a.square o i).levels k)) ∧
      Both o component any f input buf (firstData f first count) j t next := by
  obtain ⟨_, _, _, stand, _⟩ := reaches_right order.right numbers (Broken.both_right order.right numbers scan prior).1
  obtain ⟨_, _, p, -, -, known, next⟩ :=
    order.square numbers scan prior stand.segment (stream_alike stand.segment)
      (start := w.saidWalk.bit) rfl h.part h.kind h.column h.row h.left
  have complete := h.complete scan
  dsimp only
  rw [complete.same_step h.here]
  refine ⟨p, known, ?_, next⟩
  intro k pos lt
  have value := known.levels k pos lt
  rw [h.here, complete.stream_square] at value
  simp only [Places.State.shift] at value
  with_reducible exact value

/-- Byte reads here track the logical scan. The data of the lane
    itself comes from a separate forward read in Accepted.loaded.
    An ordinary step includes a row end and a return to single blocks. -/
inductive Path (o : Order) (component : Nat → Nat) (any : Any) (f : File) (input : Nat → Nat)
    (buf : ScanFollowed.Any) (pos : Nat) : Nat → ScanFollowed.State → State → Prop where
  | begin (t : ScanFollowed.State) (s : State) :
      Path o component any f input buf pos 0 (ScanFollowed.jpegSaysScan buf t pos) (jpegSaysFirst any s)
  | run {j : Nat} {t : ScanFollowed.State} {w : State} (n : Nat) (before : Path o component any f input buf pos j t w)
      (reading : t.saidScan.status = 0) (room : n ≤ f.size - t.saidScan.at)
      (plain : ∀ k, k < n → input (t.saidScan.at + k) ≠ 0xff) :
      Path o component any f input buf pos j (ScanFollowed.jpegSaysRun buf t input f.size n) w
  | escape {j : Nat} {t : ScanFollowed.State} {w : State} (next : Nat) (before : Path o component any f input buf pos j t w)
      (reading : t.saidScan.status = 0) (lt : t.saidScan.at < next) (room : next < f.size)
      (fill : ∀ k, t.saidScan.at ≤ k → k < next → input k = 0xff) (no : input next ≠ 0xff) :
      Path o component any f input buf pos j (ScanFollowed.jpegSaysEnd buf t input f.size next) w
  | ordinary {j : Nat} {t : ScanFollowed.State} {w u : State} (before : Path o component any f input buf pos j t w)
      (step : Goes o component any j w j u) : Path o component any f input buf pos j t u
  | lane {j : Nat} {t : ScanFollowed.State} {w : State} {a : Trial} {i : Nat} (before : Path o component any f input buf pos j t w)
      (use : Accepted o f input pos w a i) :
      Path o component any f input buf pos j t (a.take o component any w i)
  | restart {j : Nat} {t : ScanFollowed.State} {w : State} (before : Path o component any f input buf pos j t w)
      (reached : t.saidScan.status = 1) (room : t.saidScan.at < f.size)
      (part : w.saidWalk.part = 0) (done : w.saidWalk.done = o.interval) (some : 0 < o.interval)
      (more : w.saidWalk.y * o.across + w.saidWalk.x < o.across * o.down) :
      Path o component any f input buf pos (j + 1) (ScanFollowed.jpegSaysSegment buf t input f.size)
        (jpegSaysRestart any w o.interval (8 * (ScanFollowed.jpegSaysSegment buf t input f.size).saidScan.passed % 2 ^ 64))

theorem Path.ordered (path : Path o component any f input buf (firstData f first count) j t w)
    (order : OrderedScan f first count seg o final) (numbers : Numbers o component)
    (scan : Scanned o f input buf (firstData f first count)) :
    Both o component any f input buf (firstData f first count) j t w := by
  induction path with
  | begin t s => exact .begin t s
  | run n _ reading room plain ih => exact .run n ih reading room plain
  | escape next _ reading lt room fill no ih => exact .end next ih reading lt room fill no
  | ordinary _ step ih => exact .walk ih step
  | lane _ use ih => exact (use.block order numbers scan ih).choose_spec.2.2
  | restart _ reached room part done some more ih => exact .restart ih reached room part done some more

theorem Path.end_position (path : Path o component any f input buf (firstData f first count) j t w)
    (order : OrderedScan f first count seg o final) (numbers : Numbers o component)
    (scan : Scanned o f input buf (firstData f first count))
    {result : Int} {pos : Nat} (report : Reported o t w result pos) :
    result = 0 ∧ j + 1 = o.segments.length ∧
    8 * ((w.saidWalk.bit + 7) / 8) = o.base o.segments.length ∧
    t.saidScan.passed = (ScanPlaces.bytes o.segments).length ∧ pos = seek f f.size (firstData f first count) :=
  picture_end order numbers scan (path.ordered order numbers scan) report

open Backward in
/-- After a turn the window is the suffix of the data loaded so far.
    place_before is asked to undo exactly the whole bytes not consumed,
    counting the byte containing a partial code as unused. The next
    ordinary fetch therefore begins at the right byte and bit. -/
theorem handoff {pos : Nat} {ahead : ScanFollowed.State}
    (scan : Scanned o f input buf pos) (forward : ScanSame.Reaches f input buf pos ahead)
    (ok : (ScanSame.scanOf ahead.saidScan).status = .reading ∨ (ScanSame.scanOf ahead.saidScan).status = .over)
    {b : Window} {bit : Nat} (suffix : ahead.saidScan.passed = b.skipped + b.used)
    (fits : bit ≤ 8 * b.used) (atBit : w.saidWalk.bit = 8 * b.skipped + bit) (marker : Bool) :
    let stop := frontier (ScanSame.scanOf ahead.saidScan)
    let unused := b.used - bit / 8
    let keep := if marker && bit % 8 == 0 then (1 : Int) else 0
    (∃ q, Rewound input pos stop stop unused q) ∧
      ∀ q, Rewound input pos stop stop unused q →
        let resume := BeforeFollowed.jpegBeforeResume default default input pos q keep
        Resumes f pos stop unused ahead.saidScan.passed q resume keep ∧
        Backward.count f pos resume = w.saidWalk.bit / 8 ∧ bit % 8 = w.saidWalk.bit % 8 := by
  obtain ⟨_, byte, small⟩ := scan.byte
  obtain ⟨_, mark, few⟩ := scan.mark
  have enough : b.used - bit / 8 ≤ ahead.saidScan.passed := by omega
  obtain ⟨exists_search, good⟩ :=
    resume_at_file scan.reads byte mark small few scan.small scan.inside forward ok enough
      (if marker && bit % 8 == 0 then 1 else 0)
  refine ⟨exists_search, fun q rewound => ?_⟩
  have r := good q rewound
  have sum := r.payloads
  refine ⟨r, ?_, ?_⟩ <;> omega

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Accepted.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Accepted.block
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Path.end_position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Path.end_position

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.handoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms handoff

end Kotsubu.Spec.Jpeg.WalkFollowed.Parallel
