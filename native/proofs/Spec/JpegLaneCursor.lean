import Spec.JpegLaneRows

/-! # The partial byte when a JPEG lane stops

Counting the data bytes locates the byte to fetch next. For a stop in
the middle of a byte, it also matters which file position supplied that
byte. A run and an escaped FF both supply one position for each data
byte. No part of a restart marker supplies one.
-/

namespace Kotsubu.Spec.Jpeg.Backward

open ScanPlaces ScanSame

/-- The byte at data index k has a witness in the file. -/
def Origin (f : File) (first k : Nat) (s : ScanPlaces.Scan) : Prop :=
  k < s.passed → ∃ p, first ≤ p ∧ p < f.size ∧ payload f first p = 1 ∧
    count f first p = k ∧ s.value = at0 f p

variable {f : File} {first k m : Nat} {s : ScanPlaces.Scan}

theorem Origin.run (seen : Origin f first k s) (h : Counted f first s)
    (reading : s.status = .reading) {n : Nat} (room : s.place + n ≤ f.size)
    (plain : ∀ j, j < n → at0 f (s.place + j) ≠ 0xff) :
    Origin f first k (s.run f k n) := by
  unfold Origin ScanPlaces.Scan.run
  dsimp only
  intro lt
  by_cases past : k < s.passed
  · rw [ite_eq_right (by omega)]
    exact seen past
  have offset : k - s.passed < n := by omega
  obtain ⟨cnt, ready⟩ := count_plain (n := k - s.passed) h.begun (h.ready reading)
    fun j hj => plain j (by omega)
  have begin := h.begun
  refine ⟨s.place + (k - s.passed), by omega, by omega, ?_, ?_, ?_⟩
  · unfold Boundary at ready
    simp [payload, plain _ offset, ready]
  · rw [cnt, h.bytes]
    omega
  · rw [ite_eq_left (by omega)]

theorem Origin.finish (seen : Origin f first k s) (h : Counted f first s)
    {next : Nat} (_lt : s.place < next) (room : next < f.size)
    (ff : at0 f s.place = 0xff) : Origin f first k (s.end f k next) := by
  unfold Origin ScanPlaces.Scan.end
  split
  · exact seen
  split
  · exact seen
  rename_i zero after
  dsimp only
  intro used
  by_cases just : s.passed = k
  · refine ⟨s.place, h.begun, by omega, ?_, h.bytes.trans just, ?_⟩
    · have eq : at0 f (s.place + 1) = 0 := by
        have same : next = s.place + 1 := by omega
        rw [← same]
        omega
      simp [payload, ff, eq]
    · rw [ite_eq_left just, ff]
  · rw [ite_eq_right just]
    exact seen (by omega)

theorem Origin.segment (seen : Origin f first k s) :
    Origin f first k (s.segment f m) := by
  unfold Origin ScanPlaces.Scan.segment
  dsimp only
  split
  · exact seen
  split <;> exact seen

/-- Convert an observation from the C program into a witness in f. -/
theorem origin {data : Nat → Nat} {any : ScanFollowed.Any} {t : ScanFollowed.State}
    (reads : ∀ i, i < f.size → data i = at0 f i)
    (byte : any.scanByte = k) (mark : any.mark = m) (smallK : k < 2 ^ 31) (smallM : m < 2 ^ 31)
    (small : f.size < 2 ^ 31) (inside : first ≤ f.size) (steps : Reaches f data any first t) :
    Origin f first k (scanOf t.saidScan) := by
  induction steps with
  | begin =>
    intro passed
    exact (Nat.not_lt_zero k passed).elim
  | step before does ih =>
    obtain ⟨h, fits⟩ := counted reads byte mark smallK smallM small inside before
    have place := fits.place
    cases does with
    | run n reading room plain =>
      rw [(run_same reads byte smallK fits reading room).1]
      apply ih.run h (by simp [scanOf, statusOf, reading]) (by simp only [scanOf]; omega)
      intro j lt
      simp only [scanOf]
      rw [← reads _ (by omega)]
      exact plain j lt
    | «end» next reading lt room fill no =>
      rw [(end_same reads byte smallK fits reading lt room).1]
      apply ih.finish h lt room
      simp only [scanOf]
      rw [← reads _ (by omega)]
      exact fill _ (Nat.le_refl _) lt
    | segment reached room =>
      rw [(segment_same reads mark smallM fits reached room).1]
      exact ih.segment

/-- info: 'Kotsubu.Spec.Jpeg.Backward.origin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms origin

end Kotsubu.Spec.Jpeg.Backward

namespace Kotsubu.Spec.Jpeg.WalkFollowed.Parallel

open TablesSame Backward ScanPlaces
open Broken (Scanned)
open Listed

variable {o : Order} {f : File} {input component : Nat → Nat} {first count pos : Nat}
  {seg : Segment} {final : Array Squares} {any : Any} {buf : ScanFollowed.Any}
  {j i : Nat} {t : ScanFollowed.State} {w : State} {d : ListData} {b : Window}

/-- The forward reader and the backward search identify the same file byte. -/
theorem Window.byte_at (scan : Scanned o f input buf pos)
    (load : b.Loaded f input pos) (within : i < b.used)
    {q : Nat} (inside : pos ≤ q) (atByte : payload f pos q = 1)
    (whereAt : Backward.count f pos q = b.skipped + i) :
    q < f.size ∧ byte b.data i = .ok (at0 f q) := by
  obtain ⟨a, u, m, k, mark, smallK, smallM, steps, passed, got⟩ := load i within
  obtain ⟨p, start, fits, actual, ix, value⟩ :=
    origin scan.reads k mark smallK smallM scan.small scan.inside steps passed
  have same := unique_byte start inside actual atByte (ix.trans whereAt.symm)
  subst q
  exact ⟨fits, got.trans (congrArg Except.ok value)⟩

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Window.byte_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Window.byte_at

/-- The same byte must be fetched when some of it is still in use.
    An aligned stop can resume at a marker and has no such obligation. -/
theorem Window.partial (scan : Scanned o f input buf pos)
    (load : b.Loaded f input pos) {bit stop q result : Nat} {marker : Bool}
    (fits : bit ≤ 8 * b.used) (part : bit % 8 ≠ 0)
    (back : Resumes f pos stop (b.used - bit / 8) (b.skipped + b.used) q result
      (if marker && bit % 8 == 0 then 1 else 0)) :
    result = q ∧ q < f.size ∧ payload f pos q = 1 ∧
    byte b.data (bit / 8) = .ok (at0 f result) ∧ input result = at0 f result := by
  have within : bit / 8 < b.used := by omega
  have eq : result = q := by
    rw [back.result_eq]
    simp [across, part]
  have range := back.range
  have sum := back.payloads
  obtain ⟨_, hit, _⟩ := back.next.resolve_left (by omega)
  obtain ⟨bound, same⟩ := Window.byte_at scan load within (q := q) (by omega) hit
    (by rw [← eq]; omega)
  subst result
  exact ⟨rfl, bound, hit, same, scan.reads q bound⟩

/-- Even a rejected speculative suffix cannot change the boundary
    represented by the last surviving block of the list. -/
theorem Chain.within {p q : Point} {bs : List Block}
    (chain : Chain o f input pos p bs q)
    (same : ∀ (k : Nat) (a : Block), bs[k]? = some a → a.trial.window = b)
    (empty : bs = [] → p.bit ≤ 8 * (b.skipped + b.used)) :
    q.bit ≤ 8 * (b.skipped + b.used) := by
  induction chain with
  | empty => exact empty rfl
  | @step p a bs q entry tail ih =>
    apply ih
    · intro k c found
      exact same (k + 1) c (by simpa using found)
    · intro _
      have last := entry.inside
      have atEnd : (a.after o p).bit = a.trial.endBit o a.kind := by
        unfold Block.after Point.next
        split <;> rfl
      have buffer := same 0 a (by simp)
      rw [atEnd, Trial.endBit, ← buffer]
      omega

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Window.partial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Window.partial
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Chain.within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chain.within

/-- What lanes_end must leave for the usual reader. The marker flag
    goes to place_before only at a byte boundary. If part of the first
    byte remains, fetching from the returned file position gives the
    original byte, even for a stuffed FF. -/
def Returned (f : File) (input : Nat → Nat) (pos : Nat) (ahead : ScanFollowed.State)
    (b : Window) (bit : Nat) (marker : Bool) (w : State) : Prop :=
  let stop := frontier (ScanSame.scanOf ahead.saidScan)
  let unused := b.used - bit / 8
  let keep := if marker && bit % 8 == 0 then (1 : Int) else 0
  bit ≤ 8 * b.used ∧ (∃ q, Rewound input pos stop stop unused q) ∧
  ∀ q, Rewound input pos stop stop unused q →
    let resume := BeforeFollowed.jpegBeforeResume default default input pos q keep
    Resumes f pos stop unused ahead.saidScan.passed q resume keep ∧
    Backward.count f pos resume = w.saidWalk.bit / 8 ∧ bit % 8 = w.saidWalk.bit % 8 ∧
    (bit % 8 ≠ 0 → resume = q ∧ q < f.size ∧ payload f pos q = 1 ∧
      byte b.data (bit / 8) = .ok (input resume))

variable {ahead : ScanFollowed.State}

theorem return_bit (scan : Scanned o f input buf pos) (load : b.Loaded f input pos)
    (forward : ScanSame.Reaches f input buf pos ahead)
    (ok : (ScanSame.scanOf ahead.saidScan).status = .reading ∨ (ScanSame.scanOf ahead.saidScan).status = .over)
    (suffix : ahead.saidScan.passed = b.skipped + b.used)
    {bit : Nat} (fits : bit ≤ 8 * b.used) (atBit : w.saidWalk.bit = 8 * b.skipped + bit)
    (marker : Bool) : Returned f input pos ahead b bit marker w := by
  obtain ⟨exist, next⟩ := handoff scan forward ok suffix fits atBit marker
  refine ⟨fits, exist, fun q steps => ?_⟩
  obtain ⟨back, place, offset⟩ := next q steps
  refine ⟨back, place, offset, fun partialByte => ?_⟩
  rw [suffix] at back
  obtain ⟨atQ, room, payloadByte, value, source⟩ := Window.partial scan load fits partialByte back
  exact ⟨atQ, room, payloadByte, value.trans (congrArg Except.ok source.symm)⟩

/-- A prefix of the list suffices, including the empty prefix when no
    speculative block was usable. The restart count, component, MCU,
    predictor words and byte position all refer to the same walk. -/
theorem Listed.returned {p : Point} {bs : List Block} {x y done : Int} {n : Nat}
    {value exit : Nat → Int}
    (order : OrderedScan f first count seg o final) (numbers : Numbers o component)
    (scan : Scanned o f input buf (firstData f first count))
    (load : d.window.Loaded f input (firstData f first count))
    (fit : d.window.skipped + d.window.used < 2 ^ 31)
    (bit : p.bit = d.bit i) (part : p.part < o.kinds.length)
    (size : p.units * o.kinds.length + p.part + bs.length = n * o.kinds.length)
    (items : ∀ k a, bs[k]? = some a → Observation o d (i + k) a ∧
      a.trial.part = (p.part + k) % o.kinds.length ∧ Buffered o d j (i + k) a.kind)
    (empty : bs = [] → p.bit ≤ 8 * (d.window.skipped + d.window.used))
    (room : x + n ≤ o.across) (line : y < o.down) (left : o.interval = 0 ∨ done + n ≤ o.interval)
    (here : p.Here x y done w) (path : Path o component any f input buf (firstData f first count) j t w)
    (writes : Row.Adds component (low w) value bs)
    (kept : Row.Carries component (low w) value exit bs)
    (forward : ScanSame.Reaches f input buf (firstData f first count) ahead)
    (ok : (ScanSame.scanOf ahead.saidScan).status = .reading ∨ (ScanSame.scanOf ahead.saidScan).status = .over)
    (suffix : ahead.saidScan.passed = d.window.skipped + d.window.used) (marker : Bool) :
    let next := bs.foldl (Block.read o component any) w
    let stop : Point := ⟨d.bit (i + bs.length), 0, n⟩
    Chain o f input (firstData f first count) p bs stop ∧ stop.Here x y done next ∧
      Path o component any f input buf (firstData f first count) j t next ∧
      (∀ channel, exit channel % 65536 = low next channel) ∧
      Returned f input (firstData f first count) ahead d.window
        (bitOf d.wide (d.word (i + bs.length))) marker next := by
  obtain ⟨q, chain, atBit, atEnd, units⟩ := verified order numbers scan load fit bit part size
    items room line left here path
  have within := chain.within (fun k a found => (items k a found).1.buffer) empty
  rcases q with ⟨stop, last, total⟩
  dsimp only at atBit atEnd units
  subst stop last total
  obtain ⟨there, reached, _⟩ := chain.group order.right numbers rfl room line left here path
  refine ⟨chain, there, reached, chain.predictors order.right numbers rfl room line left here path writes kept,
    return_bit scan load forward ok suffix ?_ ?_ marker⟩
  · simp only [ListData.bit] at within
    omega
  · rw [there.bit]
    simp [ListData.bit, Nat.add_comm]

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.return_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms return_bit
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Listed.returned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Listed.returned

end Kotsubu.Spec.Jpeg.WalkFollowed.Parallel
