import Spec.JpegOrder
import Spec.JpegReady
import Spec.JpegScanSame

/-! # Where the reader refuses a scan, the file isn't valid

Two programs in C follow the reader: jpeg-scan.h goes through the bytes of the file, and jpeg-walk.h through the
squares. CBMC proves that the reader only stops in one of four cases (BROKEN_BITS, BROKEN_REST, BROKEN_MARKER and
BROKEN_FILE of native/proofs/memory/jpeg-squares.h), if it goes on up to there like `Both`. A valid file has none of
them. -/

namespace Kotsubu.Spec.Jpeg.Broken

open ScanPlaces (at0 bytes Follows byte_at)
open WalkFollowed (Order Stand There Numbers)

/- ---- The bytes of the segments ---- -/

theorem bytes_length (l : List File) : (bytes l).length = (l.map (·.size)).sum := by
  induction l with
  | nil => rfl
  | cons data l ih =>
    rw [show data :: l = [data] ++ l from rfl, ScanPlaces.bytes_append, List.length_append, ih, ScanPlaces.bytes_one, List.length_map, Array.length_toList, List.singleton_append, List.map_cons, List.sum_cons]
    rfl

theorem base_bytes (o : Order) (j : Nat) : o.base j = 8 * (bytes (o.segments.take j)).length := by
  rw [bytes_length]
  rfl

theorem byte_ok {f : File} {i b : Nat} (h : byte f i = .ok b) : i < f.size ∧ at0 f i = b := by
  unfold byte at h
  split at h
  · next lt =>
    rw [Except.ok.injEq] at h
    exact ⟨lt, by simp [at0, lt, h]⟩
  · cases h

section
variable {f : File} {segments : List File} {stop k m : Nat} {s : ScanPlaces.Scan}

/-- No more bytes have passed than the segments up to this one have. At a marker, it's all of them. -/
theorem follows_passed (h : Follows f segments stop k m s) : s.marks < segments.length ∧ s.passed ≤ (bytes (segments.take (s.marks + 1))).length ∧
    (s.status = .marker → s.passed = (bytes (segments.take (s.marks + 1))).length ∧
      (at0 f s.place < 0xd0 ∨ 0xd7 < at0 f s.place → s.marks + 1 = segments.length)) := by
  have parts : ∀ (done : List File) (last : File) (others : List File), (done ++ last :: others).take (done.length + 1) = done ++ [last] := by
    intro done last others
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left]
    simp
  unfold Follows at h
  split at h
  · next reading =>
    obtain ⟨done, last, others, now, next, fuel, most, split, known, _, coded, _⟩ := h
    obtain ⟨more, all⟩ := ScanPlaces.coded_prefix coded
    rw [known.marks, known.passed, split, parts, ScanPlaces.bytes_append, all]
    refine ⟨by simp, by simp only [List.length_append]; omega, fun other => ?_⟩
    rw [reading] at other
    cases other
  · obtain ⟨done, last, others, next, most, split, known, _, found, rest_ok⟩ := h
    rw [known.marks, known.passed, split, parts, ScanPlaces.bytes_append]
    refine ⟨by simp, Nat.le_refl _, fun _ => ⟨rfl, fun final => ?_⟩⟩
    unfold ScanPlaces.rest at rest_ok
    simp only [found, bind, Except.bind, final, ite_true, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.cons.injEq, true_and] at rest_ok
    rw [← rest_ok.1]
    simp
  · next over =>
    obtain ⟨done, last, split, known, _⟩ := h
    rw [known.marks, known.passed, split, parts, ScanPlaces.bytes_append]
    refine ⟨by simp, Nat.le_refl _, fun other => ?_⟩
    rw [over] at other
    cases other
  · exact h.elim

theorem skip_ends : ∀ (most i : Nat) (r : Nat × Nat), skipFill f i most = .ok r → ∃ j, i ≤ j ∧ j < f.size ∧ at0 f j ≠ 0xff
  | 0, _, _, h => by simp [skipFill, missing] at h
  | most + 1, i, r, h => by
    rw [skipFill] at h
    cases one : byte f i with
    | error => simp [one, bind, Except.bind] at h
    | ok b =>
      obtain ⟨lt, value⟩ := byte_ok one
      simp only [one, bind, Except.bind] at h
      split at h
      · obtain ⟨j, le, inside, no⟩ := skip_ends most (i + 1) r h
        exact ⟨j, by omega, inside, no⟩
      · next no => exact ⟨i, Nat.le_refl i, lt, by rw [value]; exact no⟩

theorem marker_ends {i : Nat} {r : Nat × Nat} (h : marker f i = .ok r) : ∃ j, i ≤ j ∧ j < f.size ∧ at0 f j ≠ 0xff := by
  unfold marker at h
  simp only [ReadFacts.bind_ok] at h
  obtain ⟨_, _, _, _, skipped, more, _⟩ := h
  obtain ⟨j, le, inside, no⟩ := skip_ends _ _ _ more
  exact ⟨j, by omega, inside, no⟩

/-- In front of a segment's end, there is another byte that isn't FF. -/
theorem follows_more (h : Follows f segments stop k m s) (reading : s.status = .reading) : ∃ j, s.place ≤ j ∧ j < f.size ∧ at0 f j ≠ 0xff := by
  unfold Follows at h
  rw [reading] at h
  obtain ⟨done, last, others, now, next, fuel, most, _, _, _, coded, rest_ok⟩ := h
  cases fuel with
  | zero => simp [entropyCoded, missing] at coded
  | succ fuel =>
    rw [entropyCoded] at coded
    cases one : byte f s.place with
    | error => simp [one, bind, Except.bind] at coded
    | ok b =>
      obtain ⟨lt, value⟩ := byte_ok one
      simp only [one, bind, Except.bind] at coded
      split at coded
      · next no => exact ⟨s.place, Nat.le_refl _, lt, by rw [value]; exact no⟩
      · cases two : byte f (s.place + 1) with
        | error => simp [two] at coded
        | ok c =>
          obtain ⟨lt', value'⟩ := byte_ok two
          simp only [two] at coded
          split at coded
          · next zero => exact ⟨s.place + 1, by omega, lt', by rw [value', zero]; decide⟩
          · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at coded
            unfold ScanPlaces.rest at rest_ok
            simp only [ReadFacts.bind_ok] at rest_ok
            obtain ⟨_, found, _⟩ := rest_ok
            rw [← coded.2] at found
            exact marker_ends found
end

/- ---- Both programs ---- -/

/-- The file of a valid scan, whose data begins at place i. `any` stands for any byte and any marker. -/
structure Scanned (o : Order) (f : File) (data : Nat → Nat) (any : ScanFollowed.Any) (i : Nat) : Prop where
  reads : ∀ i, i < f.size → data i = at0 f i
  byte : ∃ k, any.scanByte = (k : Nat) ∧ k < 2 ^ 31
  mark : ∃ m, any.mark = (m : Nat) ∧ m < 2 ^ 31
  small : f.size < 2 ^ 31
  inside : i ≤ f.size
  coded : ∃ stop most, allCoded f i 0 most = .ok (o.segments, stop)

/-- What the reader does in a scan: it fetches bytes, goes from square to square, and at a restart marker both programs go
    to the next segment (SAYS_RESTART). The number is that of the segment. -/
inductive Both (o : Order) (component : Nat → Nat) (any : WalkFollowed.Any) (f : File) (data : Nat → Nat) (bytes : ScanFollowed.Any) (i : Nat) :
    Nat → ScanFollowed.State → WalkFollowed.State → Prop where
  | begin (t : ScanFollowed.State) (s : WalkFollowed.State) : Both o component any f data bytes i 0 (ScanFollowed.jpegSaysScan bytes t i) (WalkFollowed.jpegSaysFirst any s)
  | run {j t s} (n : Nat) (before : Both o component any f data bytes i j t s) (reading : t.saidScan.status = 0) (room : n ≤ f.size - t.saidScan.at)
      (plain : ∀ j, j < n → data (t.saidScan.at + j) ≠ 0xff) : Both o component any f data bytes i j (ScanFollowed.jpegSaysRun bytes t data f.size n) s
  | end {j t s} (next : Nat) (before : Both o component any f data bytes i j t s) (reading : t.saidScan.status = 0) (lt : t.saidScan.at < next) (room : next < f.size)
      (fill : ∀ j, t.saidScan.at ≤ j → j < next → data j = 0xff) (no : data next ≠ 0xff) :
      Both o component any f data bytes i j (ScanFollowed.jpegSaysEnd bytes t data f.size next) s
  | walk {j t s s'} (before : Both o component any f data bytes i j t s) (goes : WalkFollowed.Goes o component any j s j s') : Both o component any f data bytes i j t s'
  | restart {j t s} (before : Both o component any f data bytes i j t s) (reached : t.saidScan.status = 1) (room : t.saidScan.at < f.size)
      (part : s.saidWalk.part = 0) (done : s.saidWalk.done = o.interval) (some : 0 < o.interval) (more : s.saidWalk.y * o.across + s.saidWalk.x < o.across * o.down) :
      Both o component any f data bytes i (j + 1) (ScanFollowed.jpegSaysSegment bytes t data f.size)
        (WalkFollowed.jpegSaysRestart any s o.interval (8 * (ScanFollowed.jpegSaysSegment bytes t data f.size).saidScan.passed % 2 ^ 64))

section
variable {o : Order} {final : Array Squares} {component : Nat → Nat} {any : WalkFollowed.Any} {f : File} {data : Nat → Nat} {any' : ScanFollowed.Any} {i j : Nat}
  {t : ScanFollowed.State} {s : WalkFollowed.State}

/-- The program for the bytes, with what it knows -/
theorem scan_follows (scanned : Scanned o f data any' i) (h : ScanSame.Reaches f data any' i t) :
    ∃ stop k m, Follows f o.segments stop k m (ScanSame.scanOf t.saidScan) := by
  obtain ⟨k, byte, k_small⟩ := scanned.byte
  obtain ⟨m, mark, m_small⟩ := scanned.mark
  obtain ⟨stop, most, valid⟩ := scanned.coded
  exact ⟨stop, k, m, (ScanSame.reaches_follows scanned.reads byte mark k_small m_small scanned.small scanned.inside valid h).1⟩

theorem marker_same {n : Int} (h : n = 1) : ScanSame.statusOf n = .marker := by subst h; rfl

/-- At a marker, the segment has as many bytes as the definition says. -/
theorem marker_base (scanned : Scanned o f data any' i) (h : ScanSame.Reaches f data any' i t) (reached : t.saidScan.status = 1) (marks : t.saidScan.marks = j) :
    8 * t.saidScan.passed = o.base (j + 1) := by
  obtain ⟨stop, k, m, follows⟩ := scan_follows scanned h
  have := ((follows_passed follows).2.2 (marker_same reached)).1
  rw [base_bytes, ← marks]
  exact congrArg (8 * ·) this

/-- Behind a restart marker of the definition, the bytes go on. -/
theorem segment_marks (scanned : Scanned o f data any' i) (h : ScanSame.Reaches f data any' i t) (reached : t.saidScan.status = 1) (room : t.saidScan.at < f.size)
    (marks : t.saidScan.marks = j) (more : j + 1 < o.segments.length) :
    (ScanFollowed.jpegSaysSegment any' t data f.size).saidScan.marks = j + 1 ∧
    (ScanFollowed.jpegSaysSegment any' t data f.size).saidScan.passed = t.saidScan.passed := by
  obtain ⟨m, mark, m_small⟩ := scanned.mark
  obtain ⟨k, byte, k_small⟩ := scanned.byte
  obtain ⟨stop, most, valid⟩ := scanned.coded
  obtain ⟨follows, fits⟩ := ScanSame.reaches_follows scanned.reads byte mark k_small m_small scanned.small scanned.inside valid h
  have same := (ScanSame.segment_same scanned.reads mark m_small fits reached room).1
  have after := ScanPlaces.segment_follows follows (marker_same reached)
  have last := ((follows_passed follows).2.2 (marker_same reached)).2
  have between : ¬(at0 f (ScanSame.scanOf t.saidScan).place < 0xd0 ∨ 0xd7 < at0 f (ScanSame.scanOf t.saidScan).place) := by
    intro final
    have := last final
    have : (ScanSame.scanOf t.saidScan).marks = j := marks
    omega
  have order : at0 f (ScanSame.scanOf t.saidScan).place = 0xd0 + (ScanSame.scanOf t.saidScan).marks % 8 := by
    apply Classical.byContradiction
    intro other
    unfold ScanPlaces.Scan.segment at after
    simp only [between, other, ite_false, ne_eq, not_false_eq_true, ite_true] at after
    exact after
  have shown : (ScanPlaces.Scan.segment f m (ScanSame.scanOf t.saidScan)).marks = (ScanSame.scanOf t.saidScan).marks + 1 ∧
      (ScanPlaces.Scan.segment f m (ScanSame.scanOf t.saidScan)).passed = (ScanSame.scanOf t.saidScan).passed := by
    unfold ScanPlaces.Scan.segment
    simp only [between, ite_false]
    rw [ite_eq_right (show ¬(at0 f (ScanSame.scanOf t.saidScan).place ≠ 0xd0 + (ScanSame.scanOf t.saidScan).marks % 8) by simp [order])]
    exact ⟨rfl, rfl⟩
  rw [← same] at shown
  exact ⟨by rw [← marks]; exact shown.1, shown.2⟩

/-- Between the last square in front of a restart marker and the marker: the number of the square, and a next segment -/
theorem at_interval (right : o.Right final) {l : Nat} {now : File} {memory : Memory} (stand : Stand o j l now memory) (there : There o component j l memory s)
    (part : s.saidWalk.part = 0) (done : s.saidWalk.done = o.interval) (some : 0 < o.interval) : l = (o.now j).length ∧ l / o.kinds.length = o.n := by
  have n_eq : o.n = o.interval := by unfold Order.n; rw [ite_eq_right (by omega)]
  have h1 := there.part
  have h2 := there.done
  have split := Nat.div_add_mod l o.kinds.length
  have count : l / o.kinds.length = o.n := by omega
  rw [show l % o.kinds.length = 0 by omega, count, Nat.mul_comm, Nat.add_zero] at split
  have length := stand.length
  have most := WalkFollowed.now_length right j
  have := Nat.mul_le_mul_right o.kinds.length (Nat.min_le_left o.n (o.units.length - j * o.n))
  exact ⟨by omega, count⟩

/-- The same behind the last row -/
theorem at_last (right : o.Right final) {l : Nat} {now : File} {memory : Memory} (stand : Stand o j l now memory) (there : There o component j l memory s)
    (part : s.saidWalk.part = 0) (row : s.saidWalk.y = o.down) : l = (o.now j).length := by
  have blocks := right.blocks
  have mcu := there.mcu
  have column := there.column.1
  have h1 := there.part
  have split := Nat.div_add_mod l o.kinds.length
  rw [show l % o.kinds.length = 0 by omega, Nat.mul_comm, Nat.add_zero] at split
  have all : o.units.length ≤ j * o.n + l / o.kinds.length := by
    rw [right.count]
    apply Int.ofNat_le.mp
    rw [← mcu, row, Int.natCast_mul, Int.mul_comm (o.across : Int)]
    omega
  have length := stand.length
  rw [WalkFollowed.now_length right] at length ⊢
  have fewer := Nat.le_of_mul_le_mul_right (show l / o.kinds.length * o.kinds.length ≤ min o.n (o.units.length - j * o.n) * o.kinds.length by rw [split]; exact length) blocks
  have tight : min o.n (o.units.length - j * o.n) = l / o.kinds.length := by
    generalize l / o.kinds.length = units at all fewer ⊢
    omega
  rw [tight]
  exact split.symm

/-- Both programs are on the way of the definition, in the same segment. -/
theorem both_right (right : o.Right final) (numbers : Numbers o component) (scanned : Scanned o f data any' i) (h : Both o component any f data any' i j t s) :
    WalkFollowed.Reaches o component any j s ∧ ScanSame.Reaches f data any' i t ∧ t.saidScan.marks = j := by
  induction h with
  | begin t s => exact ⟨.begin s, ScanSame.begin_right any' t i ▸ .begin, rfl⟩
  | @run _ t _ n _ reading room plain ih =>
    refine ⟨ih.1, .step ih.2.1 (.run t n reading room plain), ?_⟩
    rw [← ih.2.2]
    unfold ScanFollowed.jpegSaysRun
    split
    · rfl
    · split <;> rfl
  | @«end» _ t _ next _ reading lt room fill no ih =>
    refine ⟨ih.1, .step ih.2.1 (.end t next reading lt room fill no), ?_⟩
    rw [← ih.2.2]
    unfold ScanFollowed.jpegSaysEnd
    repeat' split
    all_goals rfl
  | walk _ goes ih => exact ⟨.step ih.1 goes, ih.2⟩
  | @restart j t s _ reached room part done some more ih =>
    obtain ⟨walk, scan, marks⟩ := ih
    obtain ⟨l, now, memory, stand, there⟩ := WalkFollowed.reaches_right right numbers walk
    obtain ⟨whole, count⟩ := at_interval right stand there part done some
    subst whole
    have behind : (j + 1) * o.n < o.units.length := by
      have mcu := there.mcu
      rw [count] at mcu
      rw [right.count, Nat.add_mul, Nat.one_mul]
      rw [mcu] at more
      exact Int.ofNat_lt.mp (by rw [Int.natCast_mul o.across]; exact more)
    obtain ⟨data', stand'⟩ := WalkFollowed.stand_restart right stand behind
    have next : j + 1 < o.segments.length := (List.getElem?_eq_some_iff.mp stand'.segment).1
    obtain ⟨marks', passed⟩ := segment_marks scanned scan reached room marks next
    refine ⟨?_, .step scan (.segment t reached room), marks'⟩
    rw [passed, marker_base scanned scan reached marks]
    exact .step walk (.restart part done some more)

/-- **In a valid scan, neither program finds a fault, and the reader has no reason to stop.** -/
theorem never_broken (right : o.Right final) (numbers : Numbers o component) (scanned : Scanned o f data any' i) (h : Both o component any f data any' i j t s) :
    s.saidWalk.status = 0 ∧ t.saidScan.status ≠ 3 ∧
    -- BROKEN_BITS
    ¬(t.saidScan.status = 1 ∧ (s.saidWalk.bit + (2 ^ 64 - 8 * t.saidScan.passed) + (2 ^ 64 - 1)) % 2 ^ 64 < 2 ^ 31) ∧
    -- BROKEN_REST
    ¬((s.saidWalk.part = 0 ∧ ((o.interval ≠ 0 ∧ s.saidWalk.done = o.interval) ∨ s.saidWalk.y = o.down)) ∧
      (8 * t.saidScan.passed + (2 ^ 64 - s.saidWalk.bit) + (2 ^ 64 - 8)) % 2 ^ 64 < 2 ^ 31) ∧
    -- BROKEN_MARKER
    ¬((s.saidWalk.part = 0 ∧ ((o.interval ≠ 0 ∧ s.saidWalk.done = o.interval) ∨ s.saidWalk.y = o.down)) ∧ s.saidWalk.y < o.down ∧ s.saidWalk.x < o.across ∧
      t.saidScan.status = 1 ∧ (at0 f t.saidScan.at < 0xd0 ∨ 0xd7 < at0 f t.saidScan.at)) ∧
    -- BROKEN_FILE
    ¬(t.saidScan.status = 0 ∧ ∀ j, t.saidScan.at ≤ j → j < f.size → data j = 0xff) := by
  obtain ⟨walk, scan, marks⟩ := both_right right numbers scanned h
  obtain ⟨l, now, memory, stand, there⟩ := WalkFollowed.reaches_right right numbers walk
  obtain ⟨stop, k, m, follows⟩ := scan_follows scanned scan
  have base := WalkFollowed.base_next stand.segment
  have most := (follows_passed follows).2.1
  have most : 8 * t.saidScan.passed ≤ o.base (j + 1) := by rw [base_bytes, ← marks]; exact Nat.mul_le_mul_left 8 most
  have bit := there.bit
  -- No file is so large that one of the differences could overflow.
  have room : o.base (j + 1) < 2 ^ 34 := by
    obtain ⟨_, _, coded⟩ := scanned.coded
    have size := WalkFollowed.allCoded_size _ _ _ _ _ coded
    have last := WalkFollowed.base_most o (j + 1)
    have small := scanned.small
    have all : o.base o.segments.length = 8 * (o.segments.map (·.size)).sum := by unfold Order.base; rw [List.take_length]
    omega
  have inside := WalkFollowed.stand_bit right _ _ _ (Nat.add_sub_cancel' stand.length) stand
  have whole : s.saidWalk.part = 0 ∧ ((o.interval ≠ 0 ∧ s.saidWalk.done = o.interval) ∨ s.saidWalk.y = o.down) → l = (o.now j).length := by
    rintro ⟨part, ⟨some, done⟩ | row⟩
    · exact (at_interval right stand there part done (by omega)).1
    · exact at_last right stand there part row
  refine ⟨there.going, fun wrong => ?_, ?_, ?_, ?_, ?_⟩
  · have : (ScanSame.scanOf t.saidScan).status = .wrong := by simp [ScanSame.scanOf, wrong, ScanSame.statusOf]
    unfold Follows at follows
    rw [this] at follows
    exact follows
  · rintro ⟨reached, over⟩
    have := marker_base scanned scan reached marks
    omega
  · rintro ⟨ended, rest⟩
    have := whole ended
    subst this
    have := (WalkFollowed.stand_last right stand).1
    omega
  · rintro ⟨ended, row, column, reached, final⟩
    have := whole ended
    subst this
    obtain ⟨part, ⟨some, done⟩ | last⟩ := ended
    · have count := (at_interval right stand there part done (by omega)).2
      have behind : (j + 1) * o.n < o.units.length := by
        have mcu := there.mcu
        rw [count] at mcu
        rw [right.count, Nat.add_mul, Nat.one_mul]
        have rows : (s.saidWalk.y + 1) * (o.across : Int) ≤ o.down * o.across := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        rw [Int.add_mul, Int.one_mul] at rows
        exact Int.ofNat_lt.mp (by rw [← mcu, Int.natCast_mul o.across, Int.mul_comm (o.across : Int)]; omega)
      obtain ⟨data', stand'⟩ := WalkFollowed.stand_restart right stand behind
      have next : j + 1 < o.segments.length := (List.getElem?_eq_some_iff.mp stand'.segment).1
      have := ((follows_passed follows).2.2 (marker_same reached)).2 final
      have : (ScanSame.scanOf t.saidScan).marks = j := marks
      omega
    · omega
  · rintro ⟨reading, fill⟩
    obtain ⟨j, le, lt, no⟩ := follows_more follows (by simp [ScanSame.scanOf, reading, ScanSame.statusOf])
    exact no (by rw [← scanned.reads j lt]; exact fill j le lt)
end

/-- info: 'Kotsubu.Spec.Jpeg.Broken.never_broken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms never_broken

end Kotsubu.Spec.Jpeg.Broken
