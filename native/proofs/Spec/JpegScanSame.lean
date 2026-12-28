import Spec.JpegScanPlaces
import Spec.JpegScanFollowed

/-! # The program in C that follows a JPEG scan has the bytes of the definition

The proofs of jpeg-bits.h and jpeg-lanes.h use a program of their own
(native/proofs/memory/jpeg-scan.h). JpegScanFollowed.lean is a translation of it. Here, each of its
steps is one of JpegScanPlaces.lean. So what it says about byte k and marker m of a scan is right,
in whatever way the readers cut the scan into steps.

`Does` has the conditions of each step in the form in which CBMC proves them. -/

namespace Kotsubu.Spec.Jpeg.ScanSame

open ScanPlaces ScanFollowed

def statusOf (n : Int) : Status := if n = 0 then .reading else if n = 1 then .marker else if n = 2 then .over else .wrong

def scanOf (s : SaidScan) : Scan :=
  { place := s.at, passed := s.passed, first := s.first, marks := s.marks, marked := s.marked, value := s.value.toNat, status := statusOf s.status }

/-- The numbers of the program in a file: none of them can overflow. -/
structure Fits (f : File) (s : SaidScan) : Prop where
  small : f.size < 2 ^ 31
  place : s.at ≤ f.size
  passed : s.passed ≤ s.at
  marks : s.marks ≤ s.at

/-- What the readers do, with what CBMC proves about it. `any` stands for any byte and any marker. -/
inductive Does (f : File) (data : Nat → Nat) (any : Any) : State → State → Prop where
  | run (s : State) (n : Nat) (reading : s.saidScan.status = 0) (room : n ≤ f.size - s.saidScan.at)
      (plain : ∀ j, j < n → data (s.saidScan.at + j) ≠ 0xff) : Does f data any s (jpegSaysRun any s data f.size n)
  | end (s : State) (next : Nat) (reading : s.saidScan.status = 0) (lt : s.saidScan.at < next) (room : next < f.size)
      (fill : ∀ j, s.saidScan.at ≤ j → j < next → data j = 0xff) (no : data next ≠ 0xff) : Does f data any s (jpegSaysEnd any s data f.size next)
  | segment (s : State) (reached : s.saidScan.status = 1) (room : s.saidScan.at < f.size) : Does f data any s (jpegSaysSegment any s data f.size)

/-- The program begins at place i. -/
def begin (i : Nat) : State := { saidScan := { «at» := i, passed := 0, first := 0, marks := 0, marked := 0, value := 0, status := 0 } }

/-- The readers do this with jpeg_says_scan(). -/
theorem begin_right (any : Any) (s : State) (i : Nat) : jpegSaysScan any s i = begin i := rfl

inductive Reaches (f : File) (data : Nat → Nat) (any : Any) (i : Nat) : State → Prop where
  | begin : Reaches f data any i (begin i)
  | step {s t : State} : Reaches f data any i s → Does f data any s t → Reaches f data any i t

section
variable {f : File} {data : Nat → Nat} {any : Any} {k m : Nat} {s : State}

theorem run_same (reads : ∀ i, i < f.size → data i = at0 f i) (byte : any.scanByte = k) (k_small : k < 2 ^ 31) (fits : Fits f s.saidScan) {n : Nat}
    (reading : s.saidScan.status = 0) (room : n ≤ f.size - s.saidScan.at) :
    scanOf (jpegSaysRun any s data f.size n).saidScan = (scanOf s.saidScan).run f k n ∧ Fits f (jpegSaysRun any s data f.size n).saidScan := by
  obtain ⟨small, place, passed, marks⟩ := fits
  have cast : (any.scanByte % 2 ^ 32).toNat = k := by rw [byte]; omega
  unfold jpegSaysRun
  rw [cast]
  simp only [reading, beq_iff_eq, show ¬((0 : Int) = 3) by decide, ite_false, decide_eq_true_eq]
  by_cases new : s.saidScan.passed ≤ k ∧ k < s.saidScan.passed + n
  · have : (k + (2 ^ 32 - s.saidScan.passed)) % 2 ^ 32 = k - s.saidScan.passed := by omega
    rw [this, ite_eq_left (by omega)]
    refine ⟨?_, ⟨small, ?_, ?_, ?_⟩⟩
    · simp only [scanOf, Scan.run, reading, new, and_self, ite_true, Scan.mk.injEq, true_and, and_true]
      refine ⟨by omega, by omega, ?_⟩
      rw [show (s.saidScan.at + (k - s.saidScan.passed)) % 2 ^ 32 = s.saidScan.at + (k - s.saidScan.passed) by omega, reads _ (by omega)]
      simp
    all_goals simp only; omega
  · have : ¬(k + (2 ^ 32 - s.saidScan.passed)) % 2 ^ 32 < n := by omega
    rw [ite_eq_right this]
    refine ⟨?_, ⟨small, ?_, ?_, ?_⟩⟩
    · simp only [scanOf, Scan.run, reading, new, ite_false, Scan.mk.injEq, and_true]
      exact ⟨by omega, by omega⟩
    all_goals simp only; omega

theorem end_same (reads : ∀ i, i < f.size → data i = at0 f i) (byte : any.scanByte = k) (k_small : k < 2 ^ 31) (fits : Fits f s.saidScan) {next : Nat}
    (reading : s.saidScan.status = 0) (lt : s.saidScan.at < next) (room : next < f.size) :
    scanOf (jpegSaysEnd any s data f.size next).saidScan = (scanOf s.saidScan).end f k next ∧ Fits f (jpegSaysEnd any s data f.size next).saidScan := by
  obtain ⟨small, place, passed, marks⟩ := fits
  have cast : (any.scanByte % 2 ^ 32).toNat = k := by rw [byte]; omega
  have one : (s.saidScan.at + 1) % 2 ^ 32 = s.saidScan.at + 1 := by omega
  unfold jpegSaysEnd
  rw [cast, one, reads next room]
  simp only [reading, beq_iff_eq, bne_iff_ne, show ¬((0 : Int) = 3) by decide, ite_false]
  by_cases code : at0 f next = 0
  · simp only [code, ne_eq, not_true_eq_false, ite_false]
    by_cases only : next = s.saidScan.at + 1
    · simp only [only, not_true_eq_false, ite_false]
      by_cases same : s.saidScan.passed = k
      · simp only [same, ite_true]
        refine ⟨?_, ⟨small, ?_, ?_, ?_⟩⟩
        · simp only [scanOf, Scan.end, ← only, code, reading, same, ne_eq, not_true_eq_false, ite_false, ite_true, Scan.mk.injEq, true_and, and_true]
          refine ⟨by omega, by omega, by decide⟩
        all_goals simp only; omega
      · simp only [same, ite_false]
        refine ⟨?_, ⟨small, ?_, ?_, ?_⟩⟩
        · simp only [scanOf, Scan.end, ← only, code, reading, same, ne_eq, not_true_eq_false, ite_false, Scan.mk.injEq, and_true]
          exact ⟨by omega, by omega⟩
        all_goals simp only; omega
    · simp only [only, not_false_eq_true, ite_true]
      exact ⟨by simp [scanOf, Scan.end, code, only, statusOf], ⟨small, place, passed, marks⟩⟩
  · simp only [code, ne_eq, not_false_eq_true, ite_true]
    exact ⟨by simp [scanOf, Scan.end, code, statusOf], ⟨small, by simp only; omega, by simp only; omega, by simp only; omega⟩⟩

theorem segment_same (reads : ∀ i, i < f.size → data i = at0 f i) (mark : any.mark = m) (m_small : m < 2 ^ 31) (fits : Fits f s.saidScan)
    (reached : s.saidScan.status = 1) (room : s.saidScan.at < f.size) :
    scanOf (jpegSaysSegment any s data f.size).saidScan = (scanOf s.saidScan).segment f m ∧ Fits f (jpegSaysSegment any s data f.size).saidScan := by
  obtain ⟨small, place, passed, marks⟩ := fits
  have cast : (any.mark % 2 ^ 32).toNat = m := by rw [mark]; omega
  have number : (208 + s.saidScan.marks % 8) % 2 ^ 32 = 208 + s.saidScan.marks % 8 := by omega
  unfold jpegSaysSegment
  rw [cast, number, reads _ room]
  simp only [reached, beq_iff_eq, bne_iff_ne, show ¬((1 : Int) = 3) by decide, ite_false, Bool.or_eq_true, decide_eq_true_eq]
  by_cases final : at0 f s.saidScan.at < 0xd0 ∨ 0xd7 < at0 f s.saidScan.at
  · have : ((at0 f s.saidScan.at : Nat) : Int) < 208 ∨ ((at0 f s.saidScan.at : Nat) : Int) > 215 := by omega
    simp only [this, ite_true]
    refine ⟨?_, ⟨small, place, passed, marks⟩⟩
    simp [scanOf, Scan.segment, final, statusOf]
  · have : ¬(((at0 f s.saidScan.at : Nat) : Int) < 208 ∨ ((at0 f s.saidScan.at : Nat) : Int) > 215) := by omega
    simp only [this, ite_false]
    have still : ¬(208 + s.saidScan.marks % 8 < 0xd0 ∨ 0xd7 < 208 + s.saidScan.marks % 8) := by omega
    by_cases order : at0 f s.saidScan.at = 208 + s.saidScan.marks % 8
    · by_cases same : s.saidScan.marks = m
      · simp only [order, ne_eq, not_true_eq_false, ite_false, same, ite_true]
        refine ⟨?_, ⟨small, ?_, ?_, ?_⟩⟩
        · rw [same] at order still
          simp only [scanOf, Scan.segment, same, order, still, ne_eq, not_true_eq_false, ite_false, ite_true, Scan.mk.injEq, true_and]
          exact ⟨by omega, by omega, by simp [statusOf]⟩
        all_goals simp only; omega
      · simp only [order, ne_eq, not_true_eq_false, ite_false, same]
        refine ⟨?_, ⟨small, ?_, ?_, ?_⟩⟩
        · simp only [scanOf, Scan.segment, same, order, still, ne_eq, not_true_eq_false, ite_false, Scan.mk.injEq, true_and]
          exact ⟨by omega, by omega, by simp [statusOf]⟩
        all_goals simp only; omega
    · simp only [order, ne_eq, not_false_eq_true, ite_true]
      refine ⟨?_, ⟨small, place, passed, marks⟩⟩
      simp [scanOf, Scan.segment, final, order, statusOf]

end

/-- The program is always on the way of the definition. -/
theorem reaches_follows {f : File} {data : Nat → Nat} {any : Any} {i k m stop most : Nat} {segments : List File} {s : State}
    (reads : ∀ i, i < f.size → data i = at0 f i) (byte : any.scanByte = k) (mark : any.mark = m) (k_small : k < 2 ^ 31) (m_small : m < 2 ^ 31)
    (small : f.size < 2 ^ 31) (inside : i ≤ f.size) (valid : allCoded f i 0 most = .ok (segments, stop)) (h : Reaches f data any i s) :
    Follows f segments stop k m (scanOf s.saidScan) ∧ Fits f s.saidScan := by
  induction h with
  | begin => exact ⟨by simpa [scanOf, begin, ScanPlaces.start, statusOf] using start_follows k m inside valid, ⟨small, inside, Nat.zero_le _, Nat.zero_le _⟩⟩
  | step _ does ih =>
    obtain ⟨follows, fits⟩ := ih
    have place := fits.place
    cases does with
    | run n reading room plain =>
      obtain ⟨same, fits'⟩ := run_same reads byte k_small fits reading room
      refine ⟨same ▸ run_follows follows (by simp [scanOf, reading, statusOf]) (by simp only [scanOf]; omega) fun j lt => ?_, fits'⟩
      simp only [scanOf]
      rw [← reads _ (by omega)]
      exact plain j lt
    | «end» next reading lt room fill no =>
      obtain ⟨same, fits'⟩ := end_same reads byte k_small fits reading lt room
      refine ⟨same ▸ end_follows follows (by simp [scanOf, reading, statusOf]) lt room (fun j le lt' => ?_) (by rw [← reads _ room]; exact no), fits'⟩
      rw [← reads _ (by omega)]
      exact fill j le lt'
    | segment reached room =>
      obtain ⟨same, fits'⟩ := segment_same reads mark m_small fits reached room
      exact ⟨same ▸ segment_follows follows (by simp [scanOf, reached, statusOf]), fits'⟩

/-- What the promises in C say about a valid scan, in the words of the definition. The program never finds a fault, and

    - its byte is that one of all segments behind each other, if it has passed;
    - its marker is behind the bytes of all segments up to there, if it has passed;
    - `first` is where the segment starts in which it is;
    - it is only over when all bytes have passed, at the marker behind them. -/
theorem says_right {f : File} {data : Nat → Nat} {any : Any} {i k m stop most : Nat} {segments : List File} {s : State}
    (reads : ∀ i, i < f.size → data i = at0 f i) (byte : any.scanByte = k) (mark : any.mark = m) (k_small : k < 2 ^ 31) (m_small : m < 2 ^ 31)
    (small : f.size < 2 ^ 31) (inside : i ≤ f.size) (valid : allCoded f i 0 most = .ok (segments, stop)) (h : Reaches f data any i s) :
    s.saidScan.status ≠ 3 ∧
    (k < s.saidScan.passed → ∃ lt : k < (bytes segments).length, s.saidScan.value.toNat = (bytes segments)[k]) ∧
    (m < s.saidScan.marks → s.saidScan.marked = (bytes (segments.take (m + 1))).length) ∧
    s.saidScan.first = (bytes (segments.take s.saidScan.marks)).length ∧
    (s.saidScan.status = 2 → s.saidScan.passed = (bytes segments).length ∧ marker f stop = .ok (at0 f s.saidScan.at, s.saidScan.at + 1)) := by
  obtain ⟨follows, -⟩ := reaches_follows reads byte mark k_small m_small small inside valid h
  refine ⟨fun wrong => ?_, follows.byte, follows.mark, follows.first, fun over => follows.over (by simp [scanOf, over, statusOf])⟩
  have : (scanOf s.saidScan).status = .wrong := by simp [scanOf, wrong, statusOf]
  unfold Follows at follows
  rw [this] at follows
  exact follows

end Kotsubu.Spec.Jpeg.ScanSame
