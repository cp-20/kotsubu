import Spec.JpegScanSame

/-! # Counting the data bytes in a JPEG scan in either direction

A parallel reader may have run ahead of the last complete MCU. The usual
reader must resume at the same byte. A stuffed FF counts once, the zero
behind it never counts, and a restart marker with any fill counts zero.
This counts bytes directly in the file, then compares against the forward
program that both readers use. -/

namespace Kotsubu.Spec.Jpeg.Backward

open ScanPlaces ScanSame

/-- Contribution of a file position when looking backwards. -/
def payload (f : File) (first p : Nat) : Nat :=
  if at0 f p = 0xff then if at0 f (p + 1) = 0 then 1 else 0
  else if p = first ∨ at0 f (p - 1) ≠ 0xff then 1 else 0

def count (f : File) (first : Nat) : Nat → Nat
  | 0 => 0
  | p + 1 => count f first p + if p < first then 0 else payload f first p

variable {f : File} {first p n : Nat}

theorem count_first (f : File) (first : Nat) : count f first first = 0 := by
  suffices ∀ p, p ≤ first → count f first p = 0 from this first (Nat.le_refl _)
  intro p
  induction p with
  | zero => intro _; rfl
  | succ p ih =>
    intro h
    simp [count, show p < first from by omega, ih (by omega)]

theorem count_step (f : File) {first p : Nat} (inside : first ≤ p) :
    count f first (p + 1) = count f first p + payload f first p := by
  simp [count, Nat.not_lt.mpr inside]

/-- A run that contains no FF begins either at the start of the scan or
    directly behind a byte other than FF. -/
def Boundary (f : File) (first p : Nat) : Prop :=
  p = first ∨ at0 f (p - 1) ≠ 0xff

theorem count_plain (inside : first ≤ p) (atStart : Boundary f first p)
    (plain : ∀ j, j < n → at0 f (p + j) ≠ 0xff) :
    count f first (p + n) = count f first p + n ∧ Boundary f first (p + n) := by
  induction n with
  | zero => exact ⟨rfl, atStart⟩
  | succ n ih =>
    obtain ⟨c, b⟩ := ih fun j hj => plain j (by omega)
    have not_ff := plain n (by omega)
    rw [Nat.add_succ, count_step f (by omega), c]
    constructor
    · simp [payload, not_ff, Nat.add_assoc, show p + n = first ∨ at0 f (p + n - 1) ≠ 0xff from b]
    · exact Or.inr (by simpa using not_ff)

theorem count_fill {last : Nat} (inside : first ≤ p) (le : p ≤ last)
    (fill : ∀ j, p ≤ j → j < last → at0 f j = 0xff)
    (next : at0 f last ≠ 0) : count f first last = count f first p := by
  induction last with
  | zero => rw [show p = 0 from by omega]
  | succ j ih =>
    by_cases same : p = j + 1
    · rw [same]
    have ff := fill j (by omega) (by omega)
    have earlier := ih (by omega) (fun k h l => fill k h (by omega)) (by omega)
    rw [count_step f (by omega), earlier]
    simp [payload, ff, next]

theorem count_escaped (inside : first ≤ p) (ff : at0 f p = 0xff) (zero : at0 f (p + 1) = 0) :
    count f first (p + 1 + 1) = count f first p + 1 ∧ Boundary f first (p + 1 + 1) := by
  rw [count_step f (by omega), count_step f inside]
  have ne : p + 1 ≠ first := by omega
  constructor
  · simp [payload, ff, zero, ne]
  · exact Or.inr (by simp [zero])

structure Counted (f : File) (first : Nat) (s : ScanPlaces.Scan) : Prop where
  begun : first ≤ s.place
  bytes : count f first s.place = s.passed
  ready : s.status = .reading → Boundary f first s.place
  mark : s.status = .marker ∨ s.status = .over →
    first < s.place ∧ at0 f (s.place - 1) = 0xff ∧ at0 f s.place ≠ 0 ∧ at0 f s.place ≠ 0xff

variable {s : ScanPlaces.Scan}

theorem Counted.run (h : Counted f first s) (reads : s.status = .reading)
    (plain : ∀ j, j < n → at0 f (s.place + j) ≠ 0xff) (k : Nat) :
    Counted f first (s.run f k n) := by
  obtain ⟨bytes, ready⟩ := count_plain h.begun (h.ready reads) plain
  exact ⟨Nat.le_trans h.begun (Nat.le_add_right _ _), bytes.trans (congrArg (· + n) h.bytes), fun _ => ready,
    by simp [ScanPlaces.Scan.run, reads]⟩

theorem Counted.finish (h : Counted f first s) (reads : s.status = .reading) {next : Nat}
    (lt : s.place < next) (fill : ∀ j, s.place ≤ j → j < next → at0 f j = 0xff)
    (no : at0 f next ≠ 0xff) (k : Nat) : Counted f first (s.end f k next) := by
  have begun := h.begun
  unfold ScanPlaces.Scan.end
  split
  · rename_i nz
    exact ⟨by dsimp; omega, (count_fill begun (by omega) fill nz).trans h.bytes, by simp,
      fun _ => ⟨by dsimp; omega, fill (next - 1) (by omega) (by omega), nz, no⟩⟩
  · rename_i z
    split
    · exact ⟨h.begun, h.bytes, by simp, by simp⟩
    · rename_i eq
      have e : next = s.place + 1 := by omega
      subst next
      obtain ⟨bytes, ready⟩ := count_escaped begun (fill _ (Nat.le_refl _) lt) (by omega)
      exact ⟨by dsimp; omega, bytes.trans (congrArg (· + 1) h.bytes), fun _ => ready, by simp [reads]⟩

theorem Counted.segment (h : Counted f first s) (reached : s.status = .marker) (m : Nat) :
    Counted f first (s.segment f m) := by
  obtain ⟨lt, ff, nz, no⟩ := h.mark (.inl reached)
  simp only [ScanPlaces.Scan.segment]
  split
  · exact ⟨h.begun, h.bytes, by simp, fun _ => ⟨lt, ff, nz, no⟩⟩
  · split
    · exact ⟨h.begun, h.bytes, by simp, by simp⟩
    · have ne : s.place ≠ first := by omega
      refine ⟨by dsimp; omega, ?_, fun _ => .inr (by simpa using no), by simp⟩
      dsimp
      rw [count_step f h.begun, h.bytes]
      simp [payload, no, ne, ff]

theorem counted {data : Nat → Nat} {any : ScanFollowed.Any} {k m : Nat} {t : ScanFollowed.State}
    (reads : ∀ i, i < f.size → data i = at0 f i)
    (byte : any.scanByte = k) (mark : any.mark = m) (k_small : k < 2 ^ 31) (m_small : m < 2 ^ 31)
    (small : f.size < 2 ^ 31) (inside : first ≤ f.size) (steps : Reaches f data any first t) :
    Counted f first (scanOf t.saidScan) ∧ Fits f t.saidScan := by
  induction steps with
  | begin =>
    exact ⟨⟨(Nat.le_refl _), count_first f first, fun _ => .inl rfl, by simp [scanOf, ScanSame.begin, statusOf]⟩,
      ⟨small, inside, Nat.zero_le _, Nat.zero_le _⟩⟩
  | step _ does ih =>
    obtain ⟨atStep, fits⟩ := ih
    have place := fits.place
    cases does with
    | run n reading room plain =>
      obtain ⟨same, fits'⟩ := run_same reads byte k_small fits reading room
      refine ⟨?_, fits'⟩
      rw [same]
      apply atStep.run (by simp [scanOf, statusOf, reading])
      intro j lt
      simp only [scanOf]
      rw [← reads _ (by omega)]
      exact plain j lt
    | «end» next reading lt room fill no =>
      obtain ⟨same, fits'⟩ := end_same reads byte k_small fits reading lt room
      refine ⟨?_, fits'⟩
      rw [same]
      apply atStep.finish (by simp [scanOf, statusOf, reading]) lt
      · intro j ge below
        rw [← reads _ (by omega)]
        exact fill j ge below
      · rw [← reads _ room]
        exact no
    | segment reached room =>
      obtain ⟨same, fits'⟩ := segment_same reads mark m_small fits reached room
      refine ⟨?_, fits'⟩
      rw [same]
      exact atStep.segment (by simp [scanOf, statusOf, reached]) _

/-- At the end of the scan lanes_end steps back from the FF before the
    marker code. The fill before this FF contributes no bytes. -/
theorem Counted.before_marker (h : Counted f first s) (over : s.status = .over) :
    first ≤ s.place - 1 ∧ count f first (s.place - 1) = s.passed ∧ at0 f (s.place - 1) = 0xff := by
  obtain ⟨lt, ff, nz, _⟩ := h.mark (.inr over)
  have step := count_step f (p := s.place - 1) (first := first) (by omega)
  rw [Nat.sub_add_cancel (by omega), h.bytes] at step
  have z : payload f first (s.place - 1) = 0 := by
    simp [payload, ff, Nat.sub_add_cancel (show 1 ≤ s.place by omega), nz]
  rw [z, Nat.add_zero] at step
  exact ⟨by omega, step.symm, ff⟩

/-- info: 'Kotsubu.Spec.Jpeg.Backward.counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms counted
/-- info: 'Kotsubu.Spec.Jpeg.Backward.Counted.before_marker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Counted.before_marker

end Kotsubu.Spec.Jpeg.Backward
