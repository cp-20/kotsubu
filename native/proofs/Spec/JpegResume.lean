import Spec.JpegBeforeFollowed
import Spec.JpegScanCount

/-! # The first byte still needed when the lanes finish

The forward walk may have read beyond the MCUs it delivered. The
backward walk counts only their unused payload. It never charges either
byte of a restart marker. Its last step may leave a marker to be read
again, exactly when the ordinary reader has yet to consume that marker.
The two C steps are translated in JpegBeforeFollowed. -/

namespace Kotsubu.Spec.Jpeg.Backward

open ScanPlaces ScanSame BeforeFollowed

variable {f : File} {data : Nat → Nat} {first stop p n q : Nat}

/-- The last FF of a marker can lie just outside the bytes searched.
    Cutting off the zero of a stuffed FF would change the count. -/
def Cut (f : File) (first stop : Nat) : Prop :=
  Boundary f first stop ∨ at0 f stop ≠ 0

theorem byte_same (reads : ∀ i, i < f.size → data i = at0 f i)
    (small : f.size < 2 ^ 31) (fits : stop ≤ f.size) (cut : Cut f first stop)
    (beginning : first ≤ p) (inside : p < stop) :
    jpegBeforeByte default default data first stop p = payload f first p := by
  have here := reads p (by omega)
  have dist : (stop + (2 ^ 32 - p)) % 2 ^ 32 = stop - p := by omega
  by_cases ff : at0 f p = 0xff
  · have hp : data p = 255 := here.trans ff
    by_cases room : p + 1 < stop
    · have enough : stop - p ≥ 2 := by omega
      have after := reads (p + 1) (by omega)
      have next : (p + 1) % 2 ^ 32 = p + 1 := by omega
      by_cases zero : at0 f (p + 1) = 0 <;>
        simp [jpegBeforeByte, payload, ff, hp, dist, enough, next, after, zero]
    · have last : p + 1 = stop := by omega
      have nz : at0 f (p + 1) ≠ 0 := by
        rcases cut with (eq | no) | nz
        · omega
        · exact False.elim (no (by rwa [show stop - 1 = p from by omega]))
        · rwa [last]
      have short : ¬stop - p ≥ 2 := by omega
      simp [jpegBeforeByte, payload, ff, hp, dist, nz, short]
  · have hp : (data p : Int) ≠ 255 := by omega
    by_cases same : p = first
    · subst first
      simp [jpegBeforeByte, payload, ff, hp]
    · have prev : (p + (2 ^ 32 - 1)) % 2 ^ 32 = p - 1 := by omega
      have earlier := reads (p - 1) (by omega)
      by_cases ne : at0 f (p - 1) = 0xff
      · have eq : (data (p - 1) : Int) = 255 := by omega
        simp [jpegBeforeByte, payload, ff, hp, same, prev, eq, ne]
      · have no : (data (p - 1) : Int) ≠ 255 := by omega
        simp [jpegBeforeByte, payload, ff, hp, same, prev, no, ne]

/-- The conditions at the final return of place_before, expressed with
    file positions and no machine subtraction. -/
def across (f : File) (first p : Nat) (marker : Int) : Nat :=
  if marker ≠ 0 ∧ first + 2 ≤ p ∧ at0 f (p - 2) = 0xff ∧ at0 f (p - 1) ≠ 0 then p - 2 else p

theorem resume_same (reads : ∀ i, i < f.size → data i = at0 f i)
    (small : f.size < 2 ^ 31) (fits : p ≤ f.size) (marker : Int) :
    jpegBeforeResume default default data first p marker = across f first p marker := by
  by_cases two : 2 ≤ p
  · have prev : (p + (2 ^ 32 - 1)) % 2 ^ 32 = p - 1 := by omega
    have prev' : (p + (2 ^ 32 - 2)) % 2 ^ 32 = p - 2 := by omega
    have index : first ≤ p - 2 ↔ first + 2 ≤ p := by omega
    have eq : ((at0 f (p - 2) : Int) = 255) ↔ at0 f (p - 2) = 255 := by omega
    simp [jpegBeforeResume, across, two, prev, prev', index, reads _ (show p - 2 < f.size by omega),
      reads _ (show p - 1 < f.size by omega), eq, and_assoc, and_comm]
  · have short : ¬first + 2 ≤ p := by omega
    simp [jpegBeforeResume, across, two, short]

/-- A call starts with p = stop. In the loop the previous byte is
    examined even if the following byte itself did not count. -/
inductive Rewound (data : Nat → Nat) (first stop : Nat) : Nat → Nat → Nat → Prop
  | found (p : Nat) : Rewound data first stop p 0 p
  | start (n : Nat) : Rewound data first stop first n first
  | prior {p n q : Nat} (inside : first ≤ p)
      (steps : Rewound data first stop p (n + 1 - jpegBeforeByte default default data first stop p) q) :
      Rewound data first stop (p + 1) (n + 1) q

theorem rewind_exists (inside : first ≤ p) (data : Nat → Nat) (stop n : Nat) :
    ∃ q, Rewound data first stop p n q := by
  induction p generalizing n with
  | zero =>
    have eq : first = 0 := by omega
    subst first
    exact ⟨0, .start n⟩
  | succ p ih =>
    by_cases eq : first = p + 1
    · subst first
      exact ⟨p + 1, .start n⟩
    cases n with
    | zero => exact ⟨p + 1, .found _⟩
    | succ n =>
      obtain ⟨q, steps⟩ := ih (by omega) (n + 1 - jpegBeforeByte default default data first stop p)
      exact ⟨q, .prior (by omega) steps⟩

theorem payload_small (f : File) (first p : Nat) : payload f first p ≤ 1 := by
  unfold payload
  split <;> split <;> omega

/-- The loop finds a data byte, not a stuffing byte or a marker. The
    exceptional case of zero bytes keeps the original boundary. -/
theorem Rewound.right (reads : ∀ i, i < f.size → data i = at0 f i)
    (small : f.size < 2 ^ 31) (fits : stop ≤ f.size) (cut : Cut f first stop)
    (steps : Rewound data first stop p n q) (inside : first ≤ p) (room : p ≤ stop)
    (enough : n ≤ count f first p) :
    first ≤ q ∧ q ≤ p ∧ count f first q + n = count f first p ∧
    (n = 0 ∧ q = p ∨ q < p ∧ payload f first q = 1) := by
  induction steps with
  | found => exact ⟨inside, Nat.le_refl _, rfl, .inl ⟨rfl, rfl⟩⟩
  | start n =>
    rw [count_first] at enough
    exact ⟨inside, Nat.le_refl _, by omega, .inl ⟨by omega, rfl⟩⟩
  | @prior p n q ge _ ih =>
    rw [count_step f ge] at enough ⊢
    rw [byte_same reads small fits cut ge (by omega)] at ih
    have one := payload_small f first p
    obtain ⟨left, right, taken, stopAt⟩ := ih ge (by omega) (by omega)
    exact ⟨left, by omega, by omega, .inr ⟨by omega, by rcases stopAt with ⟨_, rfl⟩ | ⟨_, endAt⟩ <;> omega⟩⟩

theorem prefix_le (f : File) (first : Nat) {i j : Nat} (le : i ≤ j) :
    count f first i ≤ count f first j := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases last : i = j + 1
    · subst i
      exact Nat.le_refl _
    exact Nat.le_trans (ih (by omega)) (by rw [count]; omega)

theorem unique_byte {i j : Nat} (left : first ≤ i) (right : first ≤ j)
    (a : payload f first i = 1) (b : payload f first j = 1)
    (same : count f first i = count f first j) : i = j := by
  have strict : ∀ {p q}, first ≤ p → payload f first p = 1 → p < q →
      count f first p < count f first q := by
    intro p q ge one lt
    have le := prefix_le f first (i := p + 1) (j := q) lt
    rw [count_step f ge, one] at le
    exact le
  rcases Nat.lt_trichotomy i j with lt | eq | gt
  · have := strict left a lt
    omega
  · exact eq
  · have := strict right b gt
    omega

theorem payload_cut (one : payload f first p = 1) : Cut f first p := by
  by_cases ff : at0 f p = 0xff
  · exact .inr (by omega)
  · unfold payload at one
    simp only [ff, ite_false] at one
    split at one
    · exact .inl (by assumption)
    · contradiction

theorem across_count (inside : first ≤ p) (cut : Cut f first p) (marker : Int) :
    first ≤ across f first p marker ∧ across f first p marker ≤ p ∧
    count f first (across f first p marker) = count f first p := by
  unfold across
  split
  · rename_i yes
    obtain ⟨_, enough, ff, nz⟩ := yes
    have sub : p - 2 + 1 = p - 1 := by omega
    have add : p - 1 + 1 = p := by omega
    have a : payload f first (p - 2) = 0 := by simp [payload, ff, sub, nz]
    have b : payload f first (p - 1) = 0 := by
      by_cases again : at0 f (p - 1) = 0xff
      · have ne : at0 f p ≠ 0 := by
          rcases cut with (eq | no) | ne
          · omega
          · contradiction
          · exact ne
        simp [payload, again, add, ne]
      · have diff : p - 1 ≠ first := by omega
        simp [payload, again, diff, Nat.sub_sub, ff]
    have one := count_step f (p := p - 2) (first := first) (by omega)
    have two := count_step f (p := p - 1) (first := first) (by omega)
    rw [sub, a] at one
    rw [add, b] at two
    exact ⟨by omega, by omega, by omega⟩
  · exact ⟨inside, Nat.le_refl _, rfl⟩

/-- With a marker pending, leave the last FF for the usual reader.
    Otherwise all preceding bytes have already been consumed. -/
theorem across_restart (inside : first + 2 ≤ p) (ff : at0 f (p - 2) = 0xff)
    (code : 0xd0 ≤ at0 f (p - 1)) (marker : Int) :
    across f first p marker = if marker ≠ 0 then p - 2 else p := by
  have nz : at0 f (p - 1) ≠ 0 := by omega
  simp [across, inside, ff, nz]

/-- The frontier for the backward search. On finding the final marker
    the forward scan stops on the code, but the search starts on its FF. -/
def frontier (s : ScanPlaces.Scan) : Nat :=
  if s.status = .over then s.place - 1 else s.place

theorem Counted.frontier_right {s : ScanPlaces.Scan} (h : Counted f first s)
    (ok : s.status = .reading ∨ s.status = .over) :
    first ≤ frontier s ∧ frontier s ≤ s.place ∧
    count f first (frontier s) = s.passed ∧ Cut f first (frontier s) := by
  rcases ok with reading | over
  · have eq : frontier s = s.place := by simp [frontier, reading]
    rw [eq]
    exact ⟨h.begun, Nat.le_refl _, h.bytes, .inl (h.ready reading)⟩
  · obtain ⟨begun, total, ff⟩ := h.before_marker over
    have eq : frontier s = s.place - 1 := by simp [frontier, over]
    rw [eq]
    exact ⟨begun, by omega, total, .inr (by omega)⟩

/-- Before the optional step back over a marker the loop either stays
    at the frontier, or finds the unique first unused data byte. Both
    choices of marker handling give the same number of consumed bytes. -/
structure Resumes (f : File) (first stop unused passed q result : Nat) (marker : Int) : Prop where
  range : first ≤ result ∧ result ≤ q ∧ q ≤ stop
  result_eq : result = across f first q marker
  payloads : count f first result + unused = passed
  next : unused = 0 ∧ q = stop ∨ q < stop ∧ payload f first q = 1 ∧
    ∀ j, first ≤ j → payload f first j = 1 → count f first j + unused = passed → j = q

theorem at_frontier (reads : ∀ i, i < f.size → data i = at0 f i)
    (small : f.size < 2 ^ 31) {s : ScanPlaces.Scan} (fits : s.place ≤ f.size)
    (h : Counted f first s) (ok : s.status = .reading ∨ s.status = .over)
    (enough : n ≤ s.passed) (marker : Int) (steps : Rewound data first (frontier s) (frontier s) n q) :
    Resumes f first (frontier s) n s.passed q (jpegBeforeResume default default data first q marker) marker := by
  obtain ⟨begun, bound, total, cut⟩ := h.frontier_right ok
  obtain ⟨ge, le, counted', location⟩ := steps.right reads small (by omega) cut begun (Nat.le_refl _) (by omega)
  have atCut : Cut f first q := by
    rcases location with ⟨_, eq⟩ | ⟨_, one⟩
    · rwa [eq]
    · exact payload_cut one
  obtain ⟨lower, upper, bytes⟩ := across_count ge atCut marker
  rw [resume_same reads small (by omega)]
  refine ⟨⟨lower, upper, le⟩, rfl, by omega, ?_⟩
  rcases location with done | ⟨lt, right⟩
  · exact .inl done
  · exact .inr ⟨lt, right, fun _ start one same => unique_byte start ge one right (by omega)⟩

/-- Existence and correctness for any cut that a forward scan reached.
    Both the loop and the final marker choice use the translated C steps. -/
theorem resume_at_file {any : ScanFollowed.Any} {k m : Nat} {t : ScanFollowed.State}
    (reads : ∀ i, i < f.size → data i = at0 f i)
    (byte : any.scanByte = k) (mark : any.mark = m) (k_small : k < 2 ^ 31) (m_small : m < 2 ^ 31)
    (small : f.size < 2 ^ 31) (inside : first ≤ f.size) (forward : Reaches f data any first t)
    (ok : (scanOf t.saidScan).status = .reading ∨ (scanOf t.saidScan).status = .over)
    (enough : n ≤ t.saidScan.passed) (marker : Int) :
    let stop := frontier (scanOf t.saidScan)
    (∃ q, Rewound data first stop stop n q) ∧
    ∀ q, Rewound data first stop stop n q →
      Resumes f first stop n t.saidScan.passed q (jpegBeforeResume default default data first q marker) marker := by
  obtain ⟨h, fits⟩ := counted reads byte mark k_small m_small small inside forward
  exact ⟨rewind_exists (h.frontier_right ok).1 data _ n, fun _ steps => at_frontier reads small fits.place h ok enough marker steps⟩

/-- info: 'Kotsubu.Spec.Jpeg.Backward.resume_at_file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resume_at_file
/-- info: 'Kotsubu.Spec.Jpeg.Backward.across_restart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms across_restart

end Kotsubu.Spec.Jpeg.Backward
