import Spec.JpegTables

/-! # Where the JPEG reader finds the headers

The search in skip_scan looks for FF followed by a byte other than 00, FF or a
restart code. A marker in the definition can start at the first fill byte. The
search returns the last FF, so what matters is the place just behind the marker.
Here each length and payload is read starting at that same place. -/

namespace Kotsubu.Spec.Jpeg.TablesSame

open ReadFacts

def octet (f : File) (i : Nat) := (f.get! i).toNat

theorem read_at {f : File} {i b : Nat} (h : byte f i = .ok b) : i < f.size ∧ octet f i = b := by
  unfold byte at h
  split at h
  · next inside => exact ⟨inside, by simpa [octet, get_at inside] using h⟩
  · cases h

/-- ENDS_SCAN applied to the byte after FF. -/
def Stops (code : Nat) : Prop := code ≠ 0 ∧ code ≠ 0xff ∧ (code < 0xd0 ∨ 0xd7 < code)

private instance (code : Nat) : Decidable (Stops code) := by unfold Stops; infer_instance

def AtMarker (f : File) (j : Nat) : Prop :=
  j + 1 < f.size ∧ octet f j = 0xff ∧ Stops (octet f (j + 1))

/-- What NOT_PASSED says for every choice of the position. -/
structure Passed (f : File) (i j : Nat) : Prop where
  order : i ≤ j
  none : ∀ k, i ≤ k → k < j → ¬ AtMarker f k

private theorem Passed.trans {f : File} {i j k : Nat} (a : Passed f i j) (b : Passed f j k) : Passed f i k := by
  refine ⟨Nat.le_trans a.order b.order, fun x left right => ?_⟩
  by_cases h : x < j
  · exact a.none x left h
  · exact b.none x (Nat.le_of_not_gt h) right

/-- The last FF before the next code that ends a scan. -/
structure Found (f : File) (i j : Nat) : Prop extends Passed f i j where
  ends : AtMarker f j

/-- At a complete marker the two other possible results of skip_scan (end of file
    or a last FF on its own) are impossible. The result is unique. -/
theorem Found.same {f : File} {i j pos : Nat} (found : Found f i j) (searched : Passed f i pos)
    (ended : pos + 1 ≥ f.size ∨ AtMarker f pos) : pos = j := by
  have room := found.ends.1
  rcases Nat.lt_trichotomy pos j with left | same | right
  · exact False.elim (found.none _ searched.order left (ended.resolve_left (by omega)))
  · exact same
  · exact False.elim (searched.none _ found.order right found.ends)

/-- A byte at a time, without the decoder for the coded data. Each lane of
    skip_scan checks a possible FF and the byte behind it. -/
def seek (f : File) : Nat → Nat → Nat
  | 0, i => i
  | fuel + 1, i =>
    let code := octet f (i + 1)
    if i ≥ f.size ∨ (octet f i = 0xff ∧ (i + 1 ≥ f.size ∨ Stops code)) then i
    else seek f fuel (i + 1)

theorem Found.seek_eq {f : File} {i j fuel : Nat} (found : Found f i j) (enough : j < i + fuel) :
    seek f fuel i = j := by
  induction fuel generalizing i with
  | zero => have := found.order; omega
  | succ fuel ih =>
    have order := found.order
    obtain ⟨room, ff, stop⟩ := found.ends
    rw [seek]
    dsimp only
    split
    · next here =>
      obtain ⟨is, reason⟩ := here.resolve_left (by omega)
      exact Nat.le_antisymm order (Nat.le_of_not_lt fun lt =>
        found.none i (Nat.le_refl _) lt ⟨by omega, is, reason.resolve_left (by omega)⟩)
    · next later =>
      have ne : i ≠ j := by
        rintro rfl
        exact later (.inr ⟨ff, .inr stop⟩)
      exact ih ⟨⟨by omega, fun k a b => found.none k (by omega) b⟩, found.ends⟩ (by omega)

/-- A scan may already have consumed some of its data. As long as it has
    passed no terminating marker, the search gives the same header. -/
theorem Found.resume {f : File} {i j mid pos : Nat} (found : Found f i j) (data : Passed f i mid)
    (search : Passed f mid pos) (ended : pos + 1 ≥ f.size ∨ AtMarker f pos) :
    pos = seek f f.size i := by
  have := found.ends.1
  exact (found.same (data.trans search) ended).trans (found.seek_eq (by omega)).symm

private theorem fill_bytes {f : File} : ∀ (most i code next : Nat), skipFill f i most = .ok (code, next) →
    i < next ∧ next ≤ f.size ∧ octet f (next - 1) = code ∧ code ≠ 0xff ∧ ∀ j, i ≤ j → j + 1 < next → octet f j = 0xff
  | 0, _, _, _, h => by simp [skipFill, Jpeg.missing] at h
  | most + 1, i, code, next, h => by
    rw [skipFill] at h
    simp only [bind_ok] at h
    obtain ⟨b, one, h⟩ := h
    obtain ⟨here, is⟩ := read_at one
    split at h
    · next ff =>
      obtain ⟨l, r, which, ne, fill⟩ := fill_bytes most _ _ _ h
      refine ⟨by omega, r, which, ne, fun j left right => ?_⟩
      by_cases same : i = j
      · exact same ▸ is.trans ff
      · exact fill j (by omega) right
    · next ne =>
      simp only [pure_ok, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by omega, by omega, is, ne, fun _ _ _ => by omega⟩

private theorem marker_bytes {f : File} {i code next : Nat} (h : marker f i = .ok (code, next)) :
    i + 2 ≤ next ∧ next ≤ f.size ∧ octet f (next - 1) = code ∧ code ≠ 0 ∧ code ≠ 0xff ∧
    ∀ j, i ≤ j → j + 1 < next → octet f j = 0xff := by
  unfold marker at h
  simp only [bind_ok, rule_is, decide_eq_true_eq, pure_ok, Prod.mk.injEq] at h
  obtain ⟨b, one, _, ff, ⟨code', next'⟩, skipped, _, ne, rfl, rfl⟩ := h
  obtain ⟨l, r, which, no, fill⟩ := fill_bytes _ _ _ _ skipped
  refine ⟨by omega, r, which, ne, no, fun j left right => ?_⟩
  by_cases same : i = j
  · exact same ▸ (read_at one).2.trans ff
  · exact fill j (by omega) right

/-- jpegStart in the package takes the last FF before D8. The reader then
    starts at FF D8 and its first search begins two bytes later, at i. -/
structure Beginning (f : File) (i : Nat) : Prop where
  room : 2 ≤ i
  inside : i < f.size
  fill : ∀ j, j + 1 < i → octet f j = 0xff
  soi : octet f (i - 1) = 0xd8
  next : octet f i = 0xff

theorem beginning {f : File} {i most : Nat} {segs : List Segment}
    (first : start f = .ok i) (read : segments f i most = .ok segs) : Beginning f i := by
  unfold start at first
  split at first
  · next soi =>
    rw [pure_ok] at first
    subst i
    obtain ⟨left, -, eq, -, -, fill⟩ := marker_bytes soi
    cases most with
    | zero => simp [segments, Jpeg.missing] at read
    | succ fuel =>
      rw [segments] at read
      simp only [bind_ok] at read
      obtain ⟨⟨code, behind⟩, m, -⟩ := read
      obtain ⟨startAt, enough, -, -, -, head⟩ := marker_bytes m
      exact ⟨by omega, by omega, fun j => fill j (Nat.zero_le _), eq, head _ (Nat.le_refl _) (by omega)⟩
  · cases first

private theorem marker_found {f : File} {i code next : Nat} (h : marker f i = .ok (code, next))
    (outside : code < 0xd0 ∨ 0xd7 < code) : Found f i (next - 2) ∧ octet f (next - 2 + 1) = code ∧ i + 2 ≤ next := by
  obtain ⟨l, r, which, ne, no, fill⟩ := marker_bytes h
  have eq : octet f (next - 2 + 1) = code := by rw [show next - 2 + 1 = next - 1 by omega, which]
  refine ⟨⟨⟨by omega, fun j left right here => ?_⟩, by omega, fill _ (by omega) (by omega), ?_⟩, eq, l⟩
  · exact here.2.2.2.1 (fill (j + 1) (by omega) (by omega))
  · rw [eq]
    exact ⟨ne, no, outside⟩

private theorem restart_passed {f : File} {i code next : Nat} (h : marker f i = .ok (code, next))
    (inside : ¬ (code < 0xd0 ∨ 0xd7 < code)) : Passed f i next := by
  obtain ⟨l, _, which, _, no, fill⟩ := marker_bytes h
  refine ⟨by omega, fun j left right here => ?_⟩
  rcases Nat.lt_trichotomy (j + 2) next with short | same | long
  · exact here.2.2.2.1 (fill _ (by omega) (by omega))
  · have eq : octet f (j + 1) = code := by rw [show j + 1 = next - 1 by omega, which]
    exact inside (eq ▸ here.2.2.2.2)
  · have eq : j = next - 1 := by omega
    exact no (which.symm.trans (eq ▸ here.2.1))

private theorem coded_passed {f : File} : ∀ (fuel i : Nat) (now data : File) (stop : Nat),
    entropyCoded f i now fuel = .ok (data, stop) → Passed f i stop
  | 0, _, _, _, _, h => by simp [entropyCoded, Jpeg.missing] at h
  | fuel + 1, i, now, data, stop, h => by
    rw [entropyCoded] at h
    simp only [bind_ok] at h
    obtain ⟨b, one, h⟩ := h
    split at h
    · next ordinary =>
      refine Passed.trans (j := i + 1) ⟨by omega, ?_⟩ (coded_passed fuel _ _ _ _ h)
      intro j left right here
      have same : j = i := by omega
      exact ordinary ((read_at one).2.symm.trans (same ▸ here.2.1))
    · simp only [bind_ok] at h
      obtain ⟨c, two, h⟩ := h
      split at h
      · next zero =>
        have z := (read_at two).2.trans zero
        refine Passed.trans (j := i + 2) ⟨by omega, ?_⟩ (coded_passed fuel _ _ _ _ h)
        intro j left right here
        rcases show j = i ∨ j = i + 1 by omega with rfl | rfl
        · exact here.2.2.1 z
        · exact absurd (z.symm.trans here.2.1) (by decide)
      · simp only [pure_ok, Prod.mk.injEq] at h
        exact ⟨by omega, fun _ _ _ => by omega⟩

/-- A scan can have any number of restart intervals. Neither an escaped byte
    nor the marker at a restart is a header for the outer reader. -/
private theorem scan_marker {f : File} : ∀ (most i number : Nat) (l : List File) (stop : Nat),
    allCoded f i number most = .ok (l, stop) → Passed f i stop ∧
      ∀ code next, marker f stop = .ok (code, next) → code < 0xd0 ∨ 0xd7 < code
  | 0, _, _, _, _, h => by simp [allCoded, Jpeg.missing] at h
  | most + 1, i, number, l, stop, h => by
    rw [allCoded] at h
    simp only [bind_ok] at h
    obtain ⟨⟨data, behind⟩, one, ⟨code, next⟩, found, h⟩ := h
    have front := coded_passed _ _ _ _ _ one
    split at h
    · next outside =>
      simp only [pure_ok, Prod.mk.injEq] at h
      refine ⟨h.2 ▸ front, fun c n last => ?_⟩
      rw [← h.2, found, Except.ok.injEq, Prod.mk.injEq] at last
      exact last.1 ▸ outside
    · next inside =>
      simp only [bind_ok] at h
      obtain ⟨_, _, ⟨others, stop'⟩, rest, h⟩ := h
      simp only [pure_ok, Prod.mk.injEq] at h
      obtain ⟨passed, last⟩ := scan_marker most _ _ _ _ rest
      rw [← h.2]
      exact ⟨(front.trans (restart_passed found inside)).trans passed, last⟩

theorem scan_passed {f : File} (most i number : Nat) (l : List File) (stop : Nat)
    (read : allCoded f i number most = .ok (l, stop)) : Passed f i stop :=
  (scan_marker _ _ _ _ _ read).1

/-- The marker byte seen by an entropy decoder is behind the same FF as the one
    found by skipping. There can be any number of fill bytes in front of it. -/
theorem coded_end {f : File} {i number most stop code next : Nat} {l : List File}
    (read : allCoded f i number most = .ok (l, stop)) (last : marker f stop = .ok (code, next)) :
    Found f i (next - 2) ∧ 2 ≤ next := by
  obtain ⟨passed, outside⟩ := scan_marker _ _ _ _ _ read
  obtain ⟨found, -, room⟩ := marker_found last (outside _ _ last)
  exact ⟨⟨passed.trans found.toPassed, found.ends⟩, by omega⟩

/-- The two bytes that segment_size reads, before deducting the length itself. -/
def headerLength (f : File) (j : Nat) := octet f (j + 2) * 256 + octet f (j + 3)

/-- The length includes its own bytes. The contents begin four bytes after the FF.
    The next search may start immediately behind the payload, even at the start of
    a whole scan of compressed data. -/
inductive Headers (f : File) : Nat → List Segment → Prop where
  | last {i j} : Found f i j → octet f (j + 1) = 0xd9 → Headers f i []
  | more {i j seg rest} : Found f i j → octet f (j + 1) = seg.marker → seg.marker ≠ 0xd9 →
      headerLength f j = 2 + seg.data.size →
      j + 4 + seg.data.size ≤ f.size → seg.data = f.extract (j + 4) (j + 4 + seg.data.size) →
      (seg.marker = 0xda → ∃ stop, allCoded f (j + 4 + seg.data.size) 0 f.size = .ok (seg.coded, stop)) →
      Headers f (j + 4 + seg.data.size) rest → Headers f i (seg :: rest)

private theorem from_marker {f : File} : ∀ (most pos : Nat) (all : List Segment), segments f pos most = .ok all →
    ∀ i, Passed f i pos → Headers f i all
  | 0, _, _, h => by simp [segments, Jpeg.missing] at h
  | most + 1, pos, all, h => by
    rw [segments] at h
    simp only [bind_ok] at h
    obtain ⟨⟨code, next⟩, m, h⟩ := h
    intro i passed
    have reached : code < 0xd0 ∨ 0xd7 < code → Found f i (next - 2) ∧ octet f (next - 2 + 1) = code ∧ pos + 2 ≤ next := by
      intro outside
      obtain ⟨found, eq, length⟩ := marker_found m outside
      exact ⟨⟨passed.trans found.toPassed, found.ends⟩, eq, length⟩
    dsimp only at h
    split at h
    · next endOfImage =>
      rw [pure_ok] at h
      subst h
      obtain ⟨found, eq, -⟩ := reached (by omega)
      exact .last found (eq.trans endOfImage)
    · simp only [bind_ok, rule_is, exists_const, decide_eq_true_eq] at h
      obtain ⟨kind, length, read, ok, data, bytes, h⟩ := h
      obtain ⟨found, eq, room⟩ := reached (by omega)
      obtain ⟨_, size⟩ := big_two read
      unfold part at bytes
      simp only [rule_ok, pure_ok, decide_eq_true_eq] at bytes
      have enough := bytes.1
      have n : data.size = length - 2 := by rw [← bytes.2, ByteArray.size_extract]; omega
      have len : headerLength f (next - 2) = 2 + data.size := by
        unfold headerLength
        rw [show next - 2 + 2 = next by omega, show next - 2 + 3 = next + 1 by omega]
        unfold octet
        omega
      have payload : data = f.extract (next - 2 + 4) (next - 2 + 4 + data.size) := by
        rw [show next - 2 + 4 = next + 2 by omega, n, bytes.2]
      have after : next - 2 + 4 + data.size = next + length := by omega
      split at h <;> rename_i sos <;> simp only [bind_ok, pure_ok] at h
      all_goals
        obtain ⟨⟨coded, behind⟩, more, rest, readRest, rfl⟩ := h
        refine .more found eq (by dsimp only; omega) len (by dsimp only; omega) payload ?_ (from_marker most behind rest readRest _ ?_)
      all_goals
        dsimp only
        rw [after]
      · exact fun _ => ⟨behind, more⟩
      · exact scan_passed _ _ _ _ _ more
      · exact fun yes => absurd yes sos
      · cases more
        exact ⟨by omega, fun _ _ _ => by omega⟩

/-- All segment headers, including the tables defined between scans, are at the
    same places in the definition and under the promises of skip_scan. -/
theorem headers_agree {f : File} {most i : Nat} {segs : List Segment} (h : segments f i most = .ok segs) : Headers f i segs :=
  from_marker most i segs h i ⟨Nat.le_refl _, fun _ _ _ => by omega⟩

theorem Headers.small {f : File} {i : Nat} {segs : List Segment} (h : Headers f i segs) : ∀ seg ∈ segs, seg.data.size < 2 ^ 16 := by
  induction h with
  | last => simp
  | @more i j seg rest _ _ _ len _ _ _ _ ih =>
    intro other there
    rcases List.mem_cons.mp there with rfl | later
    · unfold headerLength octet at len
      have := get_small f (j + 2)
      have := get_small f (j + 3)
      omega
    · exact ih other later

theorem Headers.enough {f : File} {i : Nat} {segs : List Segment} (h : Headers f i segs) : i + segs.length < f.size := by
  induction h with
  | last found _ =>
    have := found.order
    have := found.ends.1
    simp only [List.length_nil]
    omega
  | more found _ _ _ _ _ _ _ ih =>
    have := found.order
    simp only [List.length_cons]
    omega

/-- info: 'Kotsubu.Spec.Jpeg.TablesSame.headers_agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms headers_agree
/-- info: 'Kotsubu.Spec.Jpeg.TablesSame.Found.resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Found.resume

end Kotsubu.Spec.Jpeg.TablesSame
