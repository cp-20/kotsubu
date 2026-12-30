import Spec.JpegScanLimit

/-! # Saved ends of JPEG scans

The ordinary header walk counts segments. The lookahead only counts scan
headers. Between two saved positions there can be tables, comments and
other segments that must stay out of this count. -/

namespace Kotsubu.Spec.Jpeg.TablesSame

open ReadFacts

/-- Position of a header when following the lengths from the beginning.
    For a scan, seek also passes the entropy-coded data and restart markers. -/
def byIndex (f : File) : Nat → Nat → Nat
  | 0, i => seek f f.size i
  | n + 1, i =>
    let pos := seek f f.size i
    byIndex f n (pos + 2 + headerLength f pos)

/-- The lookahead, projected on one slot in ends_at. The first scan has slot zero.
    When a marker has been saved the next search begins right on that marker.
    Only slots below MOST_SCANS are used. -/
def planned (f : File) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, i, slot =>
    let pos := seek f f.size i
    let marker := octet f (pos + 1)
    let len := headerLength f pos
    let next := pos + 2 + len
    if f.size ≤ pos + 4 ∨ marker = 0xd9 then none
    else if marker = 1 then planned f fuel (pos + 2) slot
    else if len < 2 ∨ f.size < next then none
    else if marker = 0xda ∧ 8 ≤ len then
      let stop := seek f f.size next
      if slot = 0 then some (pos, stop) else planned f fuel stop (slot - 1)
    else planned f fuel next slot

private def Usable (seg : Segment) : Prop := seg.marker ≠ 1 ∧ (seg.marker = 0xda → 6 ≤ seg.data.size)

private theorem usable {s after : State} {seg : Segment} (read : s.next seg = .ok after) : Usable seg := by
  constructor
  · intro tem
    simp [State.next, tem] at read
  intro sos
  cases seen : s.frame with
  | none => simp [State.next, sos, seen] at read
  | some f =>
    simp only [State.next, sos, seen, bind_ok] at read
    obtain ⟨_, scan, -⟩ := read
    unfold State.scan at scan
    simp only [bind_ok, rule_is, exists_const, pure_ok] at scan
    obtain ⟨n, -, range, size, -⟩ := scan
    simp only [Bool.and_eq_true, decide_eq_true_eq] at range size
    omega

private theorem usable_all : ∀ (segs : List Segment) (s last : State),
    segs.foldlM WalkFollowed.step s = .ok last → ∀ x ∈ segs, Usable x := by
  intro segs
  induction segs with
  | nil => simp
  | cons seg segs ih =>
    intro s last h x mem
    rw [List.foldlM_cons, bind_ok] at h
    obtain ⟨next, first, rest⟩ := h
    rcases List.mem_cons.mp mem with rfl | tail
    · unfold WalkFollowed.step at first
      rw [bind_ok] at first
      obtain ⟨_, read, -⟩ := first
      exact usable read
    · exact ih next last rest x tail

private theorem Headers.reached {f : File} {i : Nat} {segs : List Segment} (h : Headers f i segs) :
    Found f i (seek f f.size i) ∧ Headers f (seek f f.size i) segs := by
  have self {j : Nat} (found : Found f i j) : Found f j j :=
    ⟨⟨Nat.le_refl _, by intros; omega⟩, found.ends⟩
  cases h with
  | last found eoi =>
    have := found.ends.1
    rw [found.seek_eq (by omega)]
    exact ⟨found, .last (self found) eoi⟩
  | more found tag more len room payload coded later =>
    have := found.ends.1
    rw [found.seek_eq (by omega)]
    exact ⟨found, .more (self found) tag more len room payload coded later⟩

private theorem Headers.again {f : File} {i : Nat} {segs : List Segment} (h : Headers f i segs) (n : Nat) :
    byIndex f n (seek f f.size i) = byIndex f n i := by
  have endHere := h.reached.1.ends
  have found : Found f (seek f f.size i) (seek f f.size i) :=
    ⟨⟨Nat.le_refl _, by intros; omega⟩, endHere⟩
  have stable := found.seek_eq (fuel := f.size) (by have := endHere.1; omega)
  cases n <;> simp only [byIndex, stable]

private theorem planned_one {f : File} {i pos : Nat} {seg : Segment} {rest : List Segment}
    (found : Found f i pos) (tag : octet f (pos + 1) = seg.marker) (more : seg.marker ≠ 0xd9)
    (length : headerLength f pos = 2 + seg.data.size) (later : Headers f (pos + 4 + seg.data.size) rest)
    (admitted : Usable seg) (fuel slot : Nat) :
    let next := pos + 4 + seg.data.size
    planned f (fuel + 1) i slot =
      if seg.marker = 0xda then
        if slot = 0 then some (pos, seek f f.size next) else planned f fuel (seek f f.size next) (slot - 1)
      else planned f fuel next slot := by
  have room := later.enough
  have next : pos + 2 + headerLength f pos = pos + 4 + seg.data.size := by omega
  have pass : ¬ (f.size ≤ pos + 4 ∨ seg.marker = 0xd9) := by omega
  have whole : ¬ (headerLength f pos < 2 ∨ f.size < pos + 4 + seg.data.size) := by omega
  have scan : (seg.marker = 0xda ∧ 8 ≤ headerLength f pos) ↔ seg.marker = 0xda :=
    ⟨And.left, fun sos => ⟨sos, by have := admitted.2 sos; omega⟩⟩
  simp only [planned, found.seek_eq (fuel := f.size) (by omega), tag, next, pass, admitted.1, whole, scan, ite_false]

/-- The slot names this scan, contains its first terminating marker and
    leaves the remaining segments exactly at that marker. -/
def Located (f : File) (pos : Nat) (seg : Segment) (rest : List Segment) (slot : Option (Nat × Nat)) : Prop :=
  ∃ stop, slot = some (pos, stop) ∧ octet f (pos + 1) = 0xda ∧
    headerLength f pos = 2 + seg.data.size ∧ seg.data = f.extract (pos + 4) (pos + 4 + seg.data.size) ∧
    Found f (pos + 4 + seg.data.size) stop ∧ Headers f stop rest

private theorem at_slot {f : File} {seg : Segment} {rest : List Segment} (sos : seg.marker = 0xda) :
    ∀ (earlier : List Segment) (i fuel : Nat), Headers f i (earlier ++ seg :: rest) →
      (∀ x ∈ earlier ++ [seg], Usable x) → earlier.length < fuel →
      Located f (byIndex f earlier.length i) seg rest (planned f fuel i (earlier.filter (·.marker = 0xda)).length) := by
  intro earlier
  induction earlier with
  | nil =>
    intro i fuel h ok room
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases h with
      | @more _ pos _ _ found tag more length _ payload _ later =>
        have := found.ends.1
        have first := planned_one found tag more length later (ok seg (by simp)) fuel 0
        simp only [List.filter_nil, List.length_nil, first, sos, ite_true, byIndex, found.seek_eq (fuel := f.size) (by omega)]
        exact ⟨_, rfl, tag.trans sos, length, payload, later.reached⟩
  | cons head earlier ih =>
    intro i fuel h ok room
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [List.cons_append] at h
      cases h with
      | @more _ pos _ _ found tag more length _ _ _ later =>
        have := found.ends.1
        have step := planned_one found tag more length later (ok head (by simp)) fuel
        have next : pos + 2 + headerLength f pos = pos + 4 + head.data.size := by omega
        have tail : ∀ x ∈ earlier ++ [seg], Usable x := fun x mem => ok x (by rw [List.cons_append]; exact List.mem_cons_of_mem _ mem)
        simp only [List.length_cons] at room
        simp only [List.length_cons, byIndex, found.seek_eq (fuel := f.size) (by omega), next, step]
        by_cases scan : head.marker = 0xda
        · simp only [scan, List.filter_cons, decide_true, ite_true, List.length_cons, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
          rw [← later.again]
          exact ih _ _ later.reached.2 tail (by omega)
        · simp only [scan, List.filter_cons, decide_false, Bool.false_eq_true, ite_false]
          exact ih _ _ later tail (by omega)

theorem after_front {f : File} {rest : List Segment} :
    ∀ (front : List Segment) (i : Nat), Headers f i (front ++ rest) →
      AtMarker f (byIndex f front.length i) ∧ Headers f (byIndex f front.length i) rest := by
  intro front
  induction front with
  | nil =>
    intro i h
    exact ⟨h.reached.1.ends, h.reached.2⟩
  | cons seg front ih =>
    intro i h
    rw [List.cons_append] at h
    cases h with
    | @more _ pos _ _ found _ _ length _ _ _ later =>
      have := found.ends.1
      have next : pos + 2 + headerLength f pos = pos + 4 + seg.data.size := by omega
      simp only [List.length_cons, byIndex, found.seek_eq (fuel := f.size) (by omega), next]
      exact ih _ later

def saved (f : File) (start slot : Nat) :=
  if slot < 128 then planned f f.size start slot else none

/-- Both paths in read_one_of_scans. If the scan has no saved end, search
    immediately behind the header at the current position. -/
def skip (f : File) (start slot pos : Nat) : Nat × Nat :=
  (saved f start slot).getD (pos, seek f f.size (pos + 2 + headerLength f pos))

private theorem fallback {f : File} {start slot pos : Nat} {seg : Segment} {rest : List Segment}
    (right : Located f pos seg rest (planned f f.size start slot)) :
    ((saved f start slot).isSome = true ↔ slot < 128) ∧ Located f pos seg rest (some (skip f start slot pos)) := by
  obtain ⟨stop, hit, tag, len, data, found, later⟩ := right
  have next : pos + 2 + headerLength f pos = pos + 4 + seg.data.size := by omega
  have := found.ends.1
  constructor
  · simp [saved, hit]
  · refine ⟨stop, ?_, tag, len, data, found, later⟩
    unfold skip saved
    rw [hit, next, found.seek_eq (by omega)]
    split <;> rfl

/-- Start the lookahead at the first scan or at any header before it.
    It identifies the header reached by ordinary reading, even with other
    segments between scans. For every skipped scan the saved position or
    the fresh search stops at the first marker, where the rest begins. -/
theorem saved_scan {f : File} {i : Nat} {segs front between rest : List Segment} {seg : Segment}
    {strict : Bool} {p : Photo} (parsed : segments f i f.size = .ok segs) (valid : photo segs strict = .ok p)
    (parts : segs = (front ++ between) ++ seg :: rest)
    (before : ∀ x ∈ front, x.marker ≠ 0xda) (sos : seg.marker = 0xda) :
    ∃ s, (front ++ between).foldlM WalkFollowed.step (initial segs strict) = .ok s ∧
      s.scans = (between.filter (·.marker = 0xda)).length ∧
      let start := byIndex f front.length i
      let pos := byIndex f between.length start
      ((saved f start s.scans).isSome = true ↔ s.scans < 128) ∧
      Located f pos seg rest (some (skip f start s.scans pos)) := by
  obtain ⟨s, _, read, _, ordinal, -⟩ := scan_limit parsed valid parts sos
  have no : (front.filter (·.marker = 0xda)) = [] := List.filter_eq_nil_iff.mpr fun x mem => by simp [before x mem]
  rw [List.filter_append, no, List.nil_append] at ordinal
  refine ⟨s, read, ordinal, ?_⟩
  have h := headers_agree parsed
  rw [parts, List.append_assoc] at h
  have later := (after_front front i h).2
  have left := later.enough
  rw [List.length_append, List.length_cons] at left
  obtain ⟨_, through, -⟩ := prefix_steps (earlier := (front ++ between) ++ [seg]) (rest := rest) parsed valid (by simp [parts])
  have ok := usable_all _ _ _ through
  rw [ordinal]
  apply fallback
  exact at_slot sos between _ f.size later (fun x mem => ok x (by rw [List.append_assoc]; exact List.mem_append_right _ mem)) (by omega)

/-- info: 'Kotsubu.Spec.Jpeg.TablesSame.saved_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms saved_scan

end Kotsubu.Spec.Jpeg.TablesSame
