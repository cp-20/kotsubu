import Spec.JpegMarkers

/-! # The bytes of a JPEG scan, one after the other

`allCoded` in JpegMarkers.lean collects the data of a scan. A reader goes through the file in its
own steps: many bytes at once if none of them is FF, or an FF with what is behind it, or a marker.
`Scan` is what it has to know at each place. The theorems here say that after any such steps, it
still is on the way of `allCoded`: byte k is the one of the definition, and each restart marker is
behind as many bytes. A valid file never leads to `wrong`. -/

namespace Kotsubu.Spec.Jpeg.ScanPlaces

inductive Status where
  | reading | marker | over | wrong
  deriving DecidableEq, Repr

/-- The place in the file, the bytes of the scan in front of it, and those in front of its segment,
    the restart markers so far, the bytes in front of marker m, and byte k of the scan -/
structure Scan where
  place : Nat
  passed : Nat
  first : Nat
  marks : Nat
  marked : Nat
  value : Nat
  status : Status

/-- The byte at a place, or 0 behind the end of the file -/
def at0 (f : File) (i : Nat) : Nat := if h : i < f.size then f[i].toNat else 0

theorem byte_at (f : File) {i : Nat} (h : i < f.size) : byte f i = .ok (at0 f i) := by
  simp [byte, at0, h]

theorem at0_small (f : File) (i : Nat) : at0 f i < 256 := by
  unfold at0
  split
  · exact UInt8.toNat_lt _
  · omega

/-- The next n bytes, none of which is FF -/
def Scan.run (f : File) (k n : Nat) (s : Scan) : Scan :=
  { s with
    place := s.place + n
    passed := s.passed + n
    value := if s.passed ≤ k ∧ k < s.passed + n then at0 f (s.place + (k - s.passed)) else s.value }

/-- An FF, and the next byte that isn't one -/
def Scan.end (f : File) (k next : Nat) (s : Scan) : Scan :=
  if at0 f next ≠ 0 then { s with place := next, status := .marker }
  else if next ≠ s.place + 1 then { s with status := .wrong }
  else { s with place := next + 1, passed := s.passed + 1, value := if s.passed = k then 0xff else s.value }

/-- What the marker says -/
def Scan.segment (f : File) (m : Nat) (s : Scan) : Scan :=
  let code := at0 f s.place
  if code < 0xd0 ∨ 0xd7 < code then { s with status := .over }
  else if code ≠ 0xd0 + s.marks % 8 then { s with status := .wrong }
  else { s with
    place := s.place + 1
    first := s.passed
    marks := s.marks + 1
    marked := if s.marks = m then s.passed else s.marked
    status := .reading }

/-! ## The definition, from the middle of a scan on -/

/-- What `allCoded` does behind a segment -/
def rest (f : File) (data : File) (stop number most : Nat) : Read (List File × Nat) := do
  let (code, next) ← marker f stop
  if code < 0xd0 ∨ 0xd7 < code then return ([data], stop)
  rule "restart markers count from 0 to 7, and again from 0" (code = 0xd0 + number % 8)
  let (others, stop) ← allCoded f next (number + 1) most
  return (data :: others, stop)

theorem allCoded_ok {f : File} {i number most : Nat} {r : List File × Nat} (h : allCoded f i number most = .ok r) :
    ∃ data stop fuel, entropyCoded f i .empty f.size = .ok (data, stop) ∧ rest f data stop number fuel = .ok r := by
  cases most with
  | zero => simp [allCoded, missing] at h
  | succ most =>
    rw [allCoded] at h
    cases e : entropyCoded f i .empty f.size with
    | error x => simp [e, bind, Except.bind] at h
    | ok p =>
      refine ⟨p.1, p.2, most, rfl, ?_⟩
      simpa [e, bind, Except.bind, rest] using h

theorem rest_shape {f data : File} {stop number most : Nat} {r : List File × Nat} (h : rest f data stop number most = .ok r) :
    ∃ others, r.1 = data :: others := by
  unfold rest at h
  cases a : marker f stop with
  | error => simp [a, bind, Except.bind] at h
  | ok p =>
    simp only [a, bind, Except.bind] at h
    by_cases final : p.1 < 0xd0 ∨ 0xd7 < p.1
    · rw [ite_eq_left final] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      exact ⟨[], by rw [← h]⟩
    · rw [ite_eq_right final] at h
      unfold rule at h
      by_cases order : p.1 = 0xd0 + number % 8
      · simp only [order, decide_true, ite_true] at h
        cases b : allCoded f p.2 (number + 1) most with
        | error => simp [b] at h
        | ok q =>
          simp only [b, pure, Except.pure, Except.ok.injEq] at h
          exact ⟨q.1, by rw [← h]⟩
      · simp [order] at h

/-- All bytes of these segments -/
def bytes (l : List File) : List Nat := l.flatMap fun data => data.data.toList.map (·.toNat)

@[simp] theorem bytes_append (a b : List File) : bytes (a ++ b) = bytes a ++ bytes b := by simp [bytes]
@[simp] theorem bytes_one (a : File) : bytes [a] = a.data.toList.map (·.toNat) := by simp [bytes]
@[simp] theorem bytes_nil : bytes [] = [] := rfl

/-- The scan has these segments and stops there. Of these, `done` are complete, and `now` is the
    start of the next one. -/
structure Known (segments : List File) (done : List File) (now : List Nat) (k m : Nat) (s : Scan) : Prop where
  passed : s.passed = (bytes done ++ now).length
  first : s.first = (bytes done).length
  marks : s.marks = done.length
  value : ∀ h : k < (bytes done ++ now).length, s.value = (bytes done ++ now)[k]
  marked : m < done.length → s.marked = (bytes (done.take (m + 1))).length

/-- The reader is on the way of the definition. -/
def Follows (f : File) (segments : List File) (stop k m : Nat) (s : Scan) : Prop :=
  match s.status with
  | .reading => ∃ done last others now next fuel most, segments = done ++ last :: others ∧ Known segments done (bytes [now]) k m s ∧
      s.place ≤ f.size ∧ entropyCoded f s.place now fuel = .ok (last, next) ∧ rest f last next done.length most = .ok (last :: others, stop)
  | .marker => ∃ done last others next most, segments = done ++ last :: others ∧ Known segments done (bytes [last]) k m s ∧
      s.place < f.size ∧ marker f next = .ok (at0 f s.place, s.place + 1) ∧ rest f last next done.length most = .ok (last :: others, stop)
  | .over => ∃ done last, segments = done ++ [last] ∧ Known segments done (bytes [last]) k m s ∧
      marker f stop = .ok (at0 f s.place, s.place + 1) ∧ (at0 f s.place < 0xd0 ∨ 0xd7 < at0 f s.place)
  | .wrong => False

/-- The first byte of the scan is at i. -/
def start (i : Nat) : Scan := { place := i, passed := 0, first := 0, marks := 0, marked := 0, value := 0, status := .reading }

theorem start_follows {f : File} {i most stop : Nat} {segments : List File} (k m : Nat) (inside : i ≤ f.size)
    (h : allCoded f i 0 most = .ok (segments, stop)) : Follows f segments stop k m (start i) := by
  obtain ⟨data, next, fuel, one, two⟩ := allCoded_ok h
  have shape : ∃ others, segments = data :: others := rest_shape two
  obtain ⟨others, rfl⟩ := shape
  exact ⟨[], data, others, .empty, next, f.size, fuel, rfl, ⟨by simp [start, bytes], by simp [start], rfl, by simp [bytes], by simp⟩, inside, one, two⟩

/-! ## The steps -/

theorem coded_run {f : File} {r : File × Nat} (n : Nat) : ∀ {i fuel : Nat} {now : File}, entropyCoded f i now fuel = .ok r → i + n ≤ f.size →
    (∀ j, j < n → at0 f (i + j) ≠ 0xff) →
    ∃ fuel' now', entropyCoded f (i + n) now' fuel' = .ok r ∧ bytes [now'] = bytes [now] ++ (List.range n).map fun j => at0 f (i + j) := by
  induction n with
  | zero => intro i fuel now h _ _; exact ⟨fuel, now, by simpa using h, by simp⟩
  | succ n ih =>
    intro i fuel now h room plain
    cases fuel with
    | zero => simp [entropyCoded, missing] at h
    | succ fuel =>
      have here : i < f.size := by omega
      have no := plain 0 (by omega)
      rw [Nat.add_zero] at no
      rw [entropyCoded, byte_at f here] at h
      simp only [bind, Except.bind, ne_eq, no, not_false_eq_true, ite_true] at h
      obtain ⟨fuel', now', done, all⟩ := ih h (by omega) (fun j lt => by have := plain (j + 1) (by omega); rwa [show i + 1 + j = i + (j + 1) by omega])
      refine ⟨fuel', now', by rwa [show i + (n + 1) = i + 1 + n by omega], ?_⟩
      rw [all, List.range_succ_eq_map]
      simp [ByteArray.push, Nat.mod_eq_of_lt (at0_small f i), Function.comp_def, show ∀ j, i + 1 + j = i + (j + 1) by omega]

theorem coded_zero {f : File} {i fuel : Nat} {now : File} {r : File × Nat} (h : entropyCoded f i now fuel = .ok r) (room : i + 1 < f.size)
    (ff : at0 f i = 0xff) (zero : at0 f (i + 1) = 0) :
    ∃ fuel', entropyCoded f (i + 2) (now.push 0xff) fuel' = .ok r := by
  cases fuel with
  | zero => simp [entropyCoded, missing] at h
  | succ fuel =>
    rw [entropyCoded, byte_at f (by omega), byte_at f room] at h
    simp only [bind, Except.bind, ff, zero] at h
    exact ⟨fuel, by simpa using h⟩

/-- In front of a marker, the segment is complete. -/
theorem coded_end {f : File} {i fuel : Nat} {now : File} {r : File × Nat} (h : entropyCoded f i now fuel = .ok r) (room : i + 1 < f.size)
    (ff : at0 f i = 0xff) (more : at0 f (i + 1) ≠ 0) : r = (now, i) := by
  cases fuel with
  | zero => simp [entropyCoded, missing] at h
  | succ fuel =>
    rw [entropyCoded, byte_at f (by omega), byte_at f room] at h
    simp only [bind, Except.bind, ff] at h
    simpa [more, pure, Except.pure, eq_comm] using h

theorem skip_fill {f : File} {next : Nat} (room : next < f.size) (no : at0 f next ≠ 0xff) : ∀ (most i : Nat), i ≤ next → next - i < most →
    (∀ j, i ≤ j → j < next → at0 f j = 0xff) → skipFill f i most = .ok (at0 f next, next + 1)
  | 0, _, _, lt, _ => by omega
  | most + 1, i, le, lt, fill => by
    rw [skipFill, byte_at f (by omega)]
    simp only [bind, Except.bind]
    by_cases same : i = next
    · subst same; simp [no, pure, Except.pure]
    · rw [ite_eq_left (fill i (Nat.le_refl i) (by omega))]
      exact skip_fill room no most (i + 1) (by omega) (by omega) fun j a b => fill j (by omega) b

/-- The marker behind any number of FF, or none if its code is 0 -/
theorem marker_at {f : File} {i next : Nat} (lt : i < next) (room : next < f.size) (fill : ∀ j, i ≤ j → j < next → at0 f j = 0xff)
    (no : at0 f next ≠ 0xff) :
    (at0 f next ≠ 0 → marker f i = .ok (at0 f next, next + 1)) ∧ (at0 f next = 0 → ∃ e, marker f i = .error e) := by
  have skip := skip_fill room no f.size (i + 1) lt (by omega) fun j a b => fill j (by omega) b
  unfold marker
  rw [byte_at f (by omega), fill i (Nat.le_refl i) lt]
  constructor <;> intro code <;> simp [bind, Except.bind, rule, skip, code, pure, Except.pure]

theorem Known.more {segments done : List File} {now : List Nat} {k m : Nat} {s t : Scan} (h : Known segments done now k m s) (next : List Nat)
    (passed : t.passed = s.passed + next.length) (first : t.first = s.first) (marks : t.marks = s.marks) (marked : t.marked = s.marked)
    (old : k < s.passed → t.value = s.value) (new : ∀ lt : k - s.passed < next.length, s.passed ≤ k → t.value = next[k - s.passed]) :
    Known segments done (now ++ next) k m t := by
  have all := h.passed
  refine ⟨by rw [passed, all]; simp [Nat.add_assoc], first ▸ h.first, marks ▸ h.marks, fun lt => ?_, fun lt => marked ▸ h.marked lt⟩
  have whole : bytes done ++ (now ++ next) = bytes done ++ now ++ next := by simp
  simp only [whole]
  by_cases before : k < s.passed
  · rw [old before, h.value (all ▸ before)]
    exact (List.getElem_append_left (all ▸ before)).symm
  · have lt' : k < (bytes done ++ now ++ next).length := by simpa [Nat.add_assoc] using lt
    rw [List.getElem_append_right (by omega)]
    rw [List.length_append, ← all] at lt'
    rw [new (by omega) (by omega)]
    simp only [all]

theorem run_follows {f : File} {segments : List File} {stop k m n : Nat} {s : Scan} (h : Follows f segments stop k m s) (reading : s.status = .reading)
    (room : s.place + n ≤ f.size) (plain : ∀ j, j < n → at0 f (s.place + j) ≠ 0xff) : Follows f segments stop k m (s.run f k n) := by
  unfold Follows at h
  rw [reading] at h
  obtain ⟨done, last, others, now, next, fuel, most, split, known, _, coded, others_ok⟩ := h
  obtain ⟨fuel', now', coded', all⟩ := coded_run n coded room plain
  unfold Follows
  simp only [Scan.run, reading]
  refine ⟨done, last, others, now', next, fuel', most, split, ?_, room, coded', others_ok⟩
  rw [all]
  refine known.more _ (by simp) rfl rfl rfl (fun lt => ?_) fun lt le => ?_
  · exact ite_eq_right (by omega)
  · simp only [List.length_map, List.length_range] at lt
    simp only [List.getElem_map, List.getElem_range]
    exact ite_eq_left ⟨le, by omega⟩

theorem end_follows {f : File} {segments : List File} {stop k m next : Nat} {s : Scan} (h : Follows f segments stop k m s) (reading : s.status = .reading)
    (lt : s.place < next) (room : next < f.size) (fill : ∀ j, s.place ≤ j → j < next → at0 f j = 0xff) (no : at0 f next ≠ 0xff) :
    Follows f segments stop k m (s.end f k next) := by
  unfold Follows at h
  rw [reading] at h
  obtain ⟨done, last, others, now, after, fuel, most, split, known, _, coded, others_ok⟩ := h
  have here := fill s.place (Nat.le_refl _) lt
  have found := marker_at lt room fill no
  by_cases zero : at0 f (s.place + 1) = 0
  · -- An FF with a zero behind it is a byte of the data.
    have only : next = s.place + 1 := by
      by_cases same : next = s.place + 1
      · exact same
      · have := fill (s.place + 1) (by omega) (by omega); omega
    subst only
    obtain ⟨fuel', coded'⟩ := coded_zero coded room here zero
    unfold Follows
    simp only [Scan.end, zero, ne_eq, not_true_eq_false, ite_false, reading]
    refine ⟨done, last, others, now.push 0xff, after, fuel', most, split, ?_, by omega, coded', others_ok⟩
    have all : bytes [now.push 0xff] = bytes [now] ++ [0xff] := by simp [ByteArray.push]
    rw [all]
    refine known.more _ (by simp) rfl rfl rfl (fun lt => ?_) fun lt le => ?_
    · exact ite_eq_right (by omega)
    · simp only [List.length_singleton] at lt
      have : k = s.passed := by omega
      subst this
      simp
  · -- Otherwise, the segment ends here.
    have ended := coded_end coded (by omega) here zero
    simp only [Prod.mk.injEq] at ended
    obtain ⟨rfl, rfl⟩ := ended
    by_cases code : at0 f next = 0
    · obtain ⟨e, bad⟩ := found.2 code
      simp [rest, bad, bind, Except.bind] at others_ok
    · unfold Follows
      simp only [Scan.end, ne_eq, code, not_false_eq_true, ite_true]
      exact ⟨done, last, others, s.place, most, split, ⟨known.passed, known.first, known.marks, known.value, known.marked⟩, room, found.1 code, others_ok⟩

theorem segment_follows {f : File} {segments : List File} {stop k m : Nat} {s : Scan} (h : Follows f segments stop k m s) (reached : s.status = .marker) :
    Follows f segments stop k m (s.segment f m) := by
  unfold Follows at h
  rw [reached] at h
  obtain ⟨done, last, others, next, most, split, known, room, found, others_ok⟩ := h
  rw [rest, found] at others_ok
  simp only [bind, Except.bind] at others_ok
  unfold Follows
  by_cases final : at0 f s.place < 0xd0 ∨ 0xd7 < at0 f s.place
  · rw [ite_eq_left final] at others_ok
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.cons.injEq, true_and] at others_ok
    obtain ⟨rfl, rfl⟩ := others_ok
    have now : Scan.segment f m s = { s with status := .over } := by simp only [Scan.segment]; exact ite_eq_left final
    rw [now]
    exact ⟨done, last, split, ⟨known.passed, known.first, known.marks, known.value, known.marked⟩, found, final⟩
  · rw [ite_eq_right final] at others_ok
    unfold rule at others_ok
    by_cases order : at0 f s.place = 0xd0 + done.length % 8
    · simp only [order, decide_true, ite_true] at others_ok
      cases tail : allCoded f (s.place + 1) (done.length + 1) most with
      | error => simp [tail] at others_ok
      | ok q =>
        simp only [tail, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq, List.cons.injEq, true_and] at others_ok
        obtain ⟨data, after, fuel, one, two⟩ := allCoded_ok tail
        have shape : ∃ more, others = data :: more := others_ok.1 ▸ rest_shape two
        obtain ⟨more, rfl⟩ := shape
        have marks := known.marks
        have now : Scan.segment f m s = { s with
            place := s.place + 1, first := s.passed, marks := s.marks + 1,
            marked := if s.marks = m then s.passed else s.marked, status := .reading } := by
          simp only [Scan.segment, final, ite_false]
          rw [ite_eq_right (by rw [marks]; simpa using order)]
        rw [now]
        refine ⟨done ++ [last], data, more, .empty, after, f.size, fuel, by simp [split], ⟨?_, ?_, ?_, ?_, ?_⟩, room, one, ?_⟩
        · simpa [bytes] using known.passed
        · simpa [bytes] using known.passed
        · simp [marks]
        · intro lt
          have := known.value (by simpa [bytes] using lt)
          simpa [bytes] using this
        · intro lt
          simp only [List.length_append, List.length_singleton] at lt
          by_cases same : s.marks = m
          · simp only [same, ite_true]
            rw [known.passed, ← same, marks, List.take_of_length_le (by simp)]
            simp
          · simp only [same, ite_false]
            rw [known.marked (by omega), List.take_append_of_le_length (by omega)]
        · rw [show (done ++ [last]).length = done.length + 1 by simp]
          rw [two, ← others_ok.1, ← others_ok.2]
    · simp [order] at others_ok

/-! ## What follows for the reader -/

theorem coded_prefix {f : File} : ∀ {fuel i : Nat} {now last : File} {next : Nat}, entropyCoded f i now fuel = .ok (last, next) →
    ∃ more, bytes [last] = bytes [now] ++ more
  | 0, _, _, _, _, h => by simp [entropyCoded, missing] at h
  | fuel + 1, i, now, last, next, h => by
    rw [entropyCoded] at h
    cases one : byte f i with
    | error => simp [one, bind, Except.bind] at h
    | ok b =>
      simp only [one, bind, Except.bind] at h
      split at h
      · obtain ⟨more, all⟩ := coded_prefix h
        exact ⟨b % 256 :: more, by rw [all]; simp [ByteArray.push]⟩
      · cases two : byte f (i + 1) with
        | error => simp [two] at h
        | ok c =>
          simp only [two] at h
          split at h
          · obtain ⟨more, all⟩ := coded_prefix h
            exact ⟨0xff :: more, by rw [all]; simp [ByteArray.push]⟩
          · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            exact ⟨[], by simp [h.1]⟩

/-- What is known in each state: the bytes so far are the first ones of the scan. -/
theorem Follows.known {f : File} {segments : List File} {stop k m : Nat} {s : Scan} (h : Follows f segments stop k m s) :
    ∃ done now more others, segments = done ++ others ∧ bytes segments = bytes done ++ now ++ more ∧ Known segments done now k m s := by
  unfold Follows at h
  split at h
  · obtain ⟨done, last, others, now, next, fuel, most, split, known, _, coded, _⟩ := h
    obtain ⟨more, all⟩ := coded_prefix coded
    refine ⟨done, bytes [now], more ++ bytes others, last :: others, split, ?_, known⟩
    rw [split, show last :: others = [last] ++ others from rfl, bytes_append, bytes_append, all]
    simp [List.append_assoc]
  · obtain ⟨done, last, others, next, most, split, known, _⟩ := h
    refine ⟨done, bytes [last], bytes others, last :: others, split, ?_, known⟩
    rw [split, show last :: others = [last] ++ others from rfl, bytes_append, bytes_append]
    simp [List.append_assoc]
  · obtain ⟨done, last, split, known, _⟩ := h
    exact ⟨done, bytes [last], [], [last], split, by rw [split, bytes_append]; simp, known⟩
  · exact h.elim

/-- Byte k of the scan, if it has passed, is byte k of all segments together. -/
theorem Follows.byte {f : File} {segments : List File} {stop k m : Nat} {s : Scan} (h : Follows f segments stop k m s) (lt : k < s.passed) :
    ∃ inside : k < (bytes segments).length, s.value = (bytes segments)[k] := by
  obtain ⟨done, now, more, others, _, all, known⟩ := h.known
  have here : k < (bytes done ++ now).length := known.passed ▸ lt
  have longer : k < (bytes done ++ now ++ more).length := by rw [List.length_append]; omega
  refine ⟨all ▸ longer, ?_⟩
  rw [known.value here]
  simp only [all]
  rw [List.getElem_append_left here]

/-- Restart marker m, if it has passed, is behind all bytes of the first m + 1 segments. -/
theorem Follows.mark {f : File} {segments : List File} {stop k m : Nat} {s : Scan} (h : Follows f segments stop k m s) (lt : m < s.marks) :
    s.marked = (bytes (segments.take (m + 1))).length := by
  obtain ⟨done, now, more, others, split, _, known⟩ := h.known
  have lt' : m < done.length := known.marks ▸ lt
  rw [known.marked lt', split, List.take_append_of_le_length (by omega)]

/-- The bytes in front of this segment are those of all complete ones. -/
theorem Follows.first {f : File} {segments : List File} {stop k m : Nat} {s : Scan} (h : Follows f segments stop k m s) :
    s.first = (bytes (segments.take s.marks)).length := by
  obtain ⟨done, now, more, others, split, _, known⟩ := h.known
  rw [known.first, known.marks, split]
  simp

/-- A scan that is over has all bytes. -/
theorem Follows.over {f : File} {segments : List File} {stop k m : Nat} {s : Scan} (h : Follows f segments stop k m s) (over : s.status = .over) :
    s.passed = (bytes segments).length ∧ marker f stop = .ok (at0 f s.place, s.place + 1) := by
  unfold Follows at h
  rw [over] at h
  obtain ⟨done, last, split, known, found, _⟩ := h
  exact ⟨by rw [known.passed, split, bytes_append], found⟩

end Kotsubu.Spec.Jpeg.ScanPlaces
