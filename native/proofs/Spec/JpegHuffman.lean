import Spec.JpegTablesCodes
import Spec.JpegSaved
import Spec.JpegValid

/-! # Which codes a scan uses

Read each DHT and DRI before a scan from the file. Follow any count and symbol in any one
of the eight slots. At the SOS the high and low halves of the selector choose two slots for
each part of the scan, including parts that use a default table. -/

namespace Kotsubu.Spec.Jpeg.TablesSame

open ReadFacts

structure CodeHeader where
  program : TablesFollowed.State
  interval : Nat := 0

def forCode (number bits index : Nat) : TablesFollowed.Any :=
  { (default : TablesFollowed.Any) with codes := placeOf number, bits, value := index }

def noCodes (any : TablesFollowed.Any) : CodeHeader := { program := TablesFollowed.jpegSaysFile any default }

def restartEvery (high low : Nat) : Nat := 256 * high + low

private theorem restartEvery_eq (high low : Nat) : restartEvery high low = high * 256 + low := by
  simp only [restartEvery, Nat.mul_comm 256]

def observeCodes (any : TablesFollowed.Any) (t : CodeHeader) (seg : Segment) : CodeHeader :=
  if seg.marker = 0xc4 then
    { t with program := codeTables any (octet seg.data) seg.data.size 0 seg.data.size (TablesFollowed.jpegSaysSegmentCodes any t.program) }
  else if seg.marker = 0xdd then
    { t with interval := restartEvery (octet seg.data 0) (octet seg.data 1) }
  else t

structure CodeHeader.Agrees (number bits index : Nat) (t : CodeHeader) (s : State) : Prop where
  interval : t.interval = s.interval
  codes : HasCodes number bits index s.codes t.program.saidDht

private theorem CodeHeader.Agrees.still {number bits index : Nat} {t : CodeHeader} {s next : State}
    (right : t.Agrees number bits index s) (interval : next.interval = s.interval) (codes : next.codes = s.codes) :
    t.Agrees number bits index next :=
  ⟨right.interval.trans interval.symm, codes.symm ▸ right.codes⟩

/-- An unrelated marker can change the frame or quantization steps without
    changing a Huffman table or the restart interval. -/
theorem observe_codes_right {number bits index : Nat} {any : TablesFollowed.Any} {t : CodeHeader} {s next : State} {seg : Segment}
    (follows : Follows any number bits index) (small : seg.data.size < 2 ^ 31)
    (right : t.Agrees number bits index s) (h : s.next seg = .ok next) :
    (observeCodes any t seg).Agrees number bits index next := by
  unfold State.next at h
  dsimp only at h
  split at h
  case h_2 marker =>
    simp only [bind_ok, pure_ok] at h
    obtain ⟨new, read, rfl⟩ := h
    simp only [observeCodes, marker, ite_true]
    exact ⟨right.interval, code_segment_right (data := octet seg.data) (fun _ _ => rfl) small follows right.codes read⟩
  case h_3 marker =>
    simp only [bind_ok, rule_is, pure_ok] at h
    obtain ⟨-, -, _, read, rfl⟩ := h
    simp only [observeCodes, marker, Nat.reduceEqDiff, ite_true, ite_false]
    exact ⟨(restartEvery_eq _ _).trans (big_two read).2.symm, right.codes⟩
  case h_1 marker | h_4 marker _ | h_5 marker _ | h_6 marker _ | h_7 _ marker _ =>
    simp only [bind_ok, pure_ok] at h
    obtain ⟨_, -, rfl⟩ := h
    simp only [observeCodes, marker, Nat.reduceEqDiff, ite_false]
    exact right.still rfl rfl
  case h_8 marker _ =>
    simp only [bind_ok, rule_is, pure_ok] at h
    obtain ⟨-, -, -, -, rfl⟩ := h
    simpa [observeCodes, marker] using right
  case h_9 marker =>
    rw [pure_ok] at h
    subst h
    simpa [observeCodes, marker] using right
  case h_10 =>
    split at h
    · next other =>
      rw [pure_ok] at h
      subst h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at other
      simpa [observeCodes, show seg.marker ≠ 0xc4 by omega, show seg.marker ≠ 0xdd by omega] using right
    · repeat' split at h
      all_goals cases h

theorem through_codes {number bits index : Nat} {any : TablesFollowed.Any} (follows : Follows any number bits index) :
    ∀ (segs : List Segment) (s last : State) (t : CodeHeader), (∀ seg ∈ segs, seg.data.size < 2 ^ 31) →
      t.Agrees number bits index s → segs.foldlM WalkFollowed.step s = .ok last →
      (segs.foldl (observeCodes any) t).Agrees number bits index last := by
  intro segs
  induction segs with
  | nil =>
    intro s last t _ right h
    simp only [List.foldlM_nil, pure_ok] at h
    exact h ▸ right
  | cons seg segs ih =>
    intro s last t small right h
    rw [List.foldlM_cons, bind_ok] at h
    obtain ⟨next, first, rest⟩ := h
    apply ih next last _ (fun x mem => small x (by simp [mem])) _ rest
    unfold WalkFollowed.step at first
    simp only [bind_ok, pure_ok] at first
    obtain ⟨after, read, rfl⟩ := first
    exact (observe_codes_right follows (small seg (by simp)) right read).still rfl rfl

def beforeScan (f : File) (first count : Nat) (any : TablesFollowed.Any) : CodeHeader :=
  readHeaders f (observeCodes any) count first (noCodes any)

/-- The prefix of the file up to, but not including, the scan's own header. -/
theorem prefix_codes {number bits index first : Nat} {any : TablesFollowed.Any} {s : State} {f : File}
    {all front back : List Segment} {strict : Bool} (follows : Follows any number bits index)
    (parsed : segments f first f.size = .ok all) (parts : all = front ++ back)
    (before : front.foldlM WalkFollowed.step (initial all strict) = .ok s) :
    (beforeScan f first front.length any).Agrees number bits index s := by
  have headers := headers_agree parsed
  unfold beforeScan
  rw [readHeaders_eq headers (observeCodes any) (fun _ _ => rfl), parts, List.take_left]
  refine through_codes follows front (initial all strict) s _ (fun seg mem => ?_) ⟨rfl, no_codes any default number bits index⟩ before
  have := headers.small seg (by simp [parts, mem])
  omega

/-- In strict mode a missing table is an error. A successful strict lookup
    gets the same answer after filling in the defaults. -/
theorem lookup_chosen {s : State} {frame : Frame} {number : Nat} {code : Code}
    (chosen : s.code frame true number = .ok code) :
    (s.codes ++ typical).lookup number = some code := by
  unfold State.code at chosen
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at chosen
  split at chosen
  · next found =>
    simp only [rule_ok, pure_ok] at chosen
    rw [← chosen.2]
    split at found
    · rw [List.append_nil] at found
      rw [List.lookup_append, found]
      rfl
    · exact found
  · cases chosen

/-- A slot of the reader contains the selected code, for all 16 counts and all its symbols. -/
def Selected (f : File) (first count slot number : Nat) (c : Code) : Prop :=
  ∀ bits index : Nat, 1 ≤ bits → bits ≤ 16 → index < 256 →
    let any := forCode number bits index
    let t := beforeScan f first count any
    let d := (TablesFollowed.jpegSaysTypical any t.program fun i => TablesFollowed.jpegTypical[i]!).saidDht
    any.codes = slot ∧ d.wrong = 0 ∧ d.known ≠ 0 ∧ d.count = (Places.count c bits : Nat) ∧
      d.all = (c.counts.sum : Nat) ∧ (index < c.counts.sum → d.value = (c.values[index]! : Nat))

theorem selected_code {number first slot : Nat} {s : State} {f : File} {frame : Frame} {c : Code}
    {all front back : List Segment} {strict : Bool} (parsed : segments f first f.size = .ok all)
    (parts : all = front ++ back) (before : front.foldlM WalkFollowed.step (initial all strict) = .ok s)
    (numbered : Numbered number) (place : placeOf number = slot) (chosen : s.code frame true number = .ok c) :
    Selected f first front.length slot number c := by
  intro bits index one most byte
  have follows : Follows (forCode number bits index) number bits index := ⟨rfl, numbered, rfl, one, most, rfl, byte⟩
  have has := typical_right follows (prefix_codes follows parsed parts before).codes
  have found := lookup_chosen chosen
  exact ⟨by rw [follows.table, place], has.fine, has.known.mpr (by rw [found]; rfl), has.right c found⟩

/-- First and other coefficients use disjoint slots. The byte for component i
    follows its identifier in the scan header. -/
def Selectors (f : File) (first count : Nat) (data : File) (parts : List Part) : Prop :=
  ∀ i p, parts[i]? = some p →
    let byte := octet data (2 + 2 * i)
    2 + 2 * i < data.size ∧ byte / 16 ≤ 3 ∧ byte % 16 ≤ 3 ∧
      Selected f first count (byte / 16) (byte / 16) p.dc ∧
      Selected f first count (4 + byte % 16) (16 + byte % 16) p.ac

theorem selected_codes {first : Nat} {s : State} {f data : File} {frame : Frame} {band : Band}
    {all front back : List Segment} {strict : Bool} {channels : List Channel} {parts : List Part}
    (parsed : segments f first f.size = .ok all) (segs : all = front ++ back)
    (before : front.foldlM WalkFollowed.step (initial all strict) = .ok s)
    (full : band = { first := 0, last := 63, high := 0, low := 0 })
    (chosen : s.parts frame band channels data = .ok parts) :
    Selectors f first front.length data parts := by
  subst full
  unfold State.parts at chosen
  obtain ⟨length, each⟩ := list_each chosen
  intro i p hp
  obtain ⟨lt, same⟩ := List.getElem?_eq_some_iff.mp hp
  have one := each i (by omega) lt
  rw [same] at one
  simp only [List.getElem_zipIdx, Nat.zero_add, bind_ok, rule_is, exists_const, pure_ok] at one
  obtain ⟨x, read, y, again, size, dc, hdc, ac, hac, rfl⟩ := one
  have same : x = y := Except.ok.inj (read.symm.trans again)
  subst y
  have value : octet data (2 + 2 * i) = x := (read_at read).2
  simp only [decide_eq_true_eq] at size
  have digits : x / 16 ≤ 3 ∧ x % 16 ≤ 3 := by split at size <;> omega
  dsimp only
  rw [value]
  refine ⟨(read_at read).1, digits.1, digits.2, ?_, ?_⟩
  · exact selected_code parsed segs before (by unfold Numbered; omega) (by unfold placeOf; omega) (by simpa using hdc)
  · exact selected_code parsed segs before (by unfold Numbered; omega) (by unfold placeOf; omega) (by simpa using hac)

open WalkFollowed (Order orderOf Numbers Known)
open Broken (Both Scanned)

/-- Starting position of the entropy-coded data after the two length bytes and the SOS payload. -/
def firstData (f : File) (first count : Nat) :=
  let pos := byIndex f count first
  pos + 2 + headerLength f pos

/-- All three views of a scan use the same SOS, the same first byte and the same tables.
    The order gives the part and position of every square, including the padding. -/
structure OrderedScan (f : File) (first count : Nat) (seg : Segment) (o : Order) (final : Array Squares) : Prop where
  small : f.size < 2 ^ 31
  header : octet f (byIndex f count first + 1) = 0xda
  length : headerLength f (byIndex f count first) = 2 + seg.data.size
  payload : seg.data = f.extract (byIndex f count first + 4) (firstData f first count)
  inside : firstData f first count ≤ f.size
  bytes : ∃ stop, allCoded f (firstData f first count) 0 f.size = .ok (o.segments, stop)
  interval : (beforeScan f first count (forCode 0 1 0)).interval = o.interval
  selectors : Selectors f first count seg.data o.scan.parts
  right : o.Right final

/-- For every SOS in an eight-bit sequential picture, the order from the definition uses
    the actual bytes found by stepping through the marker lengths from the file. -/
theorem ordered_scan {f : File} {first : Nat} {all front back : List Segment} {seg : Segment} {strict : Bool} {p : Photo}
    (small : f.size < 2 ^ 31) (parsed : segments f first f.size = .ok all) (valid : photo all strict = .ok p)
    (sequential : p.progressive = false) (bits : p.bits = 8) (parts : all = front ++ seg :: back) (scan : seg.marker = 0xda) :
    ∃ s frame next band channels ps final,
      front.foldlM WalkFollowed.step (initial all strict) = .ok s ∧ s.frame = some frame ∧
      s.scan frame seg.data seg.coded = .ok next ∧ WalkFollowed.Started s frame seg.data band channels ps ∧
      next = WalkFollowed.afterScan frame channels final ∧
      OrderedScan f first front.length seg (orderOf s frame band channels ps seg.coded) final := by
  obtain ⟨s, frame, next, band, channels, ps, final, _, before, some, read, order, chosen, began, same, -⟩ :=
    Broken.scans_valid small parsed valid sequential bits parts scan
  have follows : Follows (forCode 0 1 0) 0 1 0 := ⟨rfl, by unfold Numbered; decide, rfl, by decide, by decide, rfl, by decide⟩
  have interval := (prefix_codes follows parsed parts before).interval
  have selectors := selected_codes parsed parts before order.band chosen
  have h := headers_agree parsed
  rw [parts] at h
  obtain ⟨atPos, later⟩ := after_front front first h
  cases later with
  | @more _ pos _ _ found tag _ length room payload coded _ =>
    have eq : byIndex f front.length first = pos :=
      found.same ⟨Nat.le_refl _, by intros; omega⟩ (.inr atPos)
    subst pos
    have start : firstData f first front.length = byIndex f front.length first + 4 + seg.data.size := by
      dsimp only [firstData]
      omega
    refine ⟨s, frame, next, band, channels, ps, final, before, some, read, began, same,
      small, tag.trans scan, length, ?_, ?_, ?_, interval, selectors, order⟩
    · rw [start]; exact payload
    · rw [start]; exact room
    · rw [start]; exact coded scan

section
variable {f : File} {first count : Nat} {seg : Segment} {o : Order} {final : Array Squares}
    {component : Nat → Nat} {any : WalkFollowed.Any} {data : Nat → Nat} {bytes : ScanFollowed.Any}
    {j k m : Nat} {t : ScanFollowed.State} {w : WalkFollowed.State}

theorem OrderedScan.scanned (h : OrderedScan f first count seg o final)
    (reads : ∀ i, i < f.size → data i = ScanPlaces.at0 f i)
    (byte : bytes.scanByte = k) (mark : bytes.mark = m) (small : k < 2 ^ 31) (few : m < 2 ^ 31) :
    Scanned o f data bytes (firstData f first count) := by
  obtain ⟨stop, read⟩ := h.bytes
  exact ⟨reads, ⟨k, byte, small⟩, ⟨m, mark, few⟩, h.small, h.inside, stop, f.size, read⟩

/-- For a square about to be read, the reader has the DC predictor of its own
    component. Its DC and all 63 AC levels are those of exactly this place in
    the final picture. An input register may also contain bytes after the segment. -/
theorem OrderedScan.square (h : OrderedScan f first count seg o final) (numbers : Numbers o component)
    (scanned : Scanned o f data bytes (firstData f first count))
    (path : Both o component any f data bytes (firstData f first count) j t w)
    {chunk other : File} {start d part i : Nat} (segment : o.segments[j]? = some chunk)
    (same : Places.Alike chunk other d (8 * chunk.size)) (atStart : start + o.base j = w.saidWalk.bit + d)
    (here : w.saidWalk.part = part) (kind : o.kinds[part]? = some i)
    (column : w.saidWalk.x < o.across) (row : w.saidWalk.y < o.down)
    (left : o.interval = 0 ∨ w.saidWalk.done < o.interval) :
    let next := WalkFollowed.followed o component any w other start i
    ∃ l mem p, WalkFollowed.Stand o j l chunk mem ∧ WalkFollowed.There o component j l mem w ∧
      Known o component final w next other start part i p ∧
      Both o component any f data bytes (firstData f first count) j t next := by
  have walk := (Broken.both_right h.right numbers scanned path).1
  obtain ⟨l, raw, mem, stand, there⟩ := WalkFollowed.reaches_right h.right numbers walk
  have eq : raw = chunk := Option.some.inj (stand.segment.symm.trans segment)
  subst raw
  obtain ⟨_, p, _, _, known⟩ := WalkFollowed.square_right h.right numbers (any := any) stand there same atStart here kind column row left
  exact ⟨l, mem, p, stand, there, known, .walk path (.square segment same atStart here kind column row left)⟩

/-- At the last marker there is no next segment. This is where scan_ends stops,
    before it could call the program that passes a restart marker. -/
private theorem last_marker {s : ScanPlaces.Scan} {chunks : List File} {stop : Nat}
    (follows : ScanPlaces.Follows f chunks stop k m s) (reached : s.status = .marker)
    (last : s.marks + 1 = chunks.length) :
    s.passed = (ScanPlaces.bytes chunks).length ∧ marker f stop = .ok (ScanPlaces.at0 f s.place, s.place + 1) := by
  have after := ScanPlaces.segment_follows follows reached
  unfold ScanPlaces.Scan.segment at after
  dsimp only at after
  split at after
  · exact after.over rfl
  · split at after
    · exact False.elim after
    · have more : s.marks + 1 < chunks.length := (Broken.follows_passed after).1
      omega

/-- At a completed scan the exact number of segments, the last bit rounded up to a
    byte, and the marker position all agree, also with FF fill and restart markers. -/
theorem OrderedScan.finished (h : OrderedScan f first count seg o final) (numbers : Numbers o component)
    (scanned : Scanned o f data bytes (firstData f first count))
    (path : Both o component any f data bytes (firstData f first count) j t w)
    (part : w.saidWalk.part = 0) (all : w.saidWalk.y * o.across + w.saidWalk.x = o.across * o.down)
    (reached : t.saidScan.status = 1) :
    j + 1 = o.segments.length ∧ 8 * ((w.saidWalk.bit + 7) / 8) = o.base o.segments.length ∧
    w.saidWalk.done ≤ o.n ∧ t.saidScan.passed = (ScanPlaces.bytes o.segments).length ∧
    t.saidScan.at = seek f f.size (firstData f first count) + 1 := by
  obtain ⟨walk, scan, marks⟩ := Broken.both_right h.right numbers scanned path
  obtain ⟨last, bit, done⟩ := WalkFollowed.end_right h.right numbers walk part all
  obtain ⟨k, byte, small⟩ := scanned.byte
  obtain ⟨m, mark, few⟩ := scanned.mark
  obtain ⟨stop, read⟩ := h.bytes
  obtain ⟨follows, -⟩ := ScanSame.reaches_follows scanned.reads byte mark small few h.small h.inside read scan
  have allMarks : (ScanSame.scanOf t.saidScan).marks + 1 = o.segments.length := by
    simp only [ScanSame.scanOf, marks, last]
  obtain ⟨passed, marker⟩ := last_marker follows (Broken.marker_same reached) allMarks
  simp only [ScanSame.scanOf] at passed marker
  obtain ⟨found, room⟩ := coded_end read marker
  have := found.ends.1
  rw [found.seek_eq (fuel := f.size) (by omega)]
  exact ⟨last, bit, done, passed, by omega⟩
end

/-- info: 'Kotsubu.Spec.Jpeg.TablesSame.ordered_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ordered_scan
/-- info: 'Kotsubu.Spec.Jpeg.TablesSame.OrderedScan.square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OrderedScan.square
/-- info: 'Kotsubu.Spec.Jpeg.TablesSame.OrderedScan.finished' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms OrderedScan.finished

end Kotsubu.Spec.Jpeg.TablesSame
