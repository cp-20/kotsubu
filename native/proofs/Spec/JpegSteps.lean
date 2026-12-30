import Spec.JpegTableMarkers
import Spec.JpegReady

/-! # The quantization steps of the picture

Follow component j, table number and level k through the same segment bytes as `photo`.
A frame gives the identifier and table number. A scan names components by identifier.
The other scans, and later definitions of a table, must leave the component alone.
Only the table and band program is run here. The squares come from the definition. -/

namespace Kotsubu.Spec.Jpeg.TablesSame

open ReadFacts

private theorem octet_eq {data : File} {i n : Nat} (h : byte data i = .ok n) : octet data i = n :=
  (read_at h).2

/-- Besides the table program, keep just the fields needed to tell which scans have component j. -/
structure Header where
  count : Nat := 0
  progressive : Bool := false
  id : Nat := 0
  table : Nat := 0
  source : File := ⟨#[]⟩
  program : TablesFollowed.State

def beginFile (any : TablesFollowed.Any) : Header := { program := TablesFollowed.jpegSaysFile any default }

def takeFrame (any : TablesFollowed.Any) (j process : Nat) (data : File) (t : Header) : Header :=
  let count := octet data 5
  { count, progressive := decide (process = 2), source := data
    id := if j < count then octet data (6 + 3 * j) else 0
    table := if j < count then octet data (8 + 3 * j) else 0
    program := TablesFollowed.jpegSaysFrame any t.program }

def scanIds (data : File) : List Nat := (List.range (octet data 0)).map fun i => octet data (1 + 2 * i)

def scanBand (progressive : Bool) (data : File) : Band :=
  let n := data.size
  if progressive then
    { first := octet data (n - 3), last := octet data (n - 2), high := octet data (n - 1) / 16, low := octet data (n - 1) % 16 }
  else { first := 0, last := 63, high := 0, low := 0 }

def takeScan (any : TablesFollowed.Any) (j : Nat) (data : File) (t : Header) : Header :=
  if j < t.count ∧ t.id ∈ scanIds data then
    let b := scanBand t.progressive data
    { t with program := TablesFollowed.jpegSaysComponent any t.program j t.table b.first b.last b.high b.low }
  else t

def takeTables (any : TablesFollowed.Any) (data : File) (t : Header) : Header :=
  { t with program := tables any (octet data) data.size data.size (TablesFollowed.jpegSaysTables any t.program) }

def observe (any : TablesFollowed.Any) (j : Nat) (t : Header) (seg : Segment) : Header :=
  if seg.marker = 0xdb then takeTables any seg.data t
  else if 0xc0 ≤ seg.marker ∧ seg.marker ≤ 0xc2 then takeFrame any j (seg.marker - 0xc0) seg.data t
  else if seg.marker = 0xda then takeScan any j seg.data t
  else t

/-- FRAME_FITS in the reader, including all components, even those of another scan. -/
def FitsFrame (data : File) : Prop :=
  9 ≤ data.size ∧ data.size = 6 + 3 * octet data 5 ∧ octet data 5 ≠ 2 ∧ octet data 5 ≤ 4 ∧
  (octet data 0 = 8 ∨ octet data 0 = 12) ∧ (octet data 3 ≠ 0 ∨ octet data 4 ≠ 0) ∧
  ∀ i, i < octet data 5 →
    let sampling := octet data (7 + 3 * i)
    1 ≤ sampling / 16 ∧ sampling / 16 ≤ 4 ∧ 1 ≤ sampling % 16 ∧ sampling % 16 ≤ 4 ∧ octet data (8 + 3 * i) ≤ 3

/-- The SOF dimensions, raw factors and their maxima, before the C
    reader reduces a one-component frame to unit sampling. -/
structure FrameShape (data : File) (f : Frame) : Prop where
  count : f.channels.length = octet data 5
  depth : f.bits = octet data 0
  width : f.w = 256 * octet data 3 + octet data 4
  height : f.h = 256 * octet data 1 + octet data 2
  across : f.across = (f.channels.map (·.across)).foldl max 1
  down : f.down = (f.channels.map (·.down)).foldl max 1
  factors : ∀ i, ∀ hi : i < f.channels.length,
    f.channels[i].across = octet data (7 + 3 * i) / 16 ∧
    f.channels[i].down = octet data (7 + 3 * i) % 16

private theorem FrameShape.map {data : File} {f : Frame} (shape : FrameShape data f)
    (update : Channel → Channel)
    (same : ∀ c ∈ f.channels, (update c).across = c.across ∧ (update c).down = c.down) :
    FrameShape data { f with channels := f.channels.map update } := by
  refine ⟨by simpa only [List.length_map] using shape.count, shape.depth, shape.width, shape.height, ?_, ?_, ?_⟩
  · simp only [List.map_map]
    exact shape.across.trans (congrArg (List.foldl max 1)
      (List.map_congr_left fun c hc => (same c hc).1.symm))
  · simp only [List.map_map]
    exact shape.down.trans (congrArg (List.foldl max 1)
      (List.map_congr_left fun c hc => (same c hc).2.symm))
  · intro i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    have old := shape.factors i hi
    have kept := same _ (List.getElem_mem hi)
    exact ⟨kept.1.trans old.1, kept.2.trans old.2⟩

/-- What the reader knows about the whole frame and the selected component. -/
structure HasFrame (number k j : Nat) (t : Header) (f : Frame) : Prop where
  count : t.count = f.channels.length
  mode : t.progressive = f.progressive
  unique : (f.channels.map (·.id)).Nodup
  layout : FitsFrame t.source ∧ FrameShape t.source f
  channel : ∀ h : j < f.channels.length,
    t.id = f.channels[j].id ∧ t.table = f.channels[j].table ∧ t.table < 4 ∧ HasComponent number k f.channels[j] t.program.saidDqt

structure Agrees (number k j : Nat) (t : Header) (s : State) : Prop where
  table : HasTable number k s.steps t.program.saidDqt
  frame : ∀ f, s.frame = some f → HasFrame number k j t f

/-- The bytes C and Tq in the frame are exactly the fields used by the definition. -/
theorem frame_bytes {any : TablesFollowed.Any} {number k j process coded : Nat} {lines : Option Nat} {data : File} {frame : Frame}
    {t : Header} {all : Steps} (has : HasTable number k all t.program.saidDqt) (h : readFrame process coded lines data = .ok frame) :
    FitsFrame data ∧ HasFrame number k j (takeFrame any j process data t) frame := by
  unfold readFrame at h
  simp only [bind_ok, rule_is, exists_const] at h
  obtain ⟨bits, depth, hh, height, ww, width, n, count, allowed, positive, -, _, -, -, some, _, two, h⟩ := h
  split at h
  · simp [Bind.bind, Except.bind] at h
  have few : n ≤ 4 := by omega
  have not_two : n ≠ 2 := by rintro rfl; simp [supported] at two
  simp only [bind_ok, rule_is, exists_const] at h
  obtain ⟨size, components, read, distinct, factors, four, h⟩ := h
  split at h
  · simp [Bind.bind, Except.bind] at h
  simp only [bind_ok, rule_is, exists_const, pure_ok] at h
  obtain ⟨-, rfl⟩ := h
  obtain ⟨length, each⟩ := list_each read
  rw [List.length_range] at length
  simp only [decide_eq_true_eq] at distinct
  have fits : FitsFrame data := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at allowed size some positive
    rw [FitsFrame, octet_eq count, octet_eq depth]
    refine ⟨by omega, size, not_two, few, by omega, ?_, fun i hi => ?_⟩
    · have value : ww = octet data 3 * 256 + octet data 4 := (big_two width).2
      omega
    · have index : i < components.length := by omega
      have entry := each i (by simpa using hi) index
      simp only [List.getElem_range, byte_ok, pure_ok] at entry
      obtain ⟨-, -, -, entry⟩ := entry
      have sampling := List.all_eq_true.mp factors _ (List.getElem_mem index)
      have table := List.all_eq_true.mp four _ (List.getElem_mem index)
      simp only [← entry, Bool.and_eq_true, decide_eq_true_eq] at sampling table
      dsimp only [octet]
      exact ⟨sampling.1.1.1, sampling.1.1.2, sampling.1.2, sampling.2, table⟩
  have source : (takeFrame any j process data t).source = data := by rfl
  refine ⟨fits, by simp [takeFrame, octet_eq count, length], by simp [takeFrame], ?_, ?_, ?_⟩
  · simpa [List.map_map, Function.comp_def] using distinct
  · rw [source]
    refine ⟨fits, ?_⟩
    refine ⟨by simp [length, octet_eq count], (octet_eq depth).symm, ?_, ?_, ?_, ?_, ?_⟩
    · have bytes : ww = octet data 3 * 256 + octet data 4 := (big_two width).2
      rw [Nat.mul_comm] at bytes
      exact bytes
    · have bytes : hh = octet data 1 * 256 + octet data 2 := (big_two height).2
      rw [Nat.mul_comm] at bytes
      exact bytes
    · simp [List.map_map, Function.comp_def]
    · simp [List.map_map, Function.comp_def]
    · intro i hi
      simp only [List.length_map] at hi
      have entry := each i (by simpa only [List.length_range, ← length] using hi) hi
      simp only [List.getElem_range, byte_ok, pure_ok] at entry
      obtain ⟨-, -, -, entry⟩ := entry
      simp only [List.getElem_map, ← entry]
      exact ⟨rfl, rfl⟩
  · intro hj
    simp only [List.length_map] at hj
    have in_range : j < n := by omega
    have entry := each j (by simpa using in_range) hj
    simp only [List.getElem_range, byte_ok, pure_ok] at entry
    obtain ⟨-, -, -, entry⟩ := entry
    have valid := List.all_eq_true.mp four _ (List.getElem_mem hj)
    simp only [← entry, decide_eq_true_eq] at valid
    simp only [takeFrame, octet_eq count, in_range, ite_true, List.getElem_map, ← entry]
    exact ⟨rfl, rfl, Nat.lt_succ_of_le valid, (frame_right has rfl (fun _ => rfl)).2⟩

/-- The check of a progressive band in VALID_BAND. -/
def FitsBand (count : Nat) (b : Band) : Prop :=
  (if b.first = 0 then b.last = 0 else b.first ≤ b.last ∧ b.last ≤ 63 ∧ count = 1) ∧
  b.high ≤ 13 ∧ b.low ≤ 13 ∧ (b.high = 0 ∨ b.high = b.low + 1)

/-- These are exactly the fields that rule out a refusal in scan_kind for an ordinary JPEG. -/
def FitsScan (f : Frame) (data : File) : Prop :=
  let count := octet data 0
  6 ≤ data.size ∧ count ≤ f.channels.length ∧ data.size = 4 + 2 * count ∧
  (f.progressive = true → FitsBand count (scanBand f.progressive data))

/-- The selectors and the band are read from the same positions as in scan_kind and start_scan. -/
theorem scan_bytes {f : Frame} {n : Nat} {data : File} {ids : List Nat} {band : Band} (count : byte data 0 = .ok n)
    (size : data.size = 4 + 2 * n) (read : (List.range n).mapM (fun i => byte data (1 + 2 * i)) = .ok ids)
    (b : readBand f n data (1 + 2 * n) = .ok band) (nonempty : 1 ≤ n) (sub : ids.isSublist (f.channels.map (·.id))) :
    FitsScan f data ∧ scanIds data = ids ∧ scanBand f.progressive data = band := by
  obtain ⟨length, each⟩ := list_each read
  have enough := (List.isSublist_iff_sublist.mp sub).length_le
  simp only [List.length_map, List.length_range] at enough length
  have names : scanIds data = ids := by
    unfold scanIds
    rw [octet_eq count]
    apply List.ext_getElem (by simp [length])
    intro i hi hi'
    rw [List.getElem_map]
    exact octet_eq (each i (by simpa using hi) hi')
  have bandInfo : scanBand f.progressive data = band ∧ (f.progressive = true → FitsBand n band) := by
    cases mode : f.progressive with
    | false => exact ⟨(WalkFollowed.band_right mode b).symm, fun h => by cases h⟩
    | true =>
      unfold readBand at b
      simp only [byte_ok, mode, ite_true, rule_ok, pure_ok] at b
      obtain ⟨-, -, -, -, levels, precision, adds, rfl⟩ := b
      have a : data.size - 3 = 1 + 2 * n := by omega
      have d : data.size - 2 = 1 + 2 * n + 1 := by omega
      have e : data.size - 1 = 1 + 2 * n + 2 := by omega
      refine ⟨by simp [scanBand, octet, a, d, e], fun _ => ?_⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at precision adds
      refine ⟨?_, precision.1, precision.2, adds⟩
      split at levels
      · next dc => simpa [dc] using levels
      · next ac => simpa [ac, and_assoc] using levels
  unfold FitsScan
  rw [octet_eq count, bandInfo.1]
  exact ⟨⟨by omega, by omega, size, bandInfo.2⟩, names, rfl⟩

private theorem unique_name {cs : List Channel} {c d : Channel} (different : (cs.map (·.id)).Nodup)
    (a : c ∈ cs) (b : d ∈ cs) (eq : c.id = d.id) : c = d := by
  induction cs with
  | nil => cases a
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at different
    rcases List.mem_cons.mp a with rfl | ca <;> rcases List.mem_cons.mp b with rfl | cb
    · rfl
    · exact False.elim (different.1 (List.mem_map.mpr ⟨_, cb, eq.symm⟩))
    · exact False.elim (different.1 (List.mem_map.mpr ⟨_, ca, eq⟩))
    · exact ih different.2 ca cb

/-- Starting a channel leaves its name and number alone. After its first scan the same steps are required. -/
theorem start_keeps {c next : Channel} {all : Steps} {b : Band} {baseline : Bool} (h : c.start all b baseline = .ok next) :
    next.id = c.id ∧ next.table = c.table ∧ next.steps = all.lookup c.table ∧ (c.steps.isSome → next.steps = c.steps) := by
  unfold Channel.start at h
  split at h
  case h_2 => cases h
  case h_1 steps found =>
    simp only [rule_ok, pure_ok] at h
    obtain ⟨same, -, -, -, rfl⟩ := h
    refine ⟨rfl, rfl, found.symm, ?_⟩
    cases old : c.steps <;> simp [old] at same ⊢
    exact same.symm

def withSquares (c : Channel) (squares : Squares) : Channel := { c with squares }

def replaceChannel (new : List Channel) (c : Channel) : Channel := (new.find? (·.id = c.id)).getD c

private theorem replace_id (new : List Channel) (c : Channel) : (replaceChannel new c).id = c.id := by
  unfold replaceChannel
  cases found : new.find? (·.id = c.id) with
  | none => rfl
  | some d => simpa using List.find?_some found

/-- Linking the component back to the scan matters when a progressive scan has only one of several components.
    Even after entropy decoding replaces the squares, the identifier selects the same channel. -/
theorem scan_channel {cs started : List Channel} {all : Steps} {b : Band} {baseline : Bool} {ids : List Nat}
    {grids : List Squares} {c : Channel} (names : (cs.map (·.id)).Nodup) (here : c ∈ cs)
    (read : (cs.filter (ids.contains ·.id)).mapM (·.start all b baseline) = .ok started)
    (size : grids.length = started.length) :
    let after := replaceChannel (started.zipWith withSquares grids) c
    if c.id ∈ ids then ∃ d g, c.start all b baseline = .ok d ∧ after = withSquares d g else after = c := by
  obtain ⟨length, each⟩ := list_each read
  dsimp only [replaceChannel]
  cases found : (started.zipWith withSquares grids).find? (·.id = c.id) with
  | none =>
    split
    · next picked =>
      have member : c ∈ cs.filter (ids.contains ·.id) := List.mem_filter.mpr ⟨here, by simpa using picked⟩
      obtain ⟨i, small, entry⟩ := List.getElem_of_mem member
      have hs : i < started.length := by omega
      have part : i < (started.zipWith withSquares grids).length := by simp [size, hs]
      have missed := List.find?_eq_none.mp found _ (List.getElem_mem part)
      rw [List.getElem_zipWith] at missed
      have same := (start_keeps (each i small hs)).1.trans (congrArg Channel.id entry)
      exact False.elim (missed (decide_eq_true same))
    · rfl
  | some d =>
    have id : d.id = c.id := by simpa using List.find?_some found
    obtain ⟨i, small, entry⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some found)
    rw [List.getElem_zipWith] at entry
    rw [List.length_zipWith] at small
    have hs : i < started.length := by omega
    have hc : i < (cs.filter (ids.contains ·.id)).length := by omega
    have starts := each i hc hs
    obtain ⟨mem, picked⟩ := List.mem_filter.mp (List.getElem_mem hc)
    have same := (start_keeps starts).1.symm.trans ((congrArg Channel.id entry).trans id)
    have chosen := unique_name names mem here same
    rw [chosen] at starts picked
    rw [ite_eq_left (by simpa using picked)]
    exact ⟨_, _, starts, entry.symm⟩

/-- The result of an SOS, including the replacement of the squares by the decoded ones.
    Both sequential and progressive scans use the same argument. -/
theorem scan_agrees {number k j : Nat} {t : Header} {s : State} {f next : Frame} {data : File} {coded : List File}
    (inside : k < 64) (has : HasTable number k s.steps t.program.saidDqt) (seen : HasFrame number k j t f)
    (read : s.scan f data coded = .ok next) :
    let u := takeScan (following number k j) j data t
    HasTable number k s.steps u.program.saidDqt ∧ HasFrame number k j u next := by
  unfold State.scan at read
  simp only [bind_ok, rule_is, exists_const, pure_ok] at read
  obtain ⟨n, count, range, size, ids, readIds, sub, band, readBand, started, starts, parts, -, -, final, decoded, rfl⟩ := read
  simp only [Bool.and_eq_true, decide_eq_true_eq] at range
  obtain ⟨-, selectors, fields⟩ := scan_bytes count (of_decide_eq_true size) readIds readBand range.1 sub
  have shapes := WalkFollowed.intervals_shape _ _ _ _ decoded
  have length : final.toList.length = started.length := by
    simpa [WalkFollowed.shape] using congrArg Array.size shapes
  let new := started.zipWith withSquares final.toList
  let u := takeScan (following number k j) j data t
  have keeps : u.count = t.count ∧ u.progressive = t.progressive := by
    unfold u takeScan
    split <;> exact ⟨rfl, rfl⟩
  have step : ∀ h : j < f.channels.length,
      let c := replaceChannel new f.channels[j]
      HasTable number k s.steps u.program.saidDqt ∧ u.id = c.id ∧ u.table = c.table ∧ u.table < 4 ∧ HasComponent number k c u.program.saidDqt := by
    intro hj
    obtain ⟨name, slot, bound, before⟩ := seen.channel hj
    have chosen := scan_channel seen.unique (List.getElem_mem hj) starts length
    by_cases picked : f.channels[j].id ∈ ids
    · rw [ite_eq_left picked] at chosen
      obtain ⟨d, grid, start, same⟩ := chosen
      obtain ⟨tables, component⟩ := component_right (any := following number k j) rfl rfl inside has before start
      have move : u = { t with program :=
          TablesFollowed.jpegSaysComponent (following number k j) t.program j f.channels[j].table band.first band.last band.high band.low } := by
        simp only [u, takeScan, seen.count, seen.mode, selectors, fields, slot, name, hj, picked, and_self, ite_true]
      have stable := start_keeps start
      dsimp only [new]
      rw [same, move]
      exact ⟨tables, name.trans stable.1.symm, slot.trans stable.2.1.symm, bound,
        component.begun, component.kept, component.first, component.low⟩
    · rw [ite_eq_right picked] at chosen
      have stays : u = t := by simp [u, takeScan, name, selectors, picked]
      dsimp only [new]
      rw [stays, chosen]
      exact ⟨has, name, slot, bound, before⟩
  change HasTable number k s.steps u.program.saidDqt ∧
    HasFrame number k j u { f with channels := f.channels.map (replaceChannel new) }
  constructor
  · by_cases hj : j < f.channels.length
    · exact (step hj).1
    · have stays : u = t := by simp [u, takeScan, seen.count, hj]
      exact stays.symm ▸ has
  · refine ⟨by simp [keeps.1, seen.count], keeps.2.trans seen.mode, ?_, ?_, ?_⟩
    · simpa [List.map_map, Function.comp_def, replace_id] using seen.unique
    · have source : u.source = t.source := by unfold u takeScan; split <;> rfl
      rw [source]
      refine ⟨seen.layout.1, seen.layout.2.map (replaceChannel new) ?_⟩
      intro c mem
      have chosen := scan_channel seen.unique mem starts length
      dsimp only [new]
      split at chosen
      · obtain ⟨d, grid, start, same⟩ := chosen
        rw [same]
        unfold Channel.start at start
        split at start
        · simp only [rule_ok, pure_ok] at start
          obtain ⟨-, -, -, -, rfl⟩ := start
          exact ⟨rfl, rfl⟩
        · cases start
      · rw [chosen]
        exact ⟨rfl, rfl⟩
    · intro h
      simp only [List.getElem_map]
      exact (step (by simpa using h)).2

/-- A later DQT may change the table, but the component keeps the steps it already took. -/
theorem tables_agree {number k j : Nat} {t : Header} {s : State} {data : File} {new : Steps}
    (four : number < 4) (inside : k < 64) (small : data.size < 2 ^ 31) (right : Agrees number k j t s)
    (read : readSteps data 0 s.steps data.size = .ok new) :
    Agrees number k j (takeTables (following number k j) data t) { s with steps := new } := by
  obtain ⟨steps, same⟩ := segment_right (data := octet data) (any := following number k j) (fun _ _ => rfl) small rfl rfl four inside right.table read
  refine ⟨steps, fun f frame => ?_⟩
  have old := right.frame f frame
  refine ⟨old.count, old.mode, old.unique, old.layout, fun hj => ?_⟩
  obtain ⟨name, slot, bound, stored⟩ := old.channel hj
  obtain ⟨begun, kept, first, low⟩ := same
  exact ⟨name, slot, bound, begun.trans stored.begun, fun eq a is => kept.trans (stored.kept eq a is),
    first.trans stored.first, low.trans stored.low⟩

private theorem Agrees.unchanged {number k j : Nat} {t : Header} {s next : State} (right : Agrees number k j t s)
    (table : next.steps = s.steps) (frame : next.frame = s.frame) : Agrees number k j t next := by
  exact ⟨table.symm ▸ right.table, fun f h => right.frame f (frame.symm.trans h)⟩

/-- All the markers accepted by the JPEG definition. -/
theorem observe_right {number k j : Nat} {t : Header} {s next : State} {seg : Segment} (four : number < 4) (inside : k < 64)
    (small : seg.data.size < 2 ^ 31) (right : Agrees number k j t s) (h : s.next seg = .ok next) :
    Agrees number k j (observe (following number k j) j t seg) next := by
  unfold State.next at h
  dsimp only at h
  split at h
  case h_1 marker =>
    simp only [bind_ok, pure_ok] at h
    obtain ⟨new, read, rfl⟩ := h
    simpa [observe, marker] using tables_agree four inside small right read
  case h_2 marker =>
    simp only [bind_ok, pure_ok] at h
    obtain ⟨_, -, rfl⟩ := h
    simp only [observe, marker]
    exact right.unchanged rfl rfl
  case h_3 marker =>
    simp only [bind_ok, rule_is, pure_ok] at h
    obtain ⟨-, -, _, -, rfl⟩ := h
    simp only [observe, marker]
    exact right.unchanged rfl rfl
  case h_4 marker _ | h_5 marker _ | h_6 marker _ =>
    simp only [bind_ok, pure_ok] at h
    obtain ⟨f, read, rfl⟩ := h
    have take : observe (following number k j) j t seg = takeFrame (following number k j) j (seg.marker - 0xc0) seg.data t := by
      simp [observe, marker]
    rw [take]
    refine ⟨⟨right.table.fine, right.table.known, right.table.step⟩, fun g frame => ?_⟩
    have same : f = g := Option.some.inj frame
    exact same ▸ (frame_bytes right.table read).2
  case h_7 f marker some =>
    simp only [bind_ok, pure_ok] at h
    obtain ⟨after, read, rfl⟩ := h
    obtain ⟨table, seen⟩ := scan_agrees inside right.table (right.frame f some) read
    simp only [observe, marker]
    refine ⟨table, fun g frame => ?_⟩
    have same : after = g := Option.some.inj frame
    exact same ▸ seen
  case h_8 marker _ =>
    simp only [bind_ok, rule_is, pure_ok] at h
    obtain ⟨-, -, -, -, rfl⟩ := h
    simpa [observe, marker] using right
  case h_9 marker =>
    rw [pure_ok] at h
    subst h
    simpa [observe, marker] using right
  case h_10 =>
    split at h
    · next other =>
      rw [pure_ok] at h
      subst h
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at other
      have large : 0xdb < seg.marker := by omega
      simp [observe, show seg.marker ≠ 0xdb by omega, show ¬seg.marker ≤ 0xc2 by omega, show seg.marker ≠ 0xda by omega, right]
    · repeat' split at h
      all_goals cases h

/-- The loop over any prefix of a picture, including the segments between two scans. -/
theorem through_segments {number k j : Nat} (four : number < 4) (inside : k < 64) :
    ∀ (segs : List Segment) (s last : State) (t : Header), (∀ seg ∈ segs, seg.data.size < 2 ^ 31) →
      Agrees number k j t s → segs.foldlM WalkFollowed.step s = .ok last →
      Agrees number k j (segs.foldl (observe (following number k j) j) t) last := by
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
    exact (observe_right four inside (small seg (by simp)) right read).unchanged rfl rfl

/-- The state used by photo, with the size and height information from the whole file. -/
def initial (segs : List Segment) (strict : Bool) : State :=
  { strict, coded := (segs.flatMap fun s => s.coded.map (·.size)).sum, lines := linesBehind segs }

/-- The definition takes the step array of the channel, in wave order, when assembling a photo. -/
private theorem photo_channels {segs : List Segment} {strict : Bool} {p : Photo} (valid : photo segs strict = .ok p) :
    ∃ s f, segs.foldlM WalkFollowed.step (initial segs strict) = .ok s ∧ s.frame = some f ∧
      ∀ j (hp : j < p.components.length), ∃ (hf : j < f.channels.length) (steps : Array Nat),
        f.channels[j].steps = some steps ∧ p.components[j].steps = rows steps ∧
        (strict = true → ∀ k, k < 64 → f.channels[j].low k = some 0) := by
  unfold photo at valid
  simp only [bind_ok] at valid
  obtain ⟨s, read, valid⟩ := valid
  split at valid
  case h_2 => cases valid
  next f there =>
    simp only [bind_ok, rule_is, exists_const, pure_ok] at valid
    obtain ⟨-, done, components, filled, rfl⟩ := valid
    obtain ⟨length, each⟩ := list_each filled
    refine ⟨s, f, read, there, fun j hp => ?_⟩
    have index : j < components.length := hp
    have hj : j < f.channels.length := by omega
    have component := each j hj index
    split at component
    case h_2 => cases component
    next steps got =>
      simp only [rule_ok, pure_ok] at component
      refine ⟨hj, steps, got, ?_, ?_⟩
      · change components[j].steps = _
        rw [← component.2]
      · intro yes k hk
        simp only [yes, Bool.not_true, Bool.false_or, List.all_eq_true, List.mem_range, decide_eq_true_eq] at done
        exact done _ (List.getElem_mem hj) k hk

/-- What the little program has at the end, for component j, table number and level k. -/
def result (segs : List Segment) (number k j : Nat) : TablesFollowed.SaidDqt :=
  let any := following number k j
  (segs.foldl (observe any j) (beginFile any)).program.saidDqt

/-- Run a table program on the file itself. It only uses the marker, the
    two length bytes and the payload. It does not ask for a list of segments
    or decode squares to find where the next table begins. -/
def readHeaders {α : Type} (f : File) (visit : α → Segment → α) : Nat → Nat → α → α
  | 0, _, t => t
  | fuel + 1, i, t =>
    let pos := seek f f.size i
    let marker := octet f (pos + 1)
    if marker = 0xd9 then t else
      let next := pos + 2 + headerLength f pos
      let data := f.extract (pos + 4) next
      readHeaders f visit fuel next (visit t { marker, data })

theorem readHeaders_eq {α : Type} {f : File} {i : Nat} {segs : List Segment} (headers : Headers f i segs)
    (visit : α → Segment → α) (onlyHeader : ∀ t seg, visit t { marker := seg.marker, data := seg.data } = visit t seg) :
    ∀ fuel t, readHeaders f visit fuel i t = (segs.take fuel).foldl visit t := by
  induction headers with
  | last found endOfImage =>
    intro fuel t
    have := found.ends.1
    cases fuel with
    | zero => rfl
    | succ n => simp [readHeaders, found.seek_eq (fuel := f.size) (by omega), endOfImage]
  | @more i pos seg rest found marker more length _ payload _ _ ih =>
    intro fuel t
    have := found.ends.1
    cases fuel with
    | zero => rfl
    | succ n =>
      have next : pos + 2 + headerLength f pos = pos + 4 + seg.data.size := by omega
      simp only [readHeaders, found.seek_eq (fuel := f.size) (by omega), marker, more, ite_false, List.take_succ_cons, List.foldl_cons]
      rw [next, ← payload, onlyHeader t seg]
      exact ih n (visit t seg)

def takeBytes (f : File) (any : TablesFollowed.Any) (j : Nat) := readHeaders f (observe any j)

theorem bytes_agree {f : File} {i : Nat} {segs : List Segment} (headers : Headers f i segs)
    (any : TablesFollowed.Any) (j : Nat) : ∀ fuel t,
    takeBytes f any j fuel i t = (segs.take fuel).foldl (observe any j) t :=
  readHeaders_eq headers _ (fun _ _ => rfl)

def fromBytes (f : File) (i fuel number k j : Nat) : TablesFollowed.SaidDqt :=
  let any := following number k j
  (takeBytes f any j fuel i (beginFile any)).program.saidDqt

theorem bytes_prefix {f : File} {i : Nat} {segs earlier rest : List Segment} (headers : Headers f i segs)
    (parts : segs = earlier ++ rest) (number k j : Nat) :
    fromBytes f i earlier.length number k j = result earlier number k j := by
  simp only [fromBytes, bytes_agree headers, parts, List.take_left, result]

theorem from_start {segs all : List Segment} {strict : Bool} {s : State} (small : ∀ seg ∈ segs, seg.data.size < 2 ^ 16)
    (read : segs.foldlM WalkFollowed.step (initial all strict) = .ok s) (j number k : Nat) (four : number < 4) (inside : k < 64) :
    let any := following number k j
    Agrees number k j (segs.foldl (observe any j) (beginFile any)) s := by
  refine through_segments four inside segs (initial all strict) s _ (fun seg here => ?_) ?_ read
  · have := small seg here
    omega
  · exact ⟨file_right (following number k j) default number k, fun _ h => by cases h⟩

/-- At any cut between segments the active table can differ from the one
    already kept by a component. HasComponent also gives the exact number of
    missing bits at each level, including -1 before its first scan. -/
theorem prefix_steps {f : File} {i : Nat} {segs earlier rest : List Segment} {strict : Bool} {p : Photo}
    (parsed : segments f i f.size = .ok segs) (valid : photo segs strict = .ok p) (parts : segs = earlier ++ rest) :
    ∃ s, earlier.foldlM WalkFollowed.step (initial segs strict) = .ok s ∧
      ∀ j number k, number < 4 → k < 64 →
        HasTable number k s.steps (fromBytes f i earlier.length number k j) ∧
        ∀ frame, s.frame = some frame → ∀ hj : j < frame.channels.length,
          HasComponent number k frame.channels[j] (fromBytes f i earlier.length number k j) := by
  obtain ⟨s, _, read, -⟩ := photo_channels valid
  rw [parts, List.foldlM_append, bind_ok, ← parts] at read
  obtain ⟨here, front, -⟩ := read
  have small : ∀ seg ∈ earlier, seg.data.size < 2 ^ 16 := fun seg mem => (headers_agree parsed).small seg (by simp [parts, mem])
  refine ⟨here, front, fun j number k four inside => ?_⟩
  rw [bytes_prefix (headers_agree parsed) parts]
  have right := from_start small front j number k four inside
  exact ⟨right.table, fun frame eq hj => ((right.frame frame eq).channel hj).2.2.2⟩

/-- No prefix of a valid picture can give the reason checked at a table or precision refusal.
    The component can be in any scan, including one that adds a single bit. -/
theorem accepts_tables {f : File} {i : Nat} {segs earlier rest : List Segment} {strict : Bool} {p : Photo}
    (parsed : segments f i f.size = .ok segs) (valid : photo segs strict = .ok p) (parts : segs = earlier ++ rest)
    (j : Nat) {table level : Int} (tables : table < 4) (levels : level < 64)
    (refusal : ∀ number k : Nat, number < 4 → k < 64 → Reason (following number k j) j table level (fromBytes f i earlier.length number k j)) : False := by
  obtain ⟨_, _, right⟩ := prefix_steps parsed valid parts
  exact never_refused (j := j) tables levels (fun any => (takeBytes f any j earlier.length i (beginFile any)).program.saidDqt)
    (fun n k a b => (right j n k a b).1.fine) refusal

private theorem wave_level : ∀ wave, wave < 64 → zigzag[wave]! < 64 := by decide +kernel

/-- Every component of the photo has a table number in range. For every wave, the step retained by
    the reader's program is the one used in the photo. In a complete (strict) photo no bits are missing. -/
theorem photo_steps {segs : List Segment} {strict : Bool} {p : Photo} (small : ∀ seg ∈ segs, seg.data.size < 2 ^ 16)
    (valid : photo segs strict = .ok p) (j : Nat) (hj : j < p.components.length) :
    ∃ number, number < 4 ∧ ∀ wave, wave < 64 →
      let seen := result segs number zigzag[wave]! j
      seen.wrong = 0 ∧ seen.begun = 1 ∧ seen.kept = (p.components[j].steps[wave]! : Nat) ∧ (strict = true → seen.low = 0) := by
  obtain ⟨s, f, read, frame, channels⟩ := photo_channels valid
  obtain ⟨hf, steps, start, order, complete⟩ := channels j hj
  have right := from_start small read j
  have bound := ((right 0 0 (by decide) (by decide)).frame f frame).channel hf
  have four : f.channels[j].table < 4 := bound.2.1 ▸ bound.2.2.1
  refine ⟨f.channels[j].table, four, fun wave hw => ?_⟩
  have final := right _ _ four (wave_level wave hw)
  have tracked := ((final.frame f frame).channel hf).2.2.2
  have index : wave < zigzag.size := hw
  have rows_at : p.components[j].steps[wave]! = steps[zigzag[wave]!]! := by
    rw [order, rows, getElem!_pos _ wave (by simpa using index), Array.getElem_map, getElem!_pos _ wave index]
  refine ⟨final.table.fine, ?_, ?_, ?_⟩
  · simpa [result, start] using tracked.begun
  · rw [rows_at]
    exact tracked.kept rfl steps start
  · intro strict
    simpa [result, complete strict _ (wave_level wave hw), missing] using tracked.low

/-- Each step of the JPEG picture in the returned movie agrees with the table program on its segment bytes. -/
theorem file_steps {f : File} {m : Movie} (read : readJpeg f = .ok m) :
    ∃ i segs p, start f = .ok i ∧ Beginning f i ∧ segments f i f.size = .ok segs ∧ Headers f i segs ∧ photo segs = .ok p ∧
      m.steps = [{ place := ⟨0, 0, p.w, p.h⟩, image := .photo p }] ∧
      ∀ j (hj : j < p.components.length), ∃ number, number < 4 ∧ ∀ wave, wave < 64 →
        let seen := fromBytes f i f.size number zigzag[wave]! j
        seen.wrong = 0 ∧ seen.begun = 1 ∧ seen.kept = (p.components[j].steps[wave]! : Nat) := by
  unfold readJpeg at read
  simp only [bind_ok, pure_ok] at read
  obtain ⟨i, first, segs, parsed, p, valid, rfl⟩ := read
  refine ⟨i, segs, p, first, beginning first parsed, parsed, headers_agree parsed, valid, rfl, fun j hj => ?_⟩
  obtain ⟨number, four, all⟩ := photo_steps ((headers_agree parsed).small) valid j hj
  have enough := (headers_agree parsed).enough
  refine ⟨number, four, fun wave inside => ?_⟩
  simp only [fromBytes, bytes_agree (headers_agree parsed), List.take_of_length_le (show segs.length ≤ f.size by omega)]
  exact ⟨(all wave inside).1, (all wave inside).2.1, (all wave inside).2.2.1⟩

/-- info: 'Kotsubu.Spec.Jpeg.TablesSame.file_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms file_steps
/-- info: 'Kotsubu.Spec.Jpeg.TablesSame.prefix_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prefix_steps
/-- info: 'Kotsubu.Spec.Jpeg.TablesSame.accepts_tables' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accepts_tables

end Kotsubu.Spec.Jpeg.TablesSame
