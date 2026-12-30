import Spec.Jpeg
import Spec.JpegOrder
import Spec.JpegUnits
import Spec.ReadFacts

/-! # A scan of a valid baseline file has the order of JpegOrder.lean

`Order.Right` is a list of conditions. Here they follow from `State.scan`, which `readJpeg` calls for each scan: about
the codes and the components, `Ready` has what is true in front of every scan. -/

namespace Kotsubu.Spec.Jpeg.WalkFollowed

open Places (valid)

/-- What is true about a component until it's in a scan -/
structure Unread (frame : Frame) (c : Channel) : Prop where
  width : c.squares.w = ceil frame.w (8 * frame.across) * c.across
  height : c.squares.h = ceil frame.h (8 * frame.down) * c.down
  factors : 0 < c.across ∧ 0 < c.down
  blank : c.low 0 = none → ∀ x y, (c.squares.get? x y).getD Jpeg.blank = Jpeg.blank

/-- What is true in front of every scan of a baseline file. JpegReady.lean proves that. -/
structure Ready (st : Jpeg.State) (frame : Frame) : Prop where
  codes : ∀ p ∈ st.codes, valid p.2
  channels : ∀ c ∈ frame.channels, Unread frame c
  sequential : frame.progressive = false
  bits : frame.bits = 8
  size : 0 < frame.w ∧ 0 < frame.h
  factors : 0 < frame.across ∧ 0 < frame.down

/-- The order of a scan with these components. `size` is that of a component on its own. -/
def orderOf (st : Jpeg.State) (frame : Frame) (band : Band) (channels : List Channel) (parts : List Part) (coded : List File) : Order where
  scan := { toBand := band, parts, progressive := frame.progressive, bits := frame.bits, strict := st.strict }
  interval := st.interval
  segments := coded
  units := frame.units channels parts
  squares := (channels.map (·.squares)).toArray
  across := match channels with | [c] => (frame.size c).1 | _ => ceil frame.w (8 * frame.across)
  down := match channels with | [c] => (frame.size c).2 | _ => ceil frame.h (8 * frame.down)
  kinds := match channels with | [_] => [0] | _ => kindsOf parts

/- ---- Sizes ---- -/

theorem ceil_positive {n d : Nat} (hn : 0 < n) (hd : 0 < d) : 0 < ceil n d := by
  unfold ceil
  exact Nat.div_pos (by omega) hd

theorem ceil_most {n d k : Nat} (hd : 0 < d) : ceil n d ≤ k ↔ n ≤ k * d := by
  unfold ceil
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

/-- The squares of a component on its own are among those of whole MCUs. -/
theorem size_inside {n most factor : Nat} (hm : 0 < most) : ceil (ceil (n * factor) most) 8 ≤ ceil n (8 * most) * factor := by
  rw [ceil_most (by omega), ceil_most hm]
  have whole : n ≤ ceil n (8 * most) * (8 * most) := (ceil_most (by omega)).mp (Nat.le_refl _)
  calc n * factor ≤ ceil n (8 * most) * (8 * most) * factor := Nat.mul_le_mul_right _ whole
    _ = ceil n (8 * most) * factor * 8 * most := by ac_rfl

/- ---- Codes ---- -/

theorem of_lookup {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  obtain ⟨before, behind, rfl, -⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem typical_valid : ∀ p ∈ typical, valid p.2 := by decide +kernel

theorem code_valid {st : Jpeg.State} {frame : Frame} {number : Nat} {code : Code} (known : ∀ p ∈ st.codes, valid p.2)
    (h : st.code frame true number = .ok code) : valid code := by
  unfold State.code at h
  simp only [Bool.not_true, Bool.false_eq_true, ite_false] at h
  split at h
  · next found =>
    simp only [ReadFacts.rule_ok, pure, Except.pure, Except.ok.injEq] at h
    have same := h.2
    subst same
    have member := of_lookup found
    rw [List.mem_append] at member
    rcases member with old | new
    · exact known _ old
    · split at new
      · simp at new
      · exact typical_valid _ new
  · cases h

/- ---- The header of the scan ---- -/

theorem band_right {frame : Frame} {n i : Nat} {data : File} {band : Band} (sequential : frame.progressive = false)
    (h : readBand frame n data i = .ok band) : band = { first := 0, last := 63, high := 0, low := 0 } := by
  unfold readBand at h
  simp only [ReadFacts.bind_ok, sequential, Bool.false_eq_true, ite_false, ReadFacts.rule_is, exists_const] at h
  obtain ⟨first, -, last, -, high, -, low, -, holds, same⟩ := h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at holds
  simp only [pure, Except.pure, Except.ok.injEq] at same
  rw [← same]
  obtain ⟨⟨⟨rfl, -⟩, high⟩, low⟩ := holds
  simp [high, low]

theorem start_right {c next : Channel} {steps : Steps} {band : Band} {baseline : Bool} (first : band = { first := 0, last := 63, high := 0, low := 0 })
    (h : c.start steps band baseline = .ok next) :
    next.squares = c.squares ∧ next.across = c.across ∧ next.down = c.down ∧ next.low 0 = some 0 ∧ c.low 0 = none := by
  subst first
  unfold Channel.start at h
  dsimp only at h
  split at h
  · simp only [ReadFacts.bind_ok, ReadFacts.rule_is, exists_const] at h
    obtain ⟨-, -, -, new, same⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq] at same
    rw [← same]
    refine ⟨rfl, rfl, rfl, by simp, ?_⟩
    rw [List.all_eq_true] at new
    simpa using new 0 (by simp)
  · cases h

theorem parts_right {st : Jpeg.State} {frame : Frame} {band : Band} {channels : List Channel} {data : File} {parts : List Part}
    (known : ∀ p ∈ st.codes, valid p.2) (first : band = { first := 0, last := 63, high := 0, low := 0 })
    (h : st.parts frame band channels data = .ok parts) :
    parts.length = channels.length ∧ ∀ (i : Nat) (p : Part), parts[i]? = some p →
      ∃ c, channels[i]? = some c ∧ p.across = c.across ∧ p.down = c.down ∧ valid p.dc ∧ valid p.ac := by
  subst first
  unfold State.parts at h
  obtain ⟨length, each⟩ := ReadFacts.list_each h
  rw [List.length_zipIdx] at length
  refine ⟨length, fun i p hp => ?_⟩
  obtain ⟨lt, same⟩ := List.getElem?_eq_some_iff.mp hp
  have one := each i (by rw [List.length_zipIdx]; omega) lt
  rw [same] at one
  simp only [List.getElem_zipIdx, ReadFacts.bind_ok, ReadFacts.rule_is, exists_const] at one
  obtain ⟨_, -, _, -, -, dc, hdc, ac, hac, made⟩ := one
  simp only [pure, Except.pure, Except.ok.injEq] at made
  subst made
  exact ⟨channels[i], List.getElem?_eq_getElem (by omega), rfl, rfl, code_valid known (by simpa using hdc), code_valid known (by simpa using hac)⟩

/-- The start of the scan, before any levels are read. Keep the original
    identifiers and sampling factors, even if two components use the same codes. -/
structure Started (st : Jpeg.State) (frame : Frame) (data : File) (band : Band)
    (channels : List Channel) (parts : List Part) : Prop where
  header : ∃ n ids, byte data 0 = .ok n ∧ 1 ≤ n ∧ n ≤ 4 ∧ data.size = 4 + 2 * n ∧
    (List.range n).mapM (fun i => byte data (1 + 2 * i)) = .ok ids ∧
    ids.isSublist (frame.channels.map (·.id)) ∧ readBand frame n data (1 + 2 * n) = .ok band ∧
    (frame.channels.filter (ids.contains ·.id)).mapM (·.start st.steps band frame.baseline) = .ok channels
  length : parts.length = channels.length
  factors : ∀ (i : Nat) (p : Part), parts[i]? = some p →
    ∃ c : Channel, channels[i]? = some c ∧ p.across = c.across ∧ p.down = c.down

/-- The association between the final array of a scan and the frame of the photo. -/
def afterScan (frame : Frame) (channels : List Channel) (final : Array Squares) : Frame :=
  let read := channels.zipWith (fun c squares => { c with squares }) final.toList
  { frame with channels := frame.channels.map fun c => (read.find? (·.id = c.id)).getD c }

/-- **Each scan of a valid baseline file is a right order**, for the scan, the segments and the squares that the definition has there. -/
theorem scan_right {st : Jpeg.State} {frame next : Frame} {data : File} {coded : List File} (ready : Ready st frame)
    (small : 8 * (coded.map (·.size)).sum < 2 ^ 64) (h : st.scan frame data coded = .ok next) :
    ∃ band channels parts final, (orderOf st frame band channels parts coded).Right final ∧
      st.parts frame band channels data = .ok parts ∧ Started st frame data band channels parts ∧
      (∀ c ∈ channels, Unread frame c ∧ c.low 0 = some 0) ∧
      next = afterScan frame channels final := by
  unfold State.scan at h
  simp only [ReadFacts.bind_ok, ReadFacts.rule_is, exists_const] at h
  obtain ⟨n, count_byte, count, length_bytes, ids, read_ids, sub, band, read_band, channels, start, parts, read_parts, ten, final, read, same⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq] at same
  have band_eq := band_right ready.sequential read_band
  obtain ⟨parts_length, parts_each⟩ := parts_right ready.codes band_eq read_parts
  obtain ⟨start_length, start_each⟩ := ReadFacts.list_each start
  have old : ∀ c ∈ channels, ∃ b ∈ frame.channels, b.low 0 = none ∧ c.squares = b.squares ∧ c.across = b.across ∧ c.down = b.down ∧ c.low 0 = some 0 := by
    intro c hc
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem hc
    have := start_right band_eq (start_each i (by omega) lt)
    exact ⟨_, List.filter_sublist.subset (List.getElem_mem (by omega)), this.2.2.2.2, this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩
  have width : ∀ c ∈ channels, c.squares.w = ceil frame.w (8 * frame.across) * c.across ∧ c.squares.h = ceil frame.h (8 * frame.down) * c.down ∧ 0 < c.across ∧ 0 < c.down ∧
      ∀ x y, (c.squares.get? x y).getD Jpeg.blank = Jpeg.blank := by
    intro c hc
    obtain ⟨b, hb, low, squares, across, down, -⟩ := old c hc
    have u := ready.channels b hb
    rw [squares, across, down]
    exact ⟨u.width, u.height, u.factors.1, u.factors.2, u.blank low⟩
  -- There is a component.
  have one : channels ≠ [] := by
    intro none
    rw [none, List.length_nil] at start_length
    have nothing := List.length_eq_zero_iff.mp start_length.symm
    obtain ⟨length, -⟩ := ReadFacts.list_each read_ids
    rw [List.length_range] at length
    simp only [Bool.and_eq_true, decide_eq_true_eq] at count sub
    obtain ⟨id, more, rfl⟩ := List.exists_cons_of_ne_nil (fun h => by rw [h, List.length_nil] at length; omega : ids ≠ [])
    have member := (List.isSublist_iff_sublist.mp sub).subset (List.mem_cons_self)
    obtain ⟨c, hc, id_eq⟩ := List.mem_map.mp member
    have : c ∈ frame.channels.filter ((id :: more).contains ·.id) := by simp [hc, id_eq]
    rw [nothing] at this
    simp at this
  have cells : ∀ p, cell (channels.map (·.squares)).toArray p = blank := by
    intro p
    unfold cell
    cases h : (channels.map (·.squares)).toArray[p.part]? with
    | none => rfl
    | some g =>
      simp only [List.getElem?_toArray, List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h
      exact (width c (List.mem_of_getElem? hc)).2.2.2.2 _ _
  have valid_parts : ∀ p ∈ parts, valid p.dc ∧ valid p.ac := by
    intro p hp
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨c, -, -, -, codes⟩ := parts_each i _ (List.getElem?_eq_getElem lt)
    exact codes
  have began : Started st frame data band channels parts := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at count length_bytes
    refine ⟨⟨n, ids, count_byte, count.1, count.2, length_bytes, read_ids, sub, read_band, start⟩, parts_length, ?_⟩
    intro i p h
    obtain ⟨c, found, wide, high, -⟩ := parts_each i p h
    exact ⟨c, found, wide, high⟩
  refine ⟨band, channels, parts, final, ?_, read_parts, began, fun c hc => ?_, same.symm⟩
  case refine_2 =>
    obtain ⟨w_eq, h_eq, across, down, -⟩ := width c hc
    obtain ⟨_, -, -, -, -, -, low⟩ := old c hc
    exact ⟨⟨w_eq, h_eq, ⟨across, down⟩, fun none => by rw [low] at none; cases none⟩, low⟩
  obtain ⟨c, more, rfl⟩ := List.exists_cons_of_ne_nil one
  cases more with
  | nil =>
    obtain ⟨w_eq, h_eq, across, down, -⟩ := width c (by simp)
    have wide : 0 < (frame.size c).1 := by
      unfold Frame.size
      exact ceil_positive (ceil_positive (Nat.mul_pos ready.size.1 across) ready.factors.1) (by omega)
    have high : 0 < (frame.size c).2 := by
      unfold Frame.size
      exact ceil_positive (ceil_positive (Nat.mul_pos ready.size.2 down) ready.factors.2) (by omega)
    have length : (alone (frame.size c).1 (frame.size c).2).length = (frame.size c).1 * (frame.size c).2 := by simp [alone, places]
    constructor
    case read => exact read
    case band => exact band_eq
    case sequential => exact ready.sequential
    case bits => exact ready.bits
    case codes => exact valid_parts
    case size => simpa [orderOf] using parts_length.symm
    case count => exact length
    case some => show 0 < (alone (frame.size c).1 (frame.size c).2).length; rw [length]; exact Nat.mul_pos wide high
    case kinds => exact fun u hu => alone_kinds hu
    case known => intro k hk; simp only [orderOf, List.mem_singleton] at hk ⊢; subst hk; rw [parts_length]; simp
    case any => simp [orderOf]
    case once => exact alone_once _ _
    case inside =>
      intro p hp
      obtain ⟨part, x, y⟩ := alone_inside hp
      refine ⟨c.squares, by simp [orderOf, part], ?_, ?_⟩
      · rw [w_eq]; exact Nat.lt_of_lt_of_le x (size_inside ready.factors.1)
      · rw [h_eq]; exact Nat.lt_of_lt_of_le y (size_inside ready.factors.2)
    case blank => exact fun p _ => cells p
    case small => show 8 * ((coded.take coded.length).map (·.size)).sum < 2 ^ 64; rw [List.take_length]; exact small
  | cons d others =>
    have length : (interleaved parts (ceil frame.w (8 * frame.across)) (ceil frame.h (8 * frame.down))).length = ceil frame.w (8 * frame.across) * ceil frame.h (8 * frame.down) := by
      simp [interleaved, places]
    have wide : 0 < ceil frame.w (8 * frame.across) := ceil_positive ready.size.1 (by have := ready.factors.1; omega)
    have high : 0 < ceil frame.h (8 * frame.down) := ceil_positive ready.size.2 (by have := ready.factors.2; omega)
    constructor
    case read => exact read
    case band => exact band_eq
    case sequential => exact ready.sequential
    case bits => exact ready.bits
    case codes => exact valid_parts
    case size => simpa [orderOf] using parts_length.symm
    case count => exact length
    case some =>
      show 0 < (interleaved parts (ceil frame.w (8 * frame.across)) (ceil frame.h (8 * frame.down))).length
      rw [length]
      exact Nat.mul_pos wide high
    case kinds => exact fun u hu => interleaved_kinds hu
    case known => exact fun k hk => kinds_known hk
    case any =>
      show kindsOf parts ≠ []
      have lt : 0 < parts.length := by rw [parts_length]; simp
      obtain ⟨b, hb, across, down, -⟩ := parts_each 0 _ (List.getElem?_eq_getElem lt)
      have positive := width b (List.mem_of_getElem? hb)
      have member : 0 ∈ kindsOf parts := by
        unfold kindsOf
        rw [List.mem_flatMap]
        refine ⟨(parts[0], 0), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem lt), ?_⟩
        simp only [List.mem_replicate, and_true]
        rw [across, down]
        exact Nat.ne_of_gt (Nat.mul_pos positive.2.2.1 positive.2.2.2.1)
      exact List.ne_nil_of_mem member
    case once => exact interleaved_once _ _ _
    case inside =>
      intro p hp
      obtain ⟨part, known, x, y⟩ := interleaved_inside hp
      obtain ⟨b, hb, across, down, -⟩ := parts_each _ _ known
      have size := width b (List.mem_of_getElem? hb)
      refine ⟨b.squares, ?_, ?_, ?_⟩
      · show ((c :: d :: others).map (·.squares)).toArray[p.part]? = some b.squares
        rw [List.getElem?_toArray, List.getElem?_map, hb]
        rfl
      · rw [size.1, ← across]; exact x
      · rw [size.2.1, ← down]; exact y
    case blank => exact fun p _ => cells p
    case small => show 8 * ((coded.take coded.length).map (·.size)).sum < 2 ^ 64; rw [List.take_length]; exact small

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.scan_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_right

end Kotsubu.Spec.Jpeg.WalkFollowed
