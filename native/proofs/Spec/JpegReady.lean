import Spec.JpegOrderFrom

/-! # In front of each scan of a valid baseline file

`scan_right` in JpegOrderFrom.lean needs codes that are valid, and components whose squares are blank until their only
scan. That's true from the first segment of a file on. -/

namespace Kotsubu.Spec.Jpeg.WalkFollowed

open Places (valid)
open ReadFacts

/- ---- Codes (DHT) ---- -/

theorem byte_small {f : File} {i b : Nat} (h : byte f i = .ok b) : b < 256 := by
  unfold byte at h
  split at h
  · rw [Except.ok.injEq] at h
    rw [← h]
    exact UInt8.toNat_lt _
  · cases h

theorem codes_ready {data : File} : ∀ (most i : Nat) (tables r : Codes), readCodes data i tables most = .ok r → (∀ p ∈ tables, valid p.2) → ∀ p ∈ r, valid p.2 := by
  intro most
  induction most with
  | zero =>
    intro i tables r h old
    simp only [readCodes, Except.ok.injEq] at h
    exact h ▸ old
  | succ most ih =>
    intro i tables r h old
    rw [readCodes] at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      exact h ▸ old
    · simp only [bind_ok, rule_is, exists_const] at h
      obtain ⟨number, -, -, counts, hc, values, hv, small, right, others⟩ := h
      refine ih _ _ _ others fun p hp => ?_
      rcases List.mem_cons.mp hp with new | was
      · subst new
        obtain ⟨counts_length, -⟩ := list_each hc
        obtain ⟨values_length, each⟩ := list_each hv
        rw [List.length_range] at counts_length values_length
        have bytes : ∀ v ∈ values, v < 256 := by
          intro v member
          obtain ⟨k, lt, rfl⟩ := List.getElem_of_mem member
          exact byte_small (each k (by rw [List.length_range]; omega) lt)
        simp only [decide_eq_true_eq] at small
        unfold valid
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨⟨⟨counts_length, small⟩, by simpa using values_length⟩, by simpa using bytes⟩, right⟩
      · exact old p was

/- ---- The frame (SOF) ---- -/

/-- The parts of `Ready` that are about the components -/
structure Fresh (frame : Frame) : Prop where
  channels : ∀ c ∈ frame.channels, Unread frame c
  size : 0 < frame.w ∧ 0 < frame.h
  factors : 0 < frame.across ∧ 0 < frame.down

theorem most_least : ∀ (l : List Nat) (n : Nat), n ≤ l.foldl max n
  | [], n => Nat.le_refl n
  | a :: l, n => Nat.le_trans (Nat.le_max_left n a) (most_least l (max n a))

theorem make_blank (w h x y : Nat) : ((Grid.make w h fun _ _ => Jpeg.blank).get? x y).getD Jpeg.blank = Jpeg.blank := by
  unfold Grid.get?
  split
  · simp only [Grid.make, Array.getElem?_ofFn]
    split <;> rfl
  · rfl

theorem frame_ready {process coded : Nat} {lines : Option Nat} {data : File} {frame : Frame} (h : readFrame process coded lines data = .ok frame) : Fresh frame := by
  unfold readFrame at h
  simp only [bind_ok, rule_is, exists_const] at h
  obtain ⟨bits, -, hh, -, ww, -, n, -, -, wide, -, _, -, high, -, _, -, h⟩ := h
  split at h
  · simp [Bind.bind, Except.bind] at h
  simp only [bind_ok, rule_is, exists_const] at h
  obtain ⟨-, components, -, -, factors, -, h⟩ := h
  split at h
  · simp [Bind.bind, Except.bind] at h
  simp only [bind_ok, rule_is, exists_const] at h
  obtain ⟨-, h⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  simp only [decide_eq_true_eq] at wide high
  subst h
  refine ⟨fun c hc => ?_, ⟨wide, high⟩, ⟨most_least _ 1, most_least _ 1⟩⟩
  obtain ⟨⟨id, across, down, table⟩, member, rfl⟩ := List.mem_map.mp hc
  have one := List.all_eq_true.mp factors _ member
  simp only [Bool.and_eq_true, decide_eq_true_eq] at one
  exact ⟨rfl, rfl, ⟨by simp only; omega, by simp only; omega⟩, fun _ x y => make_blank _ _ x y⟩

/- ---- A scan (SOS) ---- -/

/-- The sizes of all components -/
def shape (squares : Array Squares) : Array (Nat × Nat) := squares.map fun g => (g.w, g.h)

theorem put_shape (squares : Array Squares) (p : Place) (levels : Array Int) : shape (squares.modify p.part (·.put p.x p.y levels)) = shape squares := by
  unfold shape
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_map, Array.getElem?_map, Array.getElem?_modify]
  split
  · cases squares[i]? <;> rfl
  · rfl

theorem fold_shape {sc : Scan} {data : File} : ∀ (blocks : List Place) (m last : Memory), blocks.foldlM (sc.next data) m = .ok last → shape last.squares = shape m.squares := by
  intro blocks
  induction blocks with
  | nil =>
    intro m last h
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    rw [h]
  | cons p blocks ih =>
    intro m last h
    rw [List.foldlM_cons, bind_ok] at h
    obtain ⟨next, one, others⟩ := h
    rw [ih _ _ others]
    unfold Scan.next at one
    simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at one
    obtain ⟨c, -, rfl⟩ := one
    exact put_shape _ _ _

theorem intervals_shape {sc : Scan} {n : Nat} : ∀ (segments : List File) (units : List (List Place)) (squares final : Array Squares),
    sc.intervals n segments units squares = .ok final → shape final = shape squares := by
  intro segments
  induction segments with
  | nil => intro units squares final h; rw [(intervals_nil h).2]
  | cons data segments ih =>
    intro units squares final h
    obtain ⟨-, s, one, others⟩ := intervals_cons h
    obtain ⟨last, all, -, -, same⟩ := interval_parts one
    rw [ih _ _ _ others, ← same]
    exact fold_shape _ _ _ all

theorem scan_same {st : Jpeg.State} {frame next : Frame} {data : File} {coded : List File} (h : st.scan frame data coded = .ok next) :
    next.progressive = frame.progressive ∧ next.bits = frame.bits := by
  unfold State.scan at h
  simp only [bind_ok, rule_is, exists_const] at h
  obtain ⟨_, -, -, -, _, -, -, _, -, _, -, _, -, -, _, -, same⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq] at same
  rw [← same]
  exact ⟨rfl, rfl⟩

theorem scan_ready {st : Jpeg.State} {frame next : Frame} {data : File} {coded : List File} (ready : Ready st frame)
    (small : 8 * (coded.map (·.size)).sum < 2 ^ 64) (h : st.scan frame data coded = .ok next) : Fresh next := by
  obtain ⟨band, channels, parts, final, right, -, -, started, same⟩ := scan_right ready small h
  have sizes : shape final = shape (channels.map (·.squares)).toArray := intervals_shape _ _ _ _ right.read
  subst same
  refine ⟨fun c hc => ?_, ready.size, ready.factors⟩
  obtain ⟨b, member, rfl⟩ := List.mem_map.mp hc
  cases found : (channels.zipWith (fun c squares => { c with squares }) final.toList).find? (·.id = b.id) with
  | none =>
    have u := ready.channels b member
    exact ⟨u.width, u.height, u.factors, u.blank⟩
  | some new =>
    obtain ⟨i, lt, same⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some found)
    rw [List.getElem_zipWith] at same
    rw [List.length_zipWith] at lt
    subst same
    have in_channels : i < channels.length := by omega
    have in_final : i < final.size := by simpa using (show i < final.toList.length by omega)
    obtain ⟨u, low⟩ := started _ (List.getElem_mem in_channels)
    have one := congrArg (·[i]?) sizes
    simp only [shape, Array.getElem?_map, List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem in_channels, Array.getElem?_eq_getElem in_final,
      Option.map_some, Option.some.injEq, Prod.mk.injEq] at one
    refine ⟨?_, ?_, u.factors, fun none => ?_⟩
    · exact one.1.trans u.width
    · exact one.2.trans u.height
    · exact absurd (low.symm.trans none) (by simp)

/- ---- All segments ---- -/

/-- What a segment changes about the codes and the frame -/
theorem next_changes {s next : Jpeg.State} {segment : Segment} (h : s.next segment = .ok next) :
    (segment.marker ≠ 0xda ∧ next.frame = s.frame ∧ ((∀ p ∈ s.codes, valid p.2) → ∀ p ∈ next.codes, valid p.2)) ∨
    (segment.marker ≠ 0xda ∧ s.frame = none ∧ next.codes = s.codes ∧ ∃ process frame, readFrame process s.coded s.lines segment.data = .ok frame ∧ next.frame = some frame) ∨
    (segment.marker = 0xda ∧ next.codes = s.codes ∧ ∃ frame after, s.frame = some frame ∧ s.scan frame segment.data segment.coded = .ok after ∧ next.frame = some after) := by
  unfold State.next at h
  dsimp only at h
  split at h
  case h_1 marker =>
    simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, -, rfl⟩ := h
    exact .inl ⟨by rw [marker]; decide, rfl, id⟩
  case h_2 marker =>
    simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨codes, read, rfl⟩ := h
    exact .inl ⟨by rw [marker]; decide, rfl, codes_ready _ _ _ _ read⟩
  case h_3 marker =>
    simp only [bind_ok, rule_is, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨-, -, _, -, rfl⟩ := h
    exact .inl ⟨by rw [marker]; decide, rfl, id⟩
  case h_4 marker none =>
    simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨frame, read, rfl⟩ := h
    exact .inr (.inl ⟨by rw [marker]; decide, none, rfl, _, frame, read, rfl⟩)
  case h_5 marker none =>
    simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨frame, read, rfl⟩ := h
    exact .inr (.inl ⟨by rw [marker]; decide, none, rfl, _, frame, read, rfl⟩)
  case h_6 marker none =>
    simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨frame, read, rfl⟩ := h
    exact .inr (.inl ⟨by rw [marker]; decide, none, rfl, _, frame, read, rfl⟩)
  case h_7 frame marker some =>
    simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨after, read, rfl⟩ := h
    exact .inr (.inr ⟨marker, rfl, frame, after, some, read, rfl⟩)
  case h_8 marker _ =>
    simp only [bind_ok, rule_is, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨-, -, -, -, rfl⟩ := h
    exact .inl ⟨by rw [marker]; decide, rfl, id⟩
  case h_9 marker =>
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact .inl ⟨by rw [marker]; decide, rfl, id⟩
  case h_10 =>
    split at h
    · next known =>
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine .inl ⟨fun scan => ?_, rfl, id⟩
      rw [scan] at known
      exact absurd known (by decide)
    · repeat' split at h
      all_goals cases h

/-- A step of `photo` -/
def step (s : Jpeg.State) (segment : Segment) : Read Jpeg.State := return { (← s.next segment) with last := segment.marker }

/-- What is true behind any segment. Progressive files, and those with 12 bits, have other proofs. -/
structure Good (s : Jpeg.State) : Prop where
  codes : ∀ p ∈ s.codes, valid p.2
  frame : ∀ frame, s.frame = some frame → frame.progressive = false → frame.bits = 8 → Fresh frame

theorem Good.ready {s : Jpeg.State} {frame : Frame} (good : Good s) (some : s.frame = some frame) (sequential : frame.progressive = false) (bits : frame.bits = 8) :
    Ready s frame := by
  have fresh := good.frame frame some sequential bits
  exact ⟨good.codes, fresh.channels, sequential, bits, fresh.size, fresh.factors⟩

theorem step_good {s next : Jpeg.State} {segment : Segment} (small : 8 * (segment.coded.map (·.size)).sum < 2 ^ 64) (h : step s segment = .ok next) (good : Good s) :
    Good next ∧ ∀ frame, s.frame = some frame → ∃ after, next.frame = some after ∧ after.progressive = frame.progressive ∧ after.bits = frame.bits := by
  unfold step at h
  simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨after, one, rfl⟩ := h
  rcases next_changes one with ⟨-, frame, codes⟩ | ⟨-, none, codes, process, new, read, frame⟩ | ⟨-, codes, old, new, some, read, frame⟩
  · exact ⟨⟨codes good.codes, fun f hf => good.frame f (frame ▸ hf)⟩, fun f hf => ⟨f, frame.trans hf, rfl, rfl⟩⟩
  · refine ⟨⟨fun p hp => good.codes p (codes ▸ hp), fun f hf _ _ => ?_⟩, fun f hf => ?_⟩
    · have : new = f := Option.some.inj (frame.symm.trans hf)
      exact this ▸ frame_ready read
    · rw [none] at hf; cases hf
  · have same := scan_same read
    refine ⟨⟨fun p hp => good.codes p (codes ▸ hp), fun f hf sequential bits => ?_⟩, fun f hf => ?_⟩
    · have : new = f := Option.some.inj (frame.symm.trans hf)
      subst this
      exact scan_ready (good.ready some (same.1 ▸ sequential) (same.2 ▸ bits)) small read
    · have : old = f := Option.some.inj (some.symm.trans hf)
      exact this ▸ ⟨new, frame, same⟩

theorem steps_good : ∀ (segments : List Segment) (s last : Jpeg.State), (∀ segment ∈ segments, 8 * (segment.coded.map (·.size)).sum < 2 ^ 64) →
    segments.foldlM step s = .ok last → Good s →
    Good last ∧ ∀ frame, s.frame = some frame → ∃ after, last.frame = some after ∧ after.progressive = frame.progressive ∧ after.bits = frame.bits := by
  intro segments
  induction segments with
  | nil =>
    intro s last _ h good
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨good, fun f hf => ⟨f, hf, rfl, rfl⟩⟩
  | cons segment segments ih =>
    intro s last small h good
    rw [List.foldlM_cons, bind_ok] at h
    obtain ⟨next, one, others⟩ := h
    obtain ⟨good', keeps⟩ := step_good (small _ (by simp)) one good
    obtain ⟨good'', keeps'⟩ := ih next last (fun x hx => small x (by simp [hx])) others good'
    refine ⟨good'', fun f hf => ?_⟩
    obtain ⟨f', hf', same⟩ := keeps f hf
    obtain ⟨f'', hf'', same'⟩ := keeps' f' hf'
    exact ⟨f'', hf'', same'.1.trans same.1, same'.2.trans same.2⟩

/-- **Each scan of a valid baseline file begins like `Ready`**, so `scan_right` is about all of them. -/
theorem scans_ready {segments front back : List Segment} {segment : Segment} {strict : Bool} {p : Photo}
    (small : ∀ segment ∈ segments, 8 * (segment.coded.map (·.size)).sum < 2 ^ 64) (h : photo segments strict = .ok p)
    (sequential : p.progressive = false) (bits : p.bits = 8) (parts : segments = front ++ segment :: back) (scan : segment.marker = 0xda) :
    ∃ s frame next, front.foldlM step { strict, coded := (segments.flatMap fun s => s.coded.map (·.size)).sum, lines := linesBehind segments } = .ok s ∧
      s.frame = some frame ∧ s.scan frame segment.data segment.coded = .ok next ∧ Ready s frame := by
  unfold photo at h
  simp only [bind_ok] at h
  obtain ⟨last, all, h⟩ := h
  have all : segments.foldlM step { strict, coded := (segments.flatMap fun s => s.coded.map (·.size)).sum, lines := linesBehind segments } = .ok last := all
  split at h
  case h_2 => simp at h
  next frame there =>
  have shown : p.progressive = frame.progressive ∧ p.bits = frame.bits := by
    simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain ⟨_, -, _, -, _, -, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  rw [parts, List.foldlM_append, bind_ok, ← parts] at all
  obtain ⟨s, before, all⟩ := all
  rw [List.foldlM_cons, bind_ok] at all
  obtain ⟨next, one, others⟩ := all
  have good : Good s := (steps_good front _ s (fun x hx => small x (by simp [parts, hx])) before ⟨by simp, by simp⟩).1
  have here := small segment (by simp [parts])
  obtain ⟨good', -⟩ := step_good here one good
  have keeps := (steps_good back _ last (fun x hx => small x (by simp [parts, hx])) others good').2
  unfold step at one
  simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at one
  obtain ⟨after, one, rfl⟩ := one
  rcases next_changes one with ⟨other, -⟩ | ⟨other, -⟩ | ⟨-, -, old, new, some, read, found⟩
  · exact absurd scan other
  · exact absurd scan other
  · obtain ⟨final, same, process, depth⟩ := keeps new found
    have : final = frame := Option.some.inj (same.symm.trans there)
    subst this
    have kept := scan_same read
    exact ⟨s, old, new, before, some, read, good.ready some (by rw [← kept.1, ← process, ← shown.1]; exact sequential) (by rw [← kept.2, ← depth, ← shown.2]; exact bits)⟩

/- ---- The size of the data ---- -/

theorem coded_size {f : File} : ∀ (fuel i : Nat) (now data : File) (stop : Nat), entropyCoded f i now fuel = .ok (data, stop) → i + data.size ≤ stop + now.size
  | 0, _, _, _, _, h => by simp [entropyCoded, missing] at h
  | fuel + 1, i, now, data, stop, h => by
    rw [entropyCoded] at h
    simp only [bind_ok] at h
    obtain ⟨b, -, h⟩ := h
    split at h
    · have := coded_size fuel _ _ _ _ h
      rw [ByteArray.size_push] at this
      omega
    · simp only [bind_ok] at h
      obtain ⟨c, -, h⟩ := h
      split at h
      · have := coded_size fuel _ _ _ _ h
        rw [ByteArray.size_push] at this
        omega
      · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        omega

theorem skip_size {f : File} : ∀ (most i : Nat) (r : Nat × Nat), skipFill f i most = .ok r → i < r.2 ∧ r.2 ≤ f.size
  | 0, _, _, h => by simp [skipFill, missing] at h
  | most + 1, i, r, h => by
    rw [skipFill] at h
    by_cases lt : i < f.size
    · simp only [bind_ok] at h
      obtain ⟨b, -, h⟩ := h
      split at h
      · have := skip_size most _ _ h
        omega
      · simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h
        exact ⟨by simp, lt⟩
    · simp [byte, lt, Bind.bind, Except.bind] at h

theorem marker_size {f : File} {i : Nat} {r : Nat × Nat} (h : marker f i = .ok r) : i < r.2 ∧ r.2 ≤ f.size := by
  unfold marker at h
  simp only [bind_ok] at h
  obtain ⟨_, _, _, _, skipped, more, _, _, same⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq] at same
  have := skip_size _ _ _ more
  rw [← same]
  exact ⟨by simp only; omega, this.2⟩

/-- All segments of a scan together aren't larger than the file. -/
theorem allCoded_size {f : File} : ∀ (most i number : Nat) (l : List File) (stop : Nat), allCoded f i number most = .ok (l, stop) → i + (l.map (·.size)).sum ≤ f.size
  | 0, _, _, _, _, h => by simp [allCoded, missing] at h
  | most + 1, i, number, l, stop, h => by
    rw [allCoded] at h
    simp only [bind_ok] at h
    obtain ⟨⟨data, behind⟩, one, ⟨code, next⟩, found, h⟩ := h
    have first := coded_size _ _ _ _ _ one
    have second := marker_size found
    simp only [ByteArray.size_empty] at first second h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    · simp only [bind_ok] at h
      obtain ⟨_, _, ⟨others, stop'⟩, rest, h⟩ := h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      have := allCoded_size most _ _ _ _ rest
      rw [← h.1]
      simp only [List.map_cons, List.sum_cons]
      omega

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.scans_ready' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scans_ready

end Kotsubu.Spec.Jpeg.WalkFollowed
