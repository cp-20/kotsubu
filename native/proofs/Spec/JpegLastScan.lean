import Spec.JpegSequential

/-! # The squares retained by a baseline picture

At the last SOS, the blocks read by the sequential decoder fill the grids of
the photo. The definition discards only padding outside the visible grid,
and puts the 64 entries of each block in rows. -/

namespace Kotsubu.Spec.Jpeg.WalkFollowed

open ReadFacts TablesSame

private theorem after_last {f : Frame} :
    ∀ (back : List Segment) (s last : Jpeg.State), s.frame = some f →
      (∀ seg ∈ back, seg.marker ≠ 0xda) → back.foldlM step s = .ok last → last.frame = some f := by
  intro back
  induction back with
  | nil =>
    intro s last here _ read
    simp only [List.foldlM_nil, pure_ok] at read
    exact read ▸ here
  | cons seg more ih =>
    intro s last here no read
    rw [List.foldlM_cons, bind_ok] at read
    obtain ⟨next, one, rest⟩ := read
    refine ih next last ?_ (fun t ht => no t (by simp [ht])) rest
    unfold step at one
    simp only [bind_ok, pure_ok] at one
    obtain ⟨after, used, rfl⟩ := one
    rcases next_changes used with ⟨-, unchanged, -⟩ | ⟨-, missing, -⟩ | ⟨marker, -⟩
    · exact unchanged.trans here
    · rw [here] at missing; cases missing
    · exact False.elim (no seg (by simp) marker)

/-- How photo cuts the frame back to its visible squares. -/
def Shown (frame : Frame) (p : Photo) : Prop :=
  ∀ (j : Nat) (c : Channel), frame.channels[j]? = some c →
    ∃ shown : Component, p.components[j]? = some shown ∧
      shown.squares = Grid.make (frame.size c).1 (frame.size c).2 (fun x y => rows (c.squares.at x y))

theorem final_grids {strict : Bool} {all front back : List Segment} {seg : Segment}
    {p : Photo} {s : Jpeg.State} {frame next : Frame}
    (valid : photo all strict = .ok p) (split : all = front ++ seg :: back)
    (scan : seg.marker = 0xda) (last : ∀ t ∈ back, t.marker ≠ 0xda)
    (before : front.foldlM step (initial all strict) = .ok s) (was : s.frame = some frame)
    (saw : s.scan frame seg.data seg.coded = .ok next) : Shown next p := by
  unfold photo at valid
  simp only [bind_ok] at valid
  obtain ⟨out, read, valid⟩ := valid
  have read : all.foldlM step (initial all strict) = .ok out := read
  rw [split, List.foldlM_append, bind_ok, ← split] at read
  obtain ⟨here, got, rest⟩ := read
  have eq := Except.ok.inj (got.symm.trans before)
  subst here
  rw [List.foldlM_cons, bind_ok] at rest
  obtain ⟨after, used, behind⟩ := rest
  have decoded : after.frame = some next := by
    unfold step at used
    simp only [bind_ok, pure_ok] at used
    obtain ⟨now, used, rfl⟩ := used
    rcases next_changes used with ⟨no, -⟩ | ⟨no, -⟩ | ⟨-, -, old, new, had, read, found⟩
    · exact absurd scan no
    · exact absurd scan no
    · have := Option.some.inj (had.symm.trans was)
      subst old
      have := Except.ok.inj (read.symm.trans saw)
      subst new
      exact found
  have eq := after_last back after out decoded last behind
  rw [eq] at valid
  simp only [bind_ok, rule_is, exists_const, pure_ok] at valid
  obtain ⟨-, -, components, filled, rfl⟩ := valid
  obtain ⟨length, each⟩ := list_each filled
  intro j c hc
  obtain ⟨hj, eq⟩ := List.getElem?_eq_some_iff.mp hc
  have bound : j < components.length := by omega
  have component := each j hj bound
  split at component
  case h_2 => cases component
  next steps got =>
    simp only [rule_ok, pure_ok] at component
    obtain ⟨-, same⟩ := component
    refine ⟨components[j], List.getElem?_eq_getElem bound, ?_⟩
    rw [← same, ← eq]

/-- The frame bytes kept by the header program, immediately before this SOS. -/
def frameSource (f : File) (first count : Nat) : File :=
  let any := following 0 0 0
  (takeBytes f any 0 count first (beginFile any)).source

theorem before_sos {f : File} {first : Nat} {all front rest : List Segment}
    {strict : Bool} {s : Jpeg.State} {frame : Frame}
    (parsed : segments f first f.size = .ok all) (cut : all = front ++ rest)
    (before : front.foldlM step (initial all strict) = .ok s) (was : s.frame = some frame) :
    FitsFrame (frameSource f first front.length) ∧ FrameShape (frameSource f first front.length) frame := by
  have headers := headers_agree parsed
  have small : ∀ t ∈ front, t.data.size < 2 ^ 16 := fun t mem => headers.small t (by simp [cut, mem])
  have known := from_start small before 0 0 0 (by decide) (by decide)
  rw [cut] at headers
  simp only [frameSource, bytes_agree headers, List.take_left]
  exact (known.frame _ was).layout

/-- A frame channel can be chosen for every name. This is an existence
    proof independent of the choices made by add_component. -/
theorem PartNames.choose {frame : Frame} {data source : File} {ps : List Part}
    (names : PartNames frame data ps) (fits : FitsFrame source) (shape : FrameShape source frame) :
    ∃ component, ChosenComponents frame data component := by
  obtain ⟨-, -, -, few, -⟩ := fits
  have count := shape.count
  have each (i : Nat) : ∃ k, i < octet data 0 →
      k < 4 ∧ (frame.channels.map (·.id))[k]? = some (octet data (1 + 2 * i)) := by
    by_cases h : i < octet data 0
    · have inside : i < ps.length := by rw [names.size]; exact h
      obtain ⟨c, here, name, -, -⟩ := names.each i _ (List.getElem?_eq_getElem inside)
      obtain ⟨k, lt, eq⟩ := List.getElem_of_mem here
      refine ⟨k, fun _ => ⟨by omega, ?_⟩⟩
      rw [List.getElem?_map, List.getElem?_eq_getElem lt, eq]
      exact name.symm.trans (names.id_at inside)
    · exact ⟨0, fun lt => False.elim (h lt)⟩
  exact ⟨fun i => (each i).choose, fun i => (each i).choose_spec⟩

/-- A JPEG file with one baseline scan has this order of blocks and these
    squares at the end. The same holds for the last of several scans. -/
theorem last_scan {f : File} {first : Nat} {all front back : List Segment} {seg : Segment}
    {strict : Bool} {p : Photo} (small : f.size < 2 ^ 31) (parsed : segments f first f.size = .ok all)
    (valid : photo all strict = .ok p) (sequential : p.progressive = false) (bits : p.bits = 8)
    (cut : all = front ++ seg :: back) (scan : seg.marker = 0xda) (last : ∀ t ∈ back, t.marker ≠ 0xda) :
    ∃ s frame band cs ps final,
      Started s frame seg.data band cs ps ∧ PartNames frame seg.data ps ∧
      OrderedScan f first front.length seg (orderOf s frame band cs ps seg.coded) final ∧
      FitsFrame (frameSource f first front.length) ∧ FrameShape (frameSource f first front.length) frame ∧
      Shown (afterScan frame cs final) p ∧ (∃ component, ChosenComponents frame seg.data component) ∧
      ∀ component, ChosenComponents frame seg.data component →
        Numbers (orderOf s frame band cs ps seg.coded) component ∧
        ∀ i, i < ps.length → ∃ c grid shown, final[i]? = some grid ∧
          (afterScan frame cs final).channels[component i]? = some c ∧ p.components[component i]? = some shown ∧
          let size := (afterScan frame cs final).size c
          shown.squares = Grid.make size.1 size.2 (fun x y => rows (grid.at x y)) := by
  obtain ⟨s, frame, next, band, cs, ps, final, before, was, read, began, same, order⟩ :=
    ordered_scan small parsed valid sequential bits cut scan
  have names := names_of_scan parsed cut before was began order
  have retained := final_grids valid cut scan last before was read
  rw [same] at retained
  obtain ⟨fits, shape⟩ := before_sos parsed cut before was
  refine ⟨s, frame, band, cs, ps, final, began, names, order, fits, shape, retained, names.choose fits shape,
    fun component chosen => ⟨names.numbers chosen, ?_⟩⟩
  intro i inside
  obtain ⟨c, found, square⟩ := began.installed names chosen order.right inside
  obtain ⟨shown, seen, result⟩ := retained _ _ found
  exact ⟨c, c.squares, shown, square, found, seen, result⟩

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.last_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms last_scan
end Kotsubu.Spec.Jpeg.WalkFollowed
