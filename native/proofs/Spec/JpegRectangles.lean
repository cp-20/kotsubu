import Spec.JpegHuffman

/-! # The blocks covered by each scan component

PartOrder in scan-tables.h divides an MCU into consecutive rectangles. The lengths
alone determine all their starting positions. A one-component scan has one block
per MCU. A scan of several components has h by v blocks per component, including
at the right and lower edges of the image. -/

namespace Kotsubu.Spec.Jpeg.WalkFollowed

/-- An arbitrary index in a concatenation of consecutive groups. -/
private theorem inside_group {α β : Type} (emit : α → List β) (a : α) (k : Nat) (small : k < (emit a).length) :
    ∀ (l : List α) (j : Nat), l[j]? = some a →
      (l.flatMap emit)[((l.take j).flatMap emit).length + k]? = (emit a)[k]? := by
  intro l
  induction l with
  | nil => intro j h; simp at h
  | cons b l ih =>
    intro j h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst b
      simp only [List.take_zero, List.flatMap_nil, List.length_nil, Nat.zero_add, List.flatMap_cons]
      exact List.getElem?_append_left small
    | succ j =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.take_succ_cons, List.flatMap_cons, List.length_append, Nat.add_assoc]
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact ih j h

def rectangle (x y : Nat) (pair : Part × Nat) : List Place :=
  (places pair.1.across pair.1.down).map fun (dx, dy) =>
    { part := pair.2, x := x * pair.1.across + dx, y := y * pair.1.down + dy }

def firstBlock (parts : List Part) (j : Nat) :=
  ((parts.zipIdx.take j).flatMap (rectangle 0 0)).length

private theorem rectangle_size (x y : Nat) (item : Part × Nat) :
    (rectangle x y item).length = item.1.across * item.1.down := by simp [rectangle, places_length]

private theorem same_length (x y : Nat) (l : List (Part × Nat)) :
    (l.flatMap (rectangle x y)).length = (l.flatMap (rectangle 0 0)).length := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp only [List.flatMap_cons, List.length_append, rectangle_size, ih]

/-- The successive entries written by says_part_order. -/
theorem first_succ {parts : List Part} {j : Nat} {p : Part} (atPart : parts[j]? = some p) :
    firstBlock parts (j + 1) = firstBlock parts j + p.across * p.down := by
  obtain ⟨lt, same⟩ := List.getElem?_eq_some_iff.mp atPart
  unfold firstBlock
  rw [List.take_succ_eq_append_getElem (by simpa using lt : j < parts.zipIdx.length), List.flatMap_append, List.length_append]
  simp [List.getElem_zipIdx, same, rectangle_size]

/-- The x, y fields of add_blocks are the remainder and quotient by the width. -/
theorem in_rectangle {parts : List Part} {j k : Nat} {p : Part} (atPart : parts[j]? = some p)
    (small : k < p.across * p.down) (x y : Nat) :
    (unit parts x y)[firstBlock parts j + k]? =
      some { part := j, x := x * p.across + k % p.across, y := y * p.down + k / p.across } := by
  obtain ⟨lt, same⟩ := List.getElem?_eq_some_iff.mp atPart
  have pair : parts.zipIdx[j]? = some (p, j) := by
    rw [List.getElem?_eq_getElem (by simpa using lt : j < parts.zipIdx.length)]
    simp [List.getElem_zipIdx, same]
  have atBlock := inside_group (rectangle x y) (p, j) k (by rw [rectangle_size]; exact small) _ _ pair
  rw [same_length x y (parts.zipIdx.take j)] at atBlock
  change (parts.zipIdx.flatMap (rectangle x y))[firstBlock parts j + k]? = _
  unfold firstBlock
  rw [atBlock]
  simp [rectangle, places, List.getElem?_map, List.getElem?_range small]

open TablesSame

/-- Filtering a frame by a valid list of distinct selectors preserves their order. -/
private theorem chosen_ids {ids frame : List Nat} (sub : ids.Sublist frame) (unique : frame.Nodup) :
    frame.filter ids.contains = ids := by
  induction sub with
  | slnil => rfl
  | @cons l r a sub ih =>
    obtain ⟨no, once⟩ := List.nodup_cons.mp unique
    have absent : a ∉ l := fun mem => no (sub.subset mem)
    simp [absent, ih once]
  | @cons_cons l r a sub ih =>
    obtain ⟨no, once⟩ := List.nodup_cons.mp unique
    have skip : r.filter (a :: l).contains = r.filter l.contains := by
      apply List.filter_congr
      intro x mem
      have ne : x ≠ a := fun h => no (h ▸ mem)
      simp [ne]
    rw [List.filter_cons_of_pos (by simp), skip, ih once]

private theorem different_ids {α : Type} {l : List α} {x : α} {i j : Nat}
    (unique : l.Nodup) (a : l[i]? = some x) (b : l[j]? = some x) : i = j := by
  induction l generalizing i j with
  | nil => simp at a
  | cons y ys ih =>
    obtain ⟨no, once⟩ := List.nodup_cons.mp unique
    cases i <;> cases j <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at a b
    · rfl
    · subst y; exact False.elim (no (List.mem_of_getElem? b))
    · subst y; exact False.elim (no (List.mem_of_getElem? a))
    · exact congrArg Nat.succ (ih once a b)

/-- Each name and each pair of sampling factors comes from the same channel of
    the frame. The order here is that of the SOS, before the tables are assigned. -/
structure PartNames (frame : Frame) (data : File) (parts : List Part) : Prop where
  size : parts.length = octet data 0
  positive : 1 ≤ parts.length
  most : parts.length ≤ 4
  unique : (scanIds data).Nodup
  frame_ids : (frame.channels.map (·.id)).Nodup
  each : ∀ (j : Nat) (p : Part), parts[j]? = some p → ∃ c ∈ frame.channels,
    (scanIds data)[j]? = some c.id ∧ p.across = c.across ∧ p.down = c.down

theorem Started.part_names {st : Jpeg.State} {frame : Frame} {data : File} {band : Band}
    {cs : List Channel} {ps : List Part} (h : Started st frame data band cs ps)
    (full : band = { first := 0, last := 63, high := 0, low := 0 })
    (unique : (frame.channels.map (·.id)).Nodup) : PartNames frame data ps := by
  obtain ⟨n, ids, byte, one, most, room, read, sub, mode, start⟩ := h.header
  have names := (scan_bytes byte room read mode one sub).2.1
  have count : octet data 0 = n := (read_at byte).2
  have ordered := List.isSublist_iff_sublist.mp sub
  have same : (frame.channels.filter (ids.contains ·.id)).map (·.id) = scanIds data := by
    have orderedNames := chosen_ids ordered unique
    rw [List.filter_map] at orderedNames
    exact orderedNames.trans names.symm
  obtain ⟨many, atChannel⟩ := ReadFacts.list_each start
  have size := congrArg List.length same
  simp only [scanIds, List.length_map, List.length_range] at size
  have len : ps.length = octet data 0 := h.length.trans (many.trans size)
  have once : (scanIds data).Nodup := names.symm ▸ unique.sublist ordered
  refine ⟨len, by omega, by omega, once, unique, ?_⟩
  intro i p hp
  obtain ⟨c, atC, w, v⟩ := h.factors i p hp
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp atC
  have bound : i < (frame.channels.filter (ids.contains ·.id)).length := by omega
  have before := start_right full (atChannel i bound lt)
  rw [eq] at before
  refine ⟨_, List.filter_sublist.subset (List.getElem_mem bound), ?_, w.trans before.2.1, v.trans before.2.2.1⟩
  rw [← same, List.getElem?_map, List.getElem?_eq_getElem bound]
  rfl

/-- The component number in PartOrder.channel is an index into the frame.
    No restriction is placed on the two Huffman table numbers. -/
def ChosenComponents (frame : Frame) (data : File) (component : Nat → Nat) : Prop :=
  ∀ i, i < octet data 0 → component i < 4 ∧
    (frame.channels.map (·.id))[component i]? = some (octet data (1 + 2 * i))

theorem PartNames.id_at {frame : Frame} {data : File} {ps : List Part} (h : PartNames frame data ps)
    {i : Nat} (hi : i < ps.length) : (scanIds data)[i]? = some (octet data (1 + 2 * i)) := by
  rw [h.size] at hi
  simp [scanIds, List.getElem?_map, List.getElem?_range hi]

theorem PartNames.numbers {frame : Frame} {data : File} {o : Order} {component : Nat → Nat}
    (h : PartNames frame data o.scan.parts) (chosen : ChosenComponents frame data component) : Numbers o component := by
  refine ⟨fun i hi => (chosen i (by rw [← h.size]; exact hi)).1, ?_⟩
  intro i j hi hj eq
  have a := (chosen i (by rw [← h.size]; exact hi)).2
  have b := (chosen j (by rw [← h.size]; exact hj)).2
  rw [eq] at a
  exact different_ids h.unique (h.id_at hi) ((h.id_at hj).trans (b.symm.trans a))

theorem PartNames.factors {frame : Frame} {data : File} {ps : List Part} {component : Nat → Nat}
    (h : PartNames frame data ps) (chosen : ChosenComponents frame data component)
    {j : Nat} {p : Part} (atPart : ps[j]? = some p) :
    ∃ c, frame.channels[component j]? = some c ∧ p.across = c.across ∧ p.down = c.down := by
  obtain ⟨c, mem, name, w, v⟩ := h.each j p atPart
  obtain ⟨i, lt, eq⟩ := List.getElem_of_mem mem
  obtain ⟨hj, -⟩ := List.getElem?_eq_some_iff.mp atPart
  have frameName : (frame.channels.map (·.id))[i]? = some c.id := by
    rw [List.getElem?_map, List.getElem?_eq_getElem lt, eq]
    rfl
  have fileName := ((chosen j (by rw [← h.size]; exact hj)).2.trans (h.id_at hj).symm).trans name
  have same := different_ids h.frame_ids fileName frameName
  rw [same]
  exact ⟨c, List.getElem?_eq_some_iff.mpr ⟨lt, eq⟩, w, v⟩

theorem names_of_scan {f : File} {first : Nat} {all front back : List Segment} {seg : Segment}
    {strict : Bool} {s : Jpeg.State} {frame : Frame} {band : Band} {channels : List Channel}
    {ps : List Part} {final : Array Squares}
    (parsed : segments f first f.size = .ok all) (cut : all = front ++ seg :: back)
    (before : front.foldlM step (initial all strict) = .ok s) (has : s.frame = some frame)
    (began : Started s frame seg.data band channels ps)
    (scan : OrderedScan f first front.length seg (orderOf s frame band channels ps seg.coded) final) :
    PartNames frame seg.data ps := by
  have small : ∀ t ∈ front, t.data.size < 2 ^ 16 := fun t mem => (headers_agree parsed).small t (by simp [cut, mem])
  have known := from_start small before 0 0 0 (by decide) (by decide)
  exact began.part_names scan.right.band (known.frame frame has).unique

/-- In a one-component scan the reader takes a single block at a time. -/
def extent (count factor : Nat) : Nat := if count = 1 then 1 else factor

/-- The edges stored by add_components use the sampling factors of the
    indexed frame channel, while the definition uses the scanned parts. -/
structure Edges (frame : Frame) (count : Nat) (component edge : Nat → Nat) : Prop where
  first : edge 0 = 0
  next : ∀ j, j < count → ∀ c : Channel, frame.channels[component j]? = some c →
    edge (j + 1) = edge j + extent count c.across * extent count c.down

section
variable {frame : Frame} {data : File} {ps : List Part} {component edge : Nat → Nat}

theorem Edges.step_part (edges : Edges frame (octet data 0) component edge)
    (h : PartNames frame data ps) (chosen : ChosenComponents frame data component)
    {j : Nat} {p : Part} (atPart : ps[j]? = some p) :
    edge (j + 1) = edge j + extent ps.length p.across * extent ps.length p.down := by
  obtain ⟨c, found, w, v⟩ := h.factors chosen atPart
  obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.mp atPart
  rw [w, v, h.size]
  exact edges.next j (h.size ▸ lt) c found

theorem Edges.first_block (edges : Edges frame (octet data 0) component edge)
    (h : PartNames frame data ps) (chosen : ChosenComponents frame data component)
    (many : ps.length ≠ 1) (i : Nat) (le : i ≤ ps.length) : edge i = firstBlock ps i := by
  induction i with
  | zero => simp [edges.first, firstBlock]
  | succ i ih =>
    have atPart := List.getElem?_eq_getElem (by omega : i < ps.length)
    rw [edges.step_part h chosen atPart, first_succ atPart, ih (by omega)]
    simp [extent, many]

/-- The index of any block belongs to a component, including the last
    block in an incomplete MCU at the edge of the picture. -/
theorem Edges.cover (edges : Edges frame (octet data 0) component edge)
    (h : PartNames frame data ps) {k : Nat} (inside : k < edge (octet data 0)) :
    ∃ i p, ps[i]? = some p ∧ edge i ≤ k ∧ k < edge (i + 1) := by
  rw [← h.size] at inside
  suffices ∀ j ≤ ps.length, k < edge j → ∃ i p, ps[i]? = some p ∧ edge i ≤ k ∧ k < edge (i + 1) from
    this ps.length (Nat.le_refl _) inside
  intro j
  induction j with
  | zero => intro _ lt; rw [edges.first] at lt; omega
  | succ j ih =>
    intro le lt
    by_cases prev : k < edge j
    · exact ih (by omega) prev
    · exact ⟨j, ps[j], List.getElem?_eq_getElem (by omega), by omega, lt⟩
end

/-- The coordinates reached in the definition by the offsets of a Block. -/
def blockPlace (i k count x y : Nat) (p : Part) : Place :=
  let w := extent count p.across
  let h := extent count p.down
  { part := i, x := x * w + k % w, y := y * h + k / w }

section
variable {s : Jpeg.State} {frame : Frame} {data : File} {band : Band}
    {cs : List Channel} {ps : List Part} {coded : List File} {component edge : Nat → Nat}
    {i k x y : Nat} {p : Part}

/-- The locations of all the blocks of the current MCU. -/
theorem Edges.block (edges : Edges frame (octet data 0) component edge)
    (h : PartNames frame data ps) (chosen : ChosenComponents frame data component)
    (equal : ps.length = cs.length) (atPart : ps[i]? = some p) (lo : edge i ≤ k) (hi : k < edge (i + 1))
    (col : x < (orderOf s frame band cs ps coded).across) (row : y < (orderOf s frame band cs ps coded).down) :
    let o := orderOf s frame band cs ps coded
    o.units[y * o.across + x]?.bind (·[k]?) = some (blockPlace i (k - edge i) ps.length x y p) := by
  have next := edges.step_part h chosen atPart
  obtain ⟨inBounds, -⟩ := List.getElem?_eq_some_iff.mp atPart
  have columns := h.positive
  obtain ⟨c, more, rfl⟩ := List.exists_cons_of_ne_nil (by intro e; rw [e, List.length_nil] at equal; omega : cs ≠ [])
  cases more with
  | nil =>
    have one : ps.length = 1 := equal
    have zero : i = 0 := by omega
    subst i
    simp only [extent, one, ↓reduceIte, edges.first] at next
    have start : k = 0 := by omega
    subst k
    change x < (frame.size c).1 at col
    change y < (frame.size c).2 at row
    change ((alone _ _)[y * (frame.size c).1 + x]?).bind (·[0]?) = _
    rw [place_alone col row]
    simp [blockPlace, one, extent]
  | cons d rest =>
    have many : ps.length ≠ 1 := by simp only [List.length_cons] at equal; omega
    simp only [extent, ite_eq_right many] at next
    have small : k - edge i < p.across * p.down := by omega
    have inside := in_rectangle atPart small x y
    rw [← edges.first_block h chosen many i (by omega), Nat.add_sub_of_le lo] at inside
    change x < ceil frame.w (8 * frame.across) at col
    change y < ceil frame.h (8 * frame.down) at row
    change ((interleaved ps _ _)[y * ceil frame.w (8 * frame.across) + x]?).bind (·[k]?) = _
    rw [place_right ps col row]
    change (unit ps x y)[k]? = _
    simpa [blockPlace, extent, many] using inside
end

/-- The selector of a block and the exact coordinates to which its levels belong.
    Each index is within this MCU. This includes the last, padded MCU of a row. -/
structure InBlock (o : Order) (edge : Nat → Nat) (x y k i : Nat) (p : Part) : Prop where
  chosen : o.scan.parts[i]? = some p
  fromLeft : edge i ≤ k
  beforeEnd : k < edge (i + 1)
  kind : o.kinds[k]? = some i
  place : o.units[y * o.across + x]?.bind (·[k]?) =
    some (blockPlace i (k - edge i) o.scan.parts.length x y p)

theorem Edges.block_at {s : Jpeg.State} {frame : Frame} {data : File} {band : Band}
    {cs : List Channel} {ps : List Part} {coded : List File} {component edge : Nat → Nat}
    {k x y : Nat} {final : Array Squares}
    (edges : Edges frame (octet data 0) component edge) (h : PartNames frame data ps)
    (chosen : ChosenComponents frame data component) (equal : ps.length = cs.length)
    (right : (orderOf s frame band cs ps coded).Right final) (inside : k < edge (octet data 0))
    (col : x < (orderOf s frame band cs ps coded).across) (row : y < (orderOf s frame band cs ps coded).down) :
    ∃ i p, InBlock (orderOf s frame band cs ps coded) edge x y k i p := by
  obtain ⟨i, p, atPart, lo, hi⟩ := edges.cover h inside
  have place := edges.block h chosen equal atPart lo hi col row
  refine ⟨i, p, atPart, lo, hi, ?_, place⟩
  dsimp only at place
  obtain ⟨u, found, index⟩ := Option.bind_eq_some_iff.mp place
  rw [← right.kinds u (List.mem_of_getElem? found), List.getElem?_map, index]
  rfl

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.names_of_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms names_of_scan

/-- The identifiers of the selected channels are still in the order of the SOS. -/
theorem Started.channel_ids {s : Jpeg.State} {frame : Frame} {data : File} {band : Band}
    {cs : List Channel} {ps : List Part} (h : Started s frame data band cs ps)
    (names : PartNames frame data ps) : cs.map (·.id) = scanIds data := by
  obtain ⟨n, ids, byte, one, most, room, read, sub, mode, start⟩ := h.header
  have order := chosen_ids (List.isSublist_iff_sublist.mp sub) names.frame_ids
  rw [List.filter_map] at order
  obtain ⟨size, each⟩ := ReadFacts.list_each start
  rw [(scan_bytes byte room read mode one sub).2.1, ← order]
  apply List.ext_getElem (by simp only [List.length_map]; exact size)
  intro j a b
  rw [List.getElem_map, List.getElem_map]
  exact (start_keeps (each j (by simpa only [List.length_map, Function.comp_def] using b)
    (by simpa only [List.length_map] using a))).1

private theorem find_id {cs : List Channel} (once : (cs.map (·.id)).Nodup)
    {c : Channel} (member : c ∈ cs) : cs.find? (·.id = c.id) = some c := by
  cases found : cs.find? (·.id = c.id) with
  | none => exact False.elim ((List.find?_eq_none.mp found c member) (by simp))
  | some other =>
    obtain ⟨j, lt, atOther⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some found)
    obtain ⟨i, lt', atC⟩ := List.getElem_of_mem member
    have name : other.id = c.id := by simpa using List.find?_some found
    have hit : (cs.map (·.id))[j]? = some c.id := by
      rw [List.getElem?_map, List.getElem?_eq_getElem lt, atOther]
      exact congrArg some name
    have same : (cs.map (·.id))[i]? = some c.id := by
      rw [List.getElem?_map, List.getElem?_eq_getElem lt', atC]
      rfl
    have eq := different_ids once hit same
    subst j
    exact congrArg some (atOther.symm.trans atC)

/-- Replacing the scanned channels in the frame gives exactly grid i
    to the frame index recorded for it in PartOrder. -/
theorem Started.installed {s : Jpeg.State} {frame : Frame} {data : File} {band : Band}
    {cs : List Channel} {ps : List Part} {coded : List File} {component : Nat → Nat}
    {final : Array Squares} {i : Nat} (h : Started s frame data band cs ps)
    (names : PartNames frame data ps) (chosen : ChosenComponents frame data component)
    (right : (orderOf s frame band cs ps coded).Right final) (inside : i < ps.length) :
    ∃ c, (afterScan frame cs final).channels[component i]? = some c ∧ final[i]? = some c.squares := by
  let filled := cs.zipWith (fun c squares => { c with squares }) final.toList
  have size : final.size = cs.length := by
    have dims := congrArg Array.size (intervals_shape _ _ _ _ right.read)
    simpa [shape, orderOf] using dims
  have length : filled.length = cs.length := by simp [filled, size]
  have ids : filled.map (·.id) = scanIds data := by
    rw [← h.channel_ids names]
    apply List.ext_getElem (by simp [length])
    intro j lt lt'
    rw [List.getElem_map, List.getElem_map]
    simp [filled, List.getElem_zipWith]
  have index : i < filled.length := by rw [length, ← h.length]; exact inside
  have same : filled[i].id = octet data (1 + 2 * i) := by
    have name := names.id_at inside
    rw [← ids, List.getElem?_map, List.getElem?_eq_getElem index] at name
    exact Option.some.inj name
  have fileName := (chosen i (by rw [← names.size]; exact inside)).2
  rw [List.getElem?_map, Option.map_eq_some_iff] at fileName
  obtain ⟨original, atFrame, id⟩ := fileName
  have find := find_id (show (filled.map (·.id)).Nodup by rw [ids]; exact names.unique) (List.getElem_mem index)
  rw [same, ← id] at find
  refine ⟨filled[i], ?_, ?_⟩
  · change (frame.channels.map (fun c => (filled.find? (·.id = c.id)).getD c))[component i]? = _
    rw [List.getElem?_map, atFrame, Option.map_some, find]
    rfl
  · have lt : i < final.size := by rw [size, ← h.length]; exact inside
    rw [Array.getElem?_eq_getElem lt]
    simp [filled, List.getElem_zipWith]

end Kotsubu.Spec.Jpeg.WalkFollowed
