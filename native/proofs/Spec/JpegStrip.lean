import Spec.JpegSequential

/-! # The coefficients of a row of MCUs

For a single sequential scan, allocate_rows provides space for one row of
MCUs. Its components occupy successive ranges of bytes. Each rectangle
starts on an integral block, even at a reduced scale. start_row only has
to clear the leftmost part of each component row. -/

namespace Kotsubu.Spec.Jpeg.WalkFollowed

/-- The reader divides just once in choose_size, while the definition
    rounds up first to samples and then to blocks. -/
theorem visible_extent {n factor most : Nat} (positive : 0 < most) :
    ceil (n * factor) (8 * most) = ceil (ceil (n * factor) most) 8 := by
  have same (k : Nat) : ceil (n * factor) (8 * most) ≤ k ↔ ceil (ceil (n * factor) most) 8 ≤ k := by
    rw [ceil_most (by omega), ceil_most (by decide), ceil_most positive, Nat.mul_assoc]
  exact Nat.le_antisymm ((same _).mpr (Nat.le_refl _)) ((same _).mp (Nat.le_refl _))

/-- The first byte of each component, and of the space behind the last one. -/
structure Strip where
  count : Nat
  first : Nat → Nat
  height : Nat → Nat
  stride : Nat → Nat
  scale : Nat → Nat

namespace Strip

def block (s : Strip) (i : Nat) := 2 ^ (2 * s.scale i + 1)
def width (s : Strip) (i : Nat) := s.stride i * s.block i

/-- The recurrence has the size_t arithmetic of the wasm reader. -/
structure Packed (s : Strip) : Prop where
  few : s.count ≤ 4
  first : s.first 0 = 0
  high : ∀ i, i < s.count → 0 < s.height i ∧ s.height i ≤ 4
  wide : ∀ i, i < s.count → s.stride i ≤ 2 ^ 14
  scale : ∀ i, i < s.count → s.scale i ≤ 3
  next : ∀ i, i < s.count → s.first (i + 1) = (s.first i + s.height i * s.width i) % 2 ^ 32

variable {s : Strip} {i j : Nat}

private theorem Packed.size (h : s.Packed) (lt : i < s.count) :
    s.height i * s.width i ≤ 2 ^ 23 := by
  have b : s.block i ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by have := h.scale i lt; omega)
  have row := Nat.mul_le_mul (h.wide i lt) b
  exact Nat.le_trans (Nat.mul_le_mul (h.high i lt).2 row) (by decide)

theorem Packed.end_le (h : s.Packed) (le : j ≤ s.count) : s.first j ≤ j * 2 ^ 23 := by
  induction j with
  | zero => simp [h.first]
  | succ i ih =>
    have lt : i < s.count := le
    have part := h.size lt
    rw [h.next i lt, Nat.succ_mul]
    exact Nat.le_trans (Nat.mod_le _ _) (Nat.add_le_add (ih (by omega)) part)

theorem Packed.next_exact (h : s.Packed) (lt : i < s.count) :
    s.first (i + 1) = s.first i + s.height i * s.width i := by
  have part := h.size lt
  have := h.end_le (Nat.le_of_lt lt)
  have := h.few
  rw [h.next i lt, Nat.mod_eq_of_lt (by omega)]

theorem Packed.ordered (h : s.Packed) (le : i ≤ j) (end_ : j ≤ s.count) : s.first i ≤ s.first j := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero le]
  | succ j ih =>
    by_cases inside : i ≤ j
    · rw [h.next_exact end_]
      exact Nat.le_trans (ih inside (by omega)) (Nat.le_add_right _ _)
    · rw [show i = j + 1 by omega]
      exact Nat.le_refl _

/-- A location within the one row kept in memory. -/
structure Location where
  part : Nat
  row : Nat
  col : Nat

def rowAt (s : Strip) (a : Location) := s.first a.part + a.row * s.width a.part
def atBlock (s : Strip) (a : Location) := s.rowAt a + a.col * s.block a.part

structure Fits (s : Strip) (a : Location) : Prop where
  part : a.part < s.count
  row : a.row < s.height a.part
  col : a.col < s.stride a.part

variable {a b : Location} {x : Nat}

/-- x may name either byte of any one coefficient. -/
def Holds (s : Strip) (a : Location) (x : Nat) :=
  s.atBlock a ≤ x ∧ x < s.atBlock a + s.block a.part

theorem Fits.row_end (loc : s.Fits a) (h : s.Packed) :
    s.rowAt a + s.width a.part ≤ s.first (a.part + 1) := by
  rw [h.next_exact loc.part, rowAt, Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ loc.row) _

theorem Fits.block_end (loc : s.Fits a) :
    s.atBlock a + s.block a.part ≤ s.rowAt a + s.width a.part := by
  rw [atBlock, Nat.add_assoc, ← Nat.succ_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ loc.col) _

theorem Fits.inside (loc : s.Fits a) (h : s.Packed) :
    s.rowAt a + s.width a.part ≤ s.first s.count ∧ s.first s.count < 2 ^ 32 := by
  have := h.end_le (Nat.le_refl _)
  have := h.few
  exact ⟨Nat.le_trans (loc.row_end h) (h.ordered loc.part (Nat.le_refl _)), by omega⟩

private theorem Fits.order (left : s.Fits a) (right : s.Fits b) (h : s.Packed)
    (lt : a.part < b.part) : s.atBlock a + s.block a.part ≤ s.atBlock b := by
  have le := h.ordered lt (Nat.le_of_lt right.part)
  exact Nat.le_trans left.block_end (Nat.le_trans (left.row_end h)
    (Nat.le_trans le (by unfold atBlock rowAt; omega)))

private theorem distinct_cell {base size i j : Nat}
    (left : base + i * size ≤ x) (inside : x < base + i * size + size)
    (right : base + j * size ≤ x) (other : x < base + j * size + size) : i = j := by
  by_cases lt : i < j
  · have := Nat.mul_le_mul_right size lt
    rw [Nat.succ_mul] at this
    omega
  by_cases gt : j < i
  · have := Nat.mul_le_mul_right size gt
    rw [Nat.succ_mul] at this
    omega
  omega

/-- The final byte of a block cannot be the first byte of another one. -/
theorem one_block (left : s.Fits a) (right : s.Fits b) (h : s.Packed)
    (mem : s.Holds a x) (also : s.Holds b x) : a = b := by
  obtain ⟨lo, hi⟩ := mem
  obtain ⟨lo', hi'⟩ := also
  have part : a.part = b.part := by
    by_cases lt : a.part < b.part
    · have := left.order right h lt
      omega
    by_cases gt : b.part < a.part
    · have := right.order left h gt
      omega
    omega
  have endA := Nat.lt_of_lt_of_le hi left.block_end
  have endB := Nat.lt_of_lt_of_le hi' right.block_end
  obtain ⟨i, r, u⟩ := a
  obtain ⟨j, t, v⟩ := b
  change i = j at part
  subst j
  simp only [atBlock, rowAt] at lo hi lo' hi' endA endB
  have same : r = t := distinct_cell (by omega) endA (by omega) endB
  subst t
  have : u = v := distinct_cell lo hi lo' hi'
  subst v
  rfl

open TablesSame (octet)

private theorem full_samples (n : Nat) {a : Nat} (ha : 0 < a) : ceil (n * a) a = n := by
  exact Nat.le_antisymm ((ceil_most ha).mpr (Nat.le_refl _))
    (Nat.le_of_mul_le_mul_right ((ceil_most ha).mp (Nat.le_refl _)) ha)

/-- In a one-channel SOF both factors are maxima. Reducing them to one in
    read_frame_header preserves the visible size in both directions. -/
theorem gray_size {frame : Frame} {data : File} {c : Channel}
    (fits : TablesSame.FitsFrame data) (shape : TablesSame.FrameShape data frame)
    (only : frame.channels = [c]) :
    frame.size c = (ceil frame.w 8, ceil frame.h 8) := by
  have count := shape.count
  have wide := shape.across
  have high := shape.down
  have factors := shape.factors 0 (by simp [only])
  simp only [only, List.length_singleton, List.getElem_cons_zero, List.map_cons,
    List.map_nil, List.foldl_cons, List.foldl_nil] at count factors wide high
  obtain ⟨-, -, -, -, -, -, raw⟩ := fits
  have valid := raw 0 (by omega)
  dsimp only at valid
  have h : 1 ≤ c.across := factors.1.symm ▸ valid.1
  have v : 1 ≤ c.down := factors.2.symm ▸ valid.2.2.1
  rw [Frame.size, wide, high, Nat.max_eq_right h, Nat.max_eq_right v,
    full_samples _ h, full_samples _ v]

/-- The frame indices and row sizes in allocate_rows and choose_size. -/
structure ForFrame (s : Strip) (frame : Frame) : Prop where
  packed : s.Packed
  count : s.count = frame.channels.length
  across : 0 < frame.across
  height : ∀ i c, frame.channels[i]? = some c → s.height i = extent frame.channels.length c.down
  stride : ∀ i c, frame.channels[i]? = some c →
    (if frame.channels.length = 1 then (frame.size c).1
     else ceil frame.w (8 * frame.across) * c.across) ≤ s.stride i

/-- The column and the local row from start_row and blocks_in. -/
def slot (component edge : Nat → Nat) (x k i count : Nat) (p : Part) : Location :=
  let w := extent count p.across
  ⟨component i, (k - edge i) / w, x * w + (k - edge i) % w⟩

section
variable {frame : Frame} {data : File} {o : Order} {component edge : Nat → Nat}
    {x y k u v l : Nat} {p q : Part}

/-- The collection of bytes that start_row clears includes the whole row of
    each AC coefficient. Part i begins at edge i. Here k is any of its blocks. -/
theorem row_head (lo : edge i ≤ k) {w : Nat} (pos : 0 < w) :
    ∃ m, edge i ≤ m ∧ m ≤ k ∧ (m - edge i) % w = 0 ∧ (m - edge i) / w = (k - edge i) / w := by
  let r := (k - edge i) / w
  refine ⟨edge i + w * r, by omega, ?_, ?_, ?_⟩
  · have h : w * r ≤ k - edge i := Nat.mul_div_le _ _
    omega
  · rw [Nat.add_sub_cancel_left, Nat.mul_mod_right]
  · rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ pos]

/-- A part of a block row cannot collide with another part of it. The two
    arguments may have different sampling factors and different block sizes. -/
theorem slots_equal (numbers : Numbers o component)
    (a : InBlock o edge x y k i p) (b : InBlock o edge u v l j q)
    (wide : 0 < extent o.scan.parts.length p.across)
    (eq : slot component edge x k i o.scan.parts.length p = slot component edge u l j o.scan.parts.length q) :
    x = u ∧ k = l := by
  have same := numbers.different i j (List.getElem?_eq_some_iff.mp a.chosen).1
    (List.getElem?_eq_some_iff.mp b.chosen).1 (congrArg Location.part eq)
  subst j
  have := Option.some.inj (a.chosen.symm.trans b.chosen)
  subst q
  let w := extent o.scan.parts.length p.across
  have col : x * w + (k - edge i) % w = u * w + (l - edge i) % w := congrArg Location.col eq
  have row : (k - edge i) / w = (l - edge i) / w := congrArg Location.row eq
  have mk : (k - edge i) % w < w := Nat.mod_lt _ wide
  have ml : (l - edge i) % w < w := Nat.mod_lt _ wide
  have sameCol : x = u := distinct_cell (base := 0) (size := w) (x := x * w + (k - edge i) % w)
    (by omega) (by omega) (by omega) (by omega)
  subst u
  have first := a.fromLeft
  have second := b.fromLeft
  have hk := Nat.mod_add_div (k - edge i) w
  rw [row] at hk
  have hl := Nat.mod_add_div (l - edge i) w
  exact ⟨rfl, by omega⟩

/-- No earlier or later block of this MCU row can change this byte. -/
theorem own_byte (packed : s.Packed) (numbers : Numbers o component)
    (a : InBlock o edge x y k i p) (b : InBlock o edge u y l j q)
    (wide : 0 < extent o.scan.parts.length p.across)
    (first : s.Fits (slot component edge x k i o.scan.parts.length p))
    (second : s.Fits (slot component edge u l j o.scan.parts.length q)) {byte : Nat}
    (mem : s.Holds (slot component edge x k i o.scan.parts.length p) byte)
    (also : s.Holds (slot component edge u l j o.scan.parts.length q) byte) :
    x = u ∧ k = l :=
  slots_equal numbers a b wide (one_block first second packed mem also)

variable {st : Jpeg.State} {band : Band} {cs : List Channel} {ps : List Part} {coded : List File}

private theorem parts_le (start : Started st frame data band cs ps) :
    ps.length ≤ frame.channels.length := by
  obtain ⟨_, ids, -, -, -, -, -, -, -, read⟩ := start.header
  rw [start.length, (ReadFacts.list_each read).1]
  exact List.length_filter_le _ _

private theorem ForFrame.across_fits (layout : s.ForFrame frame) (names : PartNames frame data ps)
    (chosen : ChosenComponents frame data component) (start : Started st frame data band cs ps)
    (part : ps[i]? = some p) :
    (orderOf st frame band cs ps coded).across * extent ps.length p.across ≤ s.stride (component i) := by
  obtain ⟨c, found, width, -⟩ := names.factors chosen part
  have room := layout.stride _ _ found
  simp only [Frame.size, ← width] at room
  have equal := start.length
  obtain ⟨a, h, same, -⟩ := start.factors _ _ part
  cases cs with
  | nil => simp at h
  | cons b l =>
    cases l with
    | nil =>
      obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.mp h
      have zero : i = 0 := by simp at lt; omega
      subst i
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst a
      have inside := size_inside (n := frame.w) (factor := b.across) layout.across
      rw [same] at room
      simp only [orderOf, Frame.size, extent, equal, List.length_singleton, ↓reduceIte, Nat.mul_one]
      split at room
      · exact room
      · exact Nat.le_trans inside room
    | cons d rest =>
      have more : ps.length ≠ 1 := by simp at equal; omega
      have count := parts_le start
      have multi : frame.channels.length ≠ 1 := by have := names.positive; omega
      simpa only [orderOf, extent, ite_eq_right more, ite_eq_right multi] using room

/-- The formula for a block in the definition has the column of the block in
    memory. Its row number includes the rows of MCUs that have already ended. -/
theorem ForFrame.slot_fits (layout : s.ForFrame frame) (names : PartNames frame data ps)
    (chosen : ChosenComponents frame data component) (start : Started st frame data band cs ps)
    (edges : Edges frame (octet data 0) component edge)
    (a : InBlock (orderOf st frame band cs ps coded) edge x y k i p)
    (col : x < (orderOf st frame band cs ps coded).across) :
    let loc := slot component edge x k i ps.length p
    let g := blockPlace i (k - edge i) ps.length x y p
    s.Fits loc ∧ g.x = loc.col ∧ g.y = y * extent ps.length p.down + loc.row ∧
    0 < extent ps.length p.across ∧
    ∃ m, edge i ≤ m ∧ m ≤ k ∧ (m - edge i) % extent ps.length p.across = 0 ∧
      (slot component edge x m i ps.length p).row = loc.row := by
  have atPart : ps[i]? = some p := a.chosen
  obtain ⟨c, atFrame, -, high⟩ := names.factors chosen atPart
  have lt := (List.getElem?_eq_some_iff.mp atFrame).1
  rw [← layout.count] at lt
  have height := layout.height _ _ atFrame
  rw [← high] at height
  have pos := (layout.packed.high _ lt).1
  have enough := layout.across_fits (coded := coded) names chosen start atPart
  have hi := a.beforeEnd
  rw [edges.step_part names chosen atPart] at hi
  have lo := a.fromLeft
  let w := extent ps.length p.across
  let h := extent ps.length p.down
  have inner : k - edge i < w * h := by unfold w h; omega
  have wide : 0 < w := by
    by_cases zero : w = 0
    · simp [zero] at inner
    · omega
  have across := Nat.mod_lt (k - edge i) wide
  have row : (k - edge i) / w < h := (Nat.div_lt_iff_lt_mul wide).mpr (by rw [Nat.mul_comm]; exact inner)
  have tall : h ≤ s.height (component i) := by
    have count := parts_le start
    have one := names.positive
    unfold h extent
    split
    · exact pos
    · rw [height, extent, ite_eq_right (show frame.channels.length ≠ 1 by omega)]
      exact Nat.le_refl _
  have column := Nat.mul_le_mul_right w col
  rw [Nat.succ_mul] at column
  have room : x * w + (k - edge i) % w < s.stride (component i) := by
    change _ * w ≤ _ at enough
    omega
  obtain ⟨m, mlo, mhi, zero, same⟩ := row_head lo wide
  exact ⟨⟨lt, Nat.lt_of_lt_of_le row tall, room⟩, rfl, rfl, wide, m, mlo, mhi, zero, same⟩
end

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Strip.gray_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms gray_size
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Strip.own_byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms own_byte
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Strip.ForFrame.slot_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ForFrame.slot_fits

end Strip
end Kotsubu.Spec.Jpeg.WalkFollowed
