import Spec.JpegPrefix

/-! # The squares of a scan, one MCU after the other

`Order.Right` wants to know a few things about the list of squares. They are true for both kinds of scans: those with a
single component, and those with several. -/

namespace Kotsubu.Spec.Jpeg.WalkFollowed

theorem places_once (w h : Nat) : (places w h).Nodup := by
  unfold places List.Nodup
  rw [List.pairwise_map]
  refine List.pairwise_lt_range.imp fun {i j} lt same => ?_
  simp only [Prod.mk.injEq] at same
  have split := Nat.div_add_mod i w
  rw [same.1, same.2, Nat.div_add_mod] at split
  omega

theorem places_inside {w h x y : Nat} (member : (x, y) ∈ places w h) : x < w ∧ y < h := by
  unfold places at member
  simp only [List.mem_map, List.mem_range, Prod.mk.injEq] at member
  obtain ⟨i, lt, rfl, rfl⟩ := member
  have : 0 < w := by
    rcases Nat.eq_zero_or_pos w with zero | pos
    · subst zero; simp at lt
    · exact pos
  exact ⟨Nat.mod_lt _ this, by rw [Nat.div_lt_iff_lt_mul this, Nat.mul_comm]; exact lt⟩

theorem places_length (w h : Nat) : (places w h).length = w * h := by simp [places]

/- ---- A single component ---- -/

theorem alone_once (w h : Nat) : (alone w h).flatten.Nodup := by
  unfold alone List.Nodup
  rw [List.pairwise_flatten, List.pairwise_map]
  constructor
  · intro u hu
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hu
    simp
  · refine (places_once w h).imp fun {p q} other a ha b hb => ?_
    simp only [List.mem_singleton] at ha hb
    subst ha hb
    intro same
    simp only [Place.mk.injEq, true_and] at same
    exact other (Prod.ext same.1 same.2)

theorem alone_inside {w h : Nat} {p : Place} (member : p ∈ (alone w h).flatten) : p.part = 0 ∧ p.x < w ∧ p.y < h := by
  simp only [alone, List.mem_flatten, List.mem_map] at member
  obtain ⟨u, ⟨⟨x, y⟩, inside, rfl⟩, one⟩ := member
  simp only [List.mem_singleton] at one
  subst one
  exact ⟨rfl, places_inside inside⟩

theorem alone_kinds {w h : Nat} {u : List Place} (member : u ∈ alone w h) : u.map (·.part) = [0] := by
  simp only [alone, List.mem_map] at member
  obtain ⟨p, -, rfl⟩ := member
  rfl

/- ---- Several components ---- -/

/-- One MCU: all squares of the first component, then those of the next one -/
def unit (parts : List Part) (x y : Nat) : List Place := parts.zipIdx.flatMap fun (p, part) =>
  (places p.across p.down).map fun (dx, dy) => { part, x := x * p.across + dx, y := y * p.down + dy }

theorem interleaved_units (parts : List Part) (w h : Nat) : interleaved parts w h = (places w h).map fun (x, y) => unit parts x y := rfl

theorem unit_member {parts : List Part} {x y : Nat} {a : Place} (member : a ∈ unit parts x y) :
    ∃ p dx dy, parts[a.part]? = some p ∧ dx < p.across ∧ dy < p.down ∧ a.x = x * p.across + dx ∧ a.y = y * p.down + dy := by
  simp only [unit, List.mem_flatMap, List.mem_map, Prod.exists] at member
  obtain ⟨p, i, known, dx, dy, inside, rfl⟩ := member
  exact ⟨p, dx, dy, List.mem_zipIdx_iff_getElem?.mp known, (places_inside inside).1, (places_inside inside).2, rfl, rfl⟩

theorem interleaved_once (parts : List Part) (w h : Nat) : (interleaved parts w h).flatten.Nodup := by
  rw [interleaved_units]
  unfold List.Nodup
  rw [List.pairwise_flatten, List.pairwise_map]
  constructor
  · intro u hu
    obtain ⟨⟨x, y⟩, -, rfl⟩ := List.mem_map.mp hu
    show (unit parts x y).Pairwise _
    unfold unit
    rw [List.pairwise_flatMap]
    constructor
    · rintro ⟨p, i⟩ -
      rw [List.pairwise_map]
      refine (places_once _ _).imp fun {a b} other same => other ?_
      simp only [Place.mk.injEq, true_and] at same
      exact Prod.ext (by omega) (by omega)
    · have order : (parts.zipIdx.map Prod.snd).Pairwise (· < ·) := by rw [List.zipIdx_map_snd]; exact List.pairwise_lt_range'
      rw [List.pairwise_map] at order
      refine order.imp fun {p q} lt a ha b hb same => ?_
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb
      simp only [Place.mk.injEq] at same
      omega
  · refine (places_once w h).imp fun {p q} other a ha b hb same => ?_
    subst same
    obtain ⟨part, dx, dy, known, hx, hy, x_eq, y_eq⟩ := unit_member ha
    obtain ⟨part', dx', dy', known', hx', hy', x_eq', y_eq'⟩ := unit_member hb
    rw [known, Option.some.injEq] at known'
    subst known'
    have column := index_same hx hx' (x_eq.symm.trans x_eq')
    have row := index_same hy hy' (y_eq.symm.trans y_eq')
    exact other (Prod.ext column.2 row.2)

theorem interleaved_inside {parts : List Part} {w h : Nat} {a : Place} (member : a ∈ (interleaved parts w h).flatten) :
    ∃ p, parts[a.part]? = some p ∧ a.x < w * p.across ∧ a.y < h * p.down := by
  rw [interleaved_units] at member
  simp only [List.mem_flatten, List.mem_map, Prod.exists] at member
  obtain ⟨u, ⟨x, y, inside, rfl⟩, member⟩ := member
  obtain ⟨p, dx, dy, known, hx, hy, x_eq, y_eq⟩ := unit_member member
  obtain ⟨column, row⟩ := places_inside inside
  have across : (x + 1) * p.across ≤ w * p.across := Nat.mul_le_mul_right _ column
  have down : (y + 1) * p.down ≤ h * p.down := Nat.mul_le_mul_right _ row
  rw [Nat.add_mul, Nat.one_mul] at across down
  exact ⟨p, known, by omega, by omega⟩

/-- Which component each square of an MCU belongs to -/
def kindsOf (parts : List Part) : List Nat := parts.zipIdx.flatMap fun (p, part) => List.replicate (p.across * p.down) part

theorem interleaved_kinds {parts : List Part} {w h : Nat} {u : List Place} (member : u ∈ interleaved parts w h) : u.map (·.part) = kindsOf parts := by
  rw [interleaved_units] at member
  simp only [List.mem_map, Prod.exists] at member
  obtain ⟨x, y, -, rfl⟩ := member
  unfold unit kindsOf
  rw [List.map_flatMap]
  congr 1
  funext ⟨p, part⟩
  rw [List.map_map]
  rw [show ((fun a : Place => a.part) ∘ fun (d : Nat × Nat) => ({ part, x := x * p.across + d.1, y := y * p.down + d.2 } : Place)) = fun _ => part from rfl]
  rw [List.map_const', places_length]

theorem kinds_known {parts : List Part} {k : Nat} (member : k ∈ kindsOf parts) : k < parts.length := by
  simp only [kindsOf, List.mem_flatMap, Prod.exists] at member
  obtain ⟨p, i, known, same⟩ := member
  rw [(List.mem_replicate.mp same).2]
  exact (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp known)).1

/-- The blocks of the MCU in column x and row y, if there are several components. They are in this order, and at these places. -/
theorem place_right (parts : List Part) {w h x y : Nat} (column : x < w) (row : y < h) :
    (interleaved parts w h)[y * w + x]? = some (parts.zipIdx.flatMap fun (p, part) =>
      (places p.across p.down).map fun (dx, dy) => { part, x := x * p.across + dx, y := y * p.down + dy }) := by
  have inside : y * w + x < w * h := by
    have : (y + 1) * w ≤ h * w := Nat.mul_le_mul_right w row
    rw [Nat.mul_comm w h]
    rw [Nat.add_mul] at this
    omega
  have column_of : (y * w + x) % w = x := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt column]
  have row_of : (y * w + x) / w = y := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt column, Nat.zero_add]
  simp [interleaved, places, List.getElem?_map, List.getElem?_range inside, column_of, row_of]

/-- The same if the scan only has one component -/
theorem place_alone {w h x y : Nat} (column : x < w) (row : y < h) : (alone w h)[y * w + x]? = some [{ part := 0, x, y }] := by
  have inside : y * w + x < w * h := by
    have : (y + 1) * w ≤ h * w := Nat.mul_le_mul_right w row
    rw [Nat.mul_comm w h]
    rw [Nat.add_mul] at this
    omega
  have column_of : (y * w + x) % w = x := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt column]
  have row_of : (y * w + x) / w = y := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt column, Nat.zero_add]
  simp [alone, places, List.getElem?_map, List.getElem?_range inside, column_of, row_of]

end Kotsubu.Spec.Jpeg.WalkFollowed
