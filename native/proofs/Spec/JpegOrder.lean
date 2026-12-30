import Spec.JpegPrefix

/-! # The program in C is always where the decoder is

`Goes` has the steps of native/proofs/memory/jpeg-walk.h, with what CBMC proves about each of them. -/

namespace Kotsubu.Spec.Jpeg.WalkFollowed

open Places (after valid sequential Alike)

/- ---- Lists with lists of the same length ---- -/

theorem flat_length {α : Type} {q : Nat} (lists : List (List α)) (same : ∀ u ∈ lists, u.length = q) : lists.flatten.length = lists.length * q := by
  induction lists with
  | nil => simp
  | cons u lists ih =>
    rw [List.flatten_cons, List.length_append, ih (fun v h => same v (by simp [h])), same u (by simp), List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem flat_at {α : Type} {q r : Nat} (lt : r < q) : ∀ (lists : List (List α)) (t : Nat), (∀ u ∈ lists, u.length = q) →
    lists.flatten[t * q + r]? = lists[t]?.bind (·[r]?) := by
  intro lists
  induction lists with
  | nil => intro t _; simp
  | cons u lists ih =>
    intro t same
    have length := same u (by simp)
    rw [List.flatten_cons]
    cases t with
    | zero => rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by omega)]; simp
    | succ t =>
      rw [Nat.add_mul, Nat.one_mul, List.getElem?_append_right (by omega), show t * q + q + r - u.length = t * q + r by omega, ih t (fun v h => same v (by simp [h]))]
      simp

section
variable {o : Order} {final : Array Squares} {j l : Nat} {data : File} {m : Memory}

theorem Order.Right.each (right : o.Right final) : ∀ u ∈ o.units, u.length = o.kinds.length := by
  intro u hu
  rw [← right.kinds u hu, List.length_map]

theorem now_length (right : o.Right final) (j : Nat) : (o.now j).length = min o.n (o.units.length - j * o.n) * o.kinds.length := by
  unfold Order.now
  rw [flat_length _ (fun u hu => right.each u ((List.drop_sublist _ _).subset ((List.take_sublist _ _).subset hu))), List.length_take, List.length_drop]

theorem now_at (right : o.Right final) {t k : Nat} (ht : t < o.n) (hk : k < o.kinds.length) :
    (o.now j)[t * o.kinds.length + k]? = o.units[j * o.n + t]?.bind (·[k]?) := by
  unfold Order.now
  rw [flat_at hk _ _ (fun u hu => right.each u ((List.drop_sublist _ _).subset ((List.take_sublist _ _).subset hu)))]
  rw [List.getElem?_take, ite_eq_left ht, List.getElem?_drop]

/- ---- The end of a segment ---- -/

/-- The definition reads the rest of the segment from here. -/
theorem stand_rest (right : o.Right final) (stand : Stand o j l data m) : ∃ last, ((o.now j).drop l).foldlM (o.scan.next data) m = .ok last ∧
    (last.bit + 7) / 8 = data.size ∧ o.scan.intervals o.n (o.segments.drop (j + 1)) (o.units.drop ((j + 1) * o.n)) last.squares = .ok final := by
  obtain ⟨squares, s, last, front, all, -, bit, same, -, others⟩ := segment_whole right stand.segment
  obtain ⟨squares', front', read⟩ := stand.read
  rw [front, Except.ok.injEq] at front'
  subst front' same
  rw [← List.take_append_drop l (o.now j), List.foldlM_append] at all
  simp only [read, bind, Except.bind] at all
  exact ⟨last, all, bit, others⟩

theorem stand_last (right : o.Right final) (stand : Stand o j (o.now j).length data m) :
    (m.bit + 7) / 8 = data.size ∧ o.scan.intervals o.n (o.segments.drop (j + 1)) (o.units.drop ((j + 1) * o.n)) m.squares = .ok final := by
  obtain ⟨last, read, bit, others⟩ := stand_rest right stand
  rw [List.drop_length, List.foldlM_nil] at read
  simp only [pure, Except.pure, Except.ok.injEq] at read
  subst read
  exact ⟨bit, others⟩

/-- No square goes over the end of its segment. -/
theorem stand_bit (right : o.Right final) : ∀ (left l : Nat) (m : Memory), l + left = (o.now j).length → Stand o j l data m → m.bit ≤ 8 * data.size := by
  intro left
  induction left with
  | zero =>
    intro l m whole stand
    rw [Nat.add_zero] at whole
    subst whole
    have := (stand_last right stand).1
    omega
  | succ left ih =>
    intro l m whole stand
    obtain ⟨next, there, gives⟩ := stand_next right stand (List.getElem?_eq_getElem (show l < (o.now j).length by omega))
    have := ih (l + 1) next (by omega) there
    have bits := Places.after_bit _ _ data 0 m.bit 63 |> fun h => gives.bit ▸ h
    omega

/-- Once it is read, a square stays as it is until the end. -/
theorem stand_final (right : o.Right final) (stand : Stand o j l data m) {q : Place} (out : q ∉ o.rest j l) : cell final q = cell m.squares q := by
  obtain ⟨last, read, -, others⟩ := stand_rest right stand
  have parts : o.rest j l = (o.now j).drop l ++ (o.units.drop ((j + 1) * o.n)).flatten := by
    rw [rest_drop, rest_eq, List.drop_append_of_le_length stand.length]
    unfold Order.rest
    rw [List.drop_zero]
  rw [parts, List.mem_append, not_or] at out
  rw [intervals_cell _ _ _ _ out.2 others, fold_cell _ _ _ out.1 read]

/-- Behind a restart marker: the next segment, and sums that are 0 -/
theorem stand_restart (right : o.Right final) (stand : Stand o j (o.now j).length data m) (more : (j + 1) * o.n < o.units.length) :
    ∃ data', Stand o (j + 1) 0 data' { before := m.squares.map fun _ => 0, squares := m.squares } := by
  have others := (stand_last right stand).2
  have lt : j < o.segments.length := (List.getElem?_eq_some_iff.mp stand.segment).1
  have next : j + 1 < o.segments.length := by
    rcases Nat.lt_or_ge (j + 1) o.segments.length with h | h
    · exact h
    · rw [List.drop_eq_nil_of_le h] at others
      have := congrArg List.length (intervals_nil others).1
      rw [List.length_drop, List.length_nil] at this
      omega
  refine ⟨o.segments[j + 1], List.getElem?_eq_getElem next, ⟨m.squares, ?_, by simp [pure, Except.pure]⟩, Nat.zero_le _, rfl, ⟨stand.size.1, by simp [stand.size.1]⟩, ?_, ?_, ?_⟩
  · have read := right.read
    rw [← List.take_append_drop (j + 1) o.segments] at read
    obtain ⟨s, front, -⟩ := intervals_split right.positive _ _ _ _ _ read
    rw [List.length_take, Nat.min_eq_left (by omega)] at front
    have parts : o.segments.take (j + 1) = o.segments.take j ++ [data] := by rw [List.take_add_one, stand.segment, Option.toList_some]
    have whole := front
    rw [parts] at whole
    obtain ⟨first, before, one⟩ := intervals_split right.positive _ _ _ _ _ whole
    rw [List.length_take, Nat.min_eq_left (by omega)] at before one
    rw [List.take_take, Nat.min_eq_left (Nat.mul_le_mul_right _ (by omega))] at before
    obtain ⟨squares, before', now⟩ := stand.read
    rw [before, Except.ok.injEq] at before'
    subst before'
    obtain ⟨-, s', single, nil⟩ := intervals_cons one
    have same := (intervals_nil nil).2
    subst same
    obtain ⟨last, all, -, -, same⟩ := interval_parts single
    have units : (((o.units.take ((j + 1) * o.n)).drop (j * o.n)).take o.n).flatten = o.now j := by
      unfold Order.now
      rw [List.drop_take, List.take_take, show (j + 1) * o.n - j * o.n = o.n by rw [Nat.add_mul]; omega, Nat.min_self]
    rw [units] at all
    rw [List.take_length, all, Except.ok.injEq] at now
    subst now
    rw [front, same]
  · intro i inside
    have : (m.squares.map fun _ => (0 : Int))[i]! = 0 := by simp [stand.size.1, inside]
    simp only [this]
    rfl
  · intro p h
    exact stand.inside p (by rw [rest_next]; exact h)
  · intro p h
    exact stand.blank p (by rw [rest_next]; exact h)

theorem base_next (segment : o.segments[j]? = some data) : o.base (j + 1) = o.base j + 8 * data.size := by
  unfold Order.base
  rw [List.take_add_one, segment, Option.toList_some, List.map_append, List.sum_append]
  simp [Nat.mul_add]

theorem base_most (o : Order) (j : Nat) : o.base j ≤ o.base o.segments.length := by
  unfold Order.base
  rw [List.take_length]
  have : o.segments = o.segments.take j ++ o.segments.drop j := (List.take_append_drop _ _).symm
  rw [this, List.map_append, List.sum_append, ← this]
  omega

/- ---- The program ---- -/

/-- The program for one square reads other bytes, which are the same up to the end of the segment. It starts at bit `start` there. -/
def followed (o : Order) (component : Nat → Nat) (any : Any) (s : State) (other : File) (start i : Nat) : State :=
  let square := after o.scan.parts[i]!.dc o.scan.parts[i]!.ac other 0 start 63
  if square.status = .complete then jpegSaysNext any s o.kinds.length (component i) ((s.saidWalk.bit + (square.bit - start)) % 2 ^ 64) (square.levels 0)
  else { s with saidWalk.status := 1 }

/-- A step of the program, with the number of the segment before and after it -/
inductive Goes (o : Order) (component : Nat → Nat) (any : Any) : Nat → State → Nat → State → Prop where
  | square {j : Nat} {s : State} {data other : File} {start d k i : Nat} (segment : o.segments[j]? = some data) (same : Alike data other d (8 * data.size))
      (at_start : start + o.base j = s.saidWalk.bit + d) (part : s.saidWalk.part = k) (kind : o.kinds[k]? = some i) (column : s.saidWalk.x < o.across)
      (row : s.saidWalk.y < o.down) (left : o.interval = 0 ∨ s.saidWalk.done < o.interval) : Goes o component any j s j (followed o component any s other start i)
  | row {j : Nat} {s : State} (part : s.saidWalk.part = 0) (column : s.saidWalk.x = o.across) : Goes o component any j s j (jpegSaysRowEnd any s o.across)
  | restart {j : Nat} {s : State} (part : s.saidWalk.part = 0) (done : s.saidWalk.done = o.interval) (some : 0 < o.interval)
      (more : s.saidWalk.y * o.across + s.saidWalk.x < o.across * o.down) :
      Goes o component any j s (j + 1) (jpegSaysRestart any s o.interval (o.base (j + 1) % 2 ^ 64))

/-- Behind the header of a scan, the program begins with jpeg_says_first(), whatever it was before. -/
inductive Reaches (o : Order) (component : Nat → Nat) (any : Any) : Nat → State → Prop where
  | begin (s : State) : Reaches o component any 0 (jpegSaysFirst any s)
  | step {j j' : Nat} {s s' : State} : Reaches o component any j s → Goes o component any j s j' s' → Reaches o component any j' s'

/-- The components of a scan have different numbers among those of the file. -/
structure Numbers (o : Order) (component : Nat → Nat) : Prop where
  small : ∀ i, i < o.scan.parts.length → component i < 4
  different : ∀ i k, i < o.scan.parts.length → k < o.scan.parts.length → component i = component k → i = k

/-- The program is where the definition is. -/
structure There (o : Order) (component : Nat → Nat) (j l : Nat) (m : Memory) (s : State) : Prop where
  going : s.saidWalk.status = 0
  bit : s.saidWalk.bit = o.base j + m.bit
  sums : ∀ i, i < o.scan.parts.length → (s.saidWalk.sum (component i) : Int) = m.before[i]! % 2 ^ 32
  part : s.saidWalk.part = (l % o.kinds.length : Nat)
  done : s.saidWalk.done = (l / o.kinds.length : Nat)
  column : 0 ≤ s.saidWalk.x ∧ s.saidWalk.x ≤ o.across
  row : 0 ≤ s.saidWalk.y
  mcu : s.saidWalk.y * o.across + s.saidWalk.x = (j * o.n + l / o.kinds.length : Nat)

theorem Order.Right.blocks (right : o.Right final) : 0 < o.kinds.length := List.length_pos_iff.mpr right.any

/-- What the program and the definition know about a square: its place, and all of its levels, also at the end of the scan -/
structure Known (o : Order) (component : Nat → Nat) (final : Array Squares) (s next : State) (other : File) (start k i : Nat) (p : Place) : Prop where
  place : o.units[(s.saidWalk.y * o.across + s.saidWalk.x).toNat]?.bind (·[k]?) = some p
  part : p.part = i
  first : ∃ level : Int, (cell final p)[0]? = some level ∧ (next.saidWalk.sum (component i) : Int) = level % 2 ^ 32
  range : ∀ dc, (cell final p)[0]? = some dc → -1024 ≤ dc ∧ dc ≤ 1023
  levels : ∀ w, 0 < w → w < 64 → (cell final p)[w]? = some ((after o.scan.parts[i]!.dc o.scan.parts[i]!.ac other 0 start 63).levels w)

theorem square_right (right : o.Right final) {component : Nat → Nat} (numbers : Numbers o component) {any : Any} {s : State} {other : File} {start d k i : Nat}
    (stand : Stand o j l data m) (there : There o component j l m s) (same : Alike data other d (8 * data.size))
    (at_start : start + o.base j = s.saidWalk.bit + d) (part : s.saidWalk.part = k) (kind : o.kinds[k]? = some i) (column : s.saidWalk.x < o.across)
    (row : s.saidWalk.y < o.down) (left : o.interval = 0 ∨ s.saidWalk.done < o.interval) :
    ∃ next p, Stand o j (l + 1) data next ∧ There o component j (l + 1) next (followed o component any s other start i) ∧
      Known o component final s (followed o component any s other start i) other start k i p := by
  have blocks := right.blocks
  have k_eq : k = l % o.kinds.length := by have := there.part; omega
  have k_small : k < o.kinds.length := by rw [k_eq]; exact Nat.mod_lt _ blocks
  -- This MCU is one of the scan, and one of the segment.
  have mcu := there.mcu
  have in_scan : j * o.n + l / o.kinds.length < o.units.length := by
    rw [right.count]
    have rows : (s.saidWalk.y + 1) * (o.across : Int) ≤ o.down * o.across := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [Int.add_mul, Int.one_mul] at rows
    have : ((j * o.n + l / o.kinds.length : Nat) : Int) < ((o.across * o.down : Nat) : Int) := by
      rw [← mcu, Int.natCast_mul, Int.mul_comm (o.across : Int)]
      omega
    exact Int.ofNat_lt.mp this
  have in_segment : l / o.kinds.length < o.n := by
    have done := there.done
    unfold Order.n at in_scan ⊢
    split
    · next none =>
      rw [ite_eq_left none] at in_scan
      exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) in_scan
    · next some => rcases left with h | h <;> omega
  obtain ⟨u, hu⟩ : ∃ u, o.units[j * o.n + l / o.kinds.length]? = some u := ⟨_, List.getElem?_eq_getElem in_scan⟩
  have member : u ∈ o.units := List.mem_of_getElem? hu
  obtain ⟨p, hp⟩ : ∃ p, u[k]? = some p := ⟨_, List.getElem?_eq_getElem (by rw [right.each u member]; exact k_small)⟩
  have p_part : p.part = i := by
    have := right.kinds u member
    rw [← this, List.getElem?_map, hp, Option.map_some, Option.some.injEq] at kind
    exact kind
  have at_l : (o.now j)[l]? = some p := by
    have split : l = l / o.kinds.length * o.kinds.length + k := by rw [k_eq, Nat.mul_comm]; exact (Nat.div_add_mod _ _).symm
    rw [split, now_at right in_segment k_small, hu, Option.bind_some, hp]
  obtain ⟨next, stand', gives⟩ := stand_next right stand at_l
  subst p_part
  have known : p.part < o.scan.parts.length := right.known _ (List.mem_of_getElem? kind)
  have bound := stand_bit right _ _ _ (Nat.add_sub_cancel' stand'.length) stand'
  have from_bit : start = m.bit + d := by have := there.bit; omega
  have elsewhere := Places.behind _ _ same 0 m.bit 63 gives.complete (by rw [← gives.bit]; exact bound)
  rw [← from_bit] at elsewhere
  have later := Places.after_bit o.scan.parts[p.part]!.dc o.scan.parts[p.part]!.ac data 0 m.bit 63
  obtain ⟨complete, new_bit, new_sum, new_others, new_first, new_levels, -⟩ := gives
  generalize after o.scan.parts[p.part]!.dc o.scan.parts[p.part]!.ac data 0 m.bit 63 = a at *
  rw [← new_bit] at later
  have base := base_next (o := o) stand.segment
  have most := base_most o (j + 1)
  have small := right.small
  have shown : followed o component any s other start p.part =
      jpegSaysNext any s o.kinds.length (component p.part) (o.base j + next.bit) (a.levels 0) := by
    unfold followed
    simp only [elsewhere, Places.State.shift, complete, ite_true]
    have place : (o.base j + m.bit + (next.bit + d - (m.bit + d))) % 2 ^ 64 = o.base j + next.bit := by
      rw [show o.base j + m.bit + (next.bit + d - (m.bit + d)) = o.base j + next.bit by omega]
      exact Nat.mod_eq_of_lt (by omega)
    rw [← new_bit, there.bit, from_bit, place]
  have index : component p.part &&& 3 = component p.part := by
    have := numbers.small _ known
    rw [show 3 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have running : (s.saidWalk.status == 1) = false := by rw [there.going]; rfl
  generalize change_eq : a.levels 0 = change at *
  have sum_eq : next.before[p.part]! = m.before[p.part]! + change := new_sum
  have new_sums : ∀ c, c < o.scan.parts.length →
      ((if component c = component p.part then (s.saidWalk.sum (component p.part) + (change % 2 ^ 32).toNat) % 2 ^ 32 else s.saidWalk.sum (component c) : Nat) : Int) = next.before[c]! % 2 ^ 32 := by
    intro c hc
    split
    · next equal =>
      have := numbers.different _ _ hc known equal
      subst this
      have := there.sums _ hc
      rw [sum_eq]
      omega
    · next other =>
      rw [new_others c (fun h => other (by rw [h]))]
      exact there.sums c hc
  have there' : There o component j (l + 1) next (followed o component any s other start p.part) := by
    rw [shown]
    unfold jpegSaysNext
    simp only [running, index, there.part, Bool.false_eq_true, ite_false, decide_eq_true_eq]
    have column_least := there.column.1
    by_cases more : k + 1 < o.kinds.length
    · have parts : (l + 1) % o.kinds.length = l % o.kinds.length + 1 ∧ (l + 1) / o.kinds.length = l / o.kinds.length := by
        have := Nat.div_add_mod l o.kinds.length
        refine ⟨?_, ?_⟩
        · rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < o.kinds.length by omega), Nat.mod_eq_of_lt (by omega)]
        · rw [Nat.add_div blocks, Nat.mod_eq_of_lt (show 1 < o.kinds.length by omega), Nat.div_eq_of_lt (show 1 < o.kinds.length by omega), ite_eq_right (by omega)]
          omega
      rw [ite_eq_left (show ((l % o.kinds.length : Nat) : Int) + 1 < (o.kinds.length : Int) by omega)]
      exact ⟨there.going, rfl, new_sums, by simp only [parts.1]; omega, by simp only [parts.2]; exact there.done, there.column, there.row, by simp only [parts.2]; exact mcu⟩
    · have parts : (l + 1) % o.kinds.length = 0 ∧ (l + 1) / o.kinds.length = l / o.kinds.length + 1 := by
        have := Nat.div_add_mod l o.kinds.length
        have whole : l + 1 = (l / o.kinds.length + 1) * o.kinds.length := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
        exact ⟨by rw [whole, Nat.mul_mod_left], by rw [whole, Nat.mul_div_cancel _ blocks]⟩
      rw [ite_eq_right (show ¬((l % o.kinds.length : Nat) : Int) + 1 < (o.kinds.length : Int) by omega)]
      refine ⟨there.going, rfl, new_sums, by simp only [parts.1]; rfl, by simp only [parts.2, there.done]; omega, by simp only; omega, there.row, ?_⟩
      simp only [parts.2]
      omega
  refine ⟨next, p, stand', there', ?_, rfl, ?_, ?_, ?_⟩
  · rw [mcu, Int.toNat_natCast, hu, Option.bind_some, hp]
  all_goals
    have done : p ∉ o.rest j (l + 1) := by
      have once : (o.rest j l).Nodup := right.once.sublist (rest_sublist o j l)
      rw [rest_cons at_l, List.nodup_cons] at once
      exact once.1
  · exact ⟨next.before[p.part]!, by rw [stand_final right stand' done]; exact new_first, there'.sums _ known⟩
  · intro dc value
    rw [stand_final right stand' done, new_first] at value
    rw [← Option.some.inj value]
    exact (Places.fits_iff [] _).mp (stand'.fits _ known)
  · intro w pos lt
    rw [stand_final right stand' done, new_levels w pos lt, elsewhere]
    simp only [Places.State.shift]

/-- When a row of MCUs is complete, the next one is the first of the next row. -/
theorem row_right {component : Nat → Nat} {any : Any} {s : State} (there : There o component j l m s) (column : s.saidWalk.x = o.across) :
    There o component j l m (jpegSaysRowEnd any s o.across) := by
  have running : (s.saidWalk.status == 1) = false := by rw [there.going]; rfl
  have mcu := there.mcu
  have row := there.row
  unfold jpegSaysRowEnd
  simp only [running, Bool.false_eq_true, ite_false]
  refine ⟨there.going, there.bit, there.sums, there.part, there.done, by simp, by simp only; omega, ?_⟩
  simp only [Int.add_mul, Int.one_mul]
  omega

/-- Wherever the program goes, the definition is there, too. In a valid file, it never finds a fault. -/
theorem reaches_right (right : o.Right final) {component : Nat → Nat} (numbers : Numbers o component) {any : Any} {j : Nat} {s : State}
    (reaches : Reaches o component any j s) : ∃ l data m, Stand o j l data m ∧ There o component j l m s := by
  induction reaches with
  | begin s =>
    obtain ⟨data, stand⟩ := stand_start right
    refine ⟨0, data, _, stand, ?_⟩
    unfold jpegSaysFirst
    refine ⟨rfl, by simp [Order.base], ?_, by simp, by simp, by simp, by simp, by simp⟩
    intro i inside
    have four := numbers.small i inside
    have still : ((o.squares.map fun _ => (0 : Int))[i]! : Int) = 0 := by simp [right.size, inside]
    simp only [still]
    have : component i = 0 ∨ component i = 1 ∨ component i = 2 ∨ component i = 3 := by omega
    rcases this with h | h | h | h <;> simp [h]
  | @step at_j _ s _ _ goes ih =>
    obtain ⟨l, data, m, stand, there⟩ := ih
    cases goes with
    | square segment same at_start part kind column row left =>
      rw [stand.segment, Option.some.injEq] at segment
      subst segment
      obtain ⟨next, p, stand', there', -⟩ := square_right right numbers (any := any) stand there same at_start part kind column row left
      exact ⟨_, _, _, stand', there'⟩
    | row part column => exact ⟨_, _, _, stand, row_right there column⟩
    | restart part done some more =>
      have n_eq : o.n = o.interval := by unfold Order.n; rw [ite_eq_right (by omega)]
      have blocks := right.blocks
      have whole : l = o.n * o.kinds.length := by
        have h1 := there.part
        have h2 := there.done
        have := Nat.div_add_mod l o.kinds.length
        rw [show l % o.kinds.length = 0 by omega, show l / o.kinds.length = o.n by omega, Nat.mul_comm] at this
        omega
      have behind : (at_j + 1) * o.n < o.units.length := by
        have mcu := there.mcu
        rw [show l / o.kinds.length = o.n by have := there.done; omega] at mcu
        rw [right.count, Nat.add_mul, Nat.one_mul]
        rw [mcu] at more
        exact Int.ofNat_lt.mp (by rw [Int.natCast_mul o.across]; exact more)
      have length : (o.now at_j).length = l := by
        rw [now_length right, whole, Nat.min_eq_left]
        rw [Nat.add_mul, Nat.one_mul] at behind
        omega
      rw [← length] at stand
      obtain ⟨data', stand'⟩ := stand_restart right stand behind
      refine ⟨0, data', _, stand', ?_⟩
      have running : (s.saidWalk.status == 1) = false := by rw [there.going]; rfl
      have still : ∀ i, i < o.scan.parts.length → ((m.squares.map fun _ => (0 : Int))[i]! : Int) = 0 := by
        intro i inside
        simp [stand.size.1, inside]
      have part0 := there.part
      have mcu := there.mcu
      have done_eq := there.done
      have small := right.small
      have most := base_most o (at_j + 1)
      unfold jpegSaysRestart
      simp only [running, Bool.false_eq_true, ite_false]
      refine ⟨there.going, ?_, ?_, by simp only; rw [Nat.zero_mod]; exact part, by simp, there.column, there.row, ?_⟩
      · simp only [Nat.add_zero]
        exact Nat.mod_eq_of_lt (by omega)
      · intro i inside
        have four := numbers.small i inside
        simp only [still i inside]
        have : component i = 0 ∨ component i = 1 ∨ component i = 2 ∨ component i = 3 := by omega
        rcases this with h | h | h | h <;> simp [h]
      · simp only [Nat.zero_div, Nat.add_zero]
        rw [mcu, show l / o.kinds.length = o.n by omega, Nat.add_mul, Nat.one_mul]

/-- At the end, behind the last MCU of the last row, the definition is also at its end: these are the levels that it gives, the
    data has no other segment, and at most 7 bits are left. -/
theorem end_right (right : o.Right final) {component : Nat → Nat} (numbers : Numbers o component) {any : Any} {s : State}
    (reaches : Reaches o component any j s) (part : s.saidWalk.part = 0) (all : s.saidWalk.y * o.across + s.saidWalk.x = o.across * o.down) :
    j + 1 = o.segments.length ∧ 8 * ((s.saidWalk.bit + 7) / 8) = o.base o.segments.length ∧ s.saidWalk.done ≤ o.n := by
  obtain ⟨l, data, m, stand, there⟩ := reaches_right right numbers reaches
  have blocks := right.blocks
  have mcu := there.mcu
  rw [all, ← Int.natCast_mul, ← right.count] at mcu
  have mcu := Int.ofNat_inj.mp mcu
  have at_part := there.part
  have split := Nat.div_add_mod l o.kinds.length
  rw [show l % o.kinds.length = 0 by omega, Nat.mul_comm, Nat.add_zero] at split
  have length := stand.length
  rw [now_length right, ← split] at length
  have fewer := Nat.le_of_mul_le_mul_right length blocks
  have exact_length : (o.now j).length = l := by
    have tight : min o.n (o.units.length - j * o.n) = l / o.kinds.length := by
      generalize l / o.kinds.length = units at mcu fewer ⊢
      omega
    rw [now_length right, tight]
    exact split
  rw [← exact_length] at stand
  obtain ⟨bits, others⟩ := stand_last right stand
  have nothing : o.units.drop ((j + 1) * o.n) = [] := List.drop_eq_nil_of_le (by rw [Nat.add_mul]; omega)
  rw [nothing] at others
  have over : o.segments.drop (j + 1) = [] := by
    cases h : o.segments.drop (j + 1) with
    | nil => rfl
    | cons data others' => rw [h] at others; exact absurd rfl (intervals_cons others).1
  have lt := (List.getElem?_eq_some_iff.mp stand.segment).1
  have last : j + 1 = o.segments.length := by
    have := congrArg List.length over
    rw [List.length_drop, List.length_nil] at this
    omega
  refine ⟨last, ?_, ?_⟩
  · rw [← last, base_next stand.segment, there.bit]
    have : o.base j % 8 = 0 := by unfold Order.base; exact Nat.mul_mod_right _ _
    omega
  · have := there.done
    omega
end

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.square_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square_right
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.reaches_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reaches_right
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.end_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms end_right

end Kotsubu.Spec.Jpeg.WalkFollowed
