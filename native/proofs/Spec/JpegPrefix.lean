import Spec.JpegWalkFollowed
import Spec.JpegBehind

/-! # A baseline scan, from its first bit to its last square

native/proofs/memory/jpeg-walk.h goes from square to square while the reader reads a scan. `Stand` is what the
definition knows after j segments and l squares of the next one. It begins behind the header, and only goes on like
`Scan.intervals`. The program always is at such a place, and never at a fault, if the file is valid. So its levels
are those that the definition has at the end. -/

namespace Kotsubu.Spec.Jpeg.Places

/- ---- One square ---- -/

theorem codes_alone (sc one : Scan) (last : sc.last = one.last) (next : Cursor → Read Cursor) (most : Nat) (c : Cursor) :
    sc.codes next most c = one.codes next most c := by
  induction most generalizing c with
  | zero => rfl
  | succ most ih =>
    unfold Scan.codes
    simp only [last, ih]

theorem square_alone {sc : Scan} (band : sc.toBand = { first := 0, last := 63, high := 0, low := 0 }) (order : sc.progressive = false)
    (bits : sc.bits = 8) (p : Part) (data : File) (before : Int) (c : Cursor) :
    sc.square p data before c = (sequential [p]).square p data before c := by
  have first : sc.first = 0 := by rw [band]
  have last : sc.last = 63 := by rw [band]
  have high : sc.high = 0 := by rw [band]
  have low : sc.low = 0 := by rw [band]
  have dc : sc.firstDc p.dc data before c = (sequential [p]).firstDc p.dc data before c := by
    unfold Scan.firstDc Scan.fits
    simp only [low, bits, sequential]
    rfl
  have ac : sc.firstAc p.ac data = (sequential [p]).firstAc p.ac data := by
    funext c
    unfold Scan.firstAc Scan.endOfBand
    simp only [last, low, bits, order, sequential]
    rfl
  have same : ∀ next most c, sc.codes next most c = (sequential [p]).codes next most c := codes_alone sc _ last
  have first' : (sequential [p]).first = 0 := rfl
  have high' : (sequential [p]).high = 0 := rfl
  unfold Scan.square
  simp only [first, high, first', high', gt_iff_lt, Nat.lt_irrefl, ite_false, ite_true, dc, ac, same]

theorem firstAc_ends {parts : List Part} {ac : Code} {data : File} {c next : Cursor} (one : c.ends ≤ 1)
    (h : (sequential parts).firstAc ac data c = .ok next) : next.ends ≤ 1 := by
  unfold Scan.firstAc Scan.endOfBand at h
  cases hd : ac.decode data c.bit with
  | error e => simp [hd, bind, Except.bind] at h
  | ok found =>
    obtain ⟨value, bit⟩ := found
    simp only [hd, bind, Except.bind] at h
    split at h
    · split at h
      · by_cases zero : value / 16 = 0
        · simp [rule, zero, highBits, pure, Except.pure] at h
          rw [← h]; simp
        · simp [rule, zero, sequential] at h
      · unfold rule at h
        split at h
        · cases h
        · simp only [pure, Except.pure, Except.ok.injEq] at h
          rw [← h]; exact one
    · unfold rule at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · simp only [pure, Except.pure, Except.ok.injEq] at h
            rw [← h]; exact one

theorem codes_ends {parts : List Part} {ac : Code} {data : File} :
    ∀ (most : Nat) (c last : Cursor), c.ends ≤ 1 → (sequential parts).codes ((sequential parts).firstAc ac data) most c = .ok last → last.ends ≤ 1
  | 0, c, last, one, h => by
    simp only [Scan.codes, Except.ok.injEq] at h
    rw [← h]; exact one
  | most + 1, c, last, one, h => by
    unfold Scan.codes at h
    split at h
    · simp only [Except.ok.injEq] at h
      rw [← h]; exact one
    · cases hn : (sequential parts).firstAc ac data c with
      | error e => simp [hn, bind, Except.bind] at h
      | ok next =>
        simp only [hn, bind, Except.bind] at h
        exact codes_ends most next last (firstAc_ends one hn) h

/-- Only progressive files have a common end of several squares. -/
theorem square_ends {p : Part} {data : File} {before : Int} {c last : Cursor} (zero : c.ends = 0)
    (h : (sequential [p]).square p data before c = .ok last) : last.ends = 0 := by
  unfold Scan.square at h
  have first0 : ¬(sequential [p]).first > 0 := by simp [sequential]
  have high0 : (sequential [p]).high = 0 := rfl
  simp only [first0, high0, ite_false, ite_true] at h
  cases hd : (sequential [p]).firstDc p.dc data before c with
  | error e => simp [hd, bind, Except.bind] at h
  | ok one =>
    have ends : one.ends = 0 := by
      unfold Scan.firstDc at hd
      cases he : p.dc.decode data c.bit with
      | error e => simp [he, bind, Except.bind] at hd
      | ok found =>
        cases hb : highBits data found.2 found.1 with
        | error e => simp [he, hb, bind, Except.bind] at hd
        | ok b =>
          simp only [he, hb, bind, Except.bind] at hd
          unfold rule at hd
          split at hd
          · cases hd
          · simp only [pure, Except.pure, Except.ok.injEq] at hd
            rw [← hd]; exact zero
    simp only [hd, bind, Except.bind] at h
    cases hc : (sequential [p]).codes ((sequential [p]).firstAc p.ac data) 64 one with
    | error e => simp [hc] at h
    | ok all =>
      simp only [hc, pure, Except.pure, Except.ok.injEq] at h
      have := codes_ends 64 one all (by omega) hc
      rw [← h]
      simp only
      omega

/-- The same state for another first level of the square before -/
def State.raise (s : State) (before : Int) : State := { s with levels := fun k => if k = 0 then before + s.levels 0 else s.levels k }

theorem step_raise (ac : Code) (data : File) (before : Int) (s : State) (behind : 1 ≤ s.k) :
    step ac data (s.raise before) = (step ac data s).raise before ∧ 1 ≤ (step ac data s).k := by
  unfold step State.raise
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨rfl, behind⟩
    | exact ⟨rfl, by simp only; omega⟩
    | (refine ⟨?_, by simp only; omega⟩
       simp only [State.mk.injEq, true_and]
       funext i
       simp only [set]
       repeat' split
       all_goals first | rfl | omega)

/-- What a square changes doesn't depend on the first level of the square before. -/
theorem after_raise (dc ac : Code) (data : File) (before : Int) (bit m : Nat) :
    after dc ac data before bit m = (after dc ac data 0 bit m).raise before ∧ 1 ≤ (after dc ac data 0 bit m).k := by
  induction m with
  | zero =>
    refine ⟨?_, Nat.le_refl _⟩
    unfold after begin State.raise
    dsimp only
    congr 1
    funext i
    simp only [set]
    split
    · simp
    · rfl
  | succ m ih =>
    unfold after
    rw [ih.1]
    exact step_raise ac data before _ ih.2

theorem after_bit (dc ac : Code) (data : File) (before : Int) (bit m : Nat) : bit ≤ (after dc ac data before bit m).bit := by
  induction m with
  | zero => unfold after begin; dsimp only; omega
  | succ m ih => exact Nat.le_trans ih (step_bit ac data _)

end Kotsubu.Spec.Jpeg.Places

namespace Kotsubu.Spec.Jpeg.WalkFollowed

open Places (after valid sequential Alike)

/- ---- Cells ---- -/

/-- The levels of a square -/
def cell (squares : Array Squares) (p : Place) : Array Int := (squares[p.part]?.bind (·.get? p.x p.y)).getD blank

/-- Is there such a square? -/
def Inside (squares : Array Squares) (p : Place) : Prop := ∃ g, squares[p.part]? = some g ∧ p.x < g.w ∧ p.y < g.h

theorem column_of {w x y : Nat} (hx : x < w) : (y * w + x) % w = x := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]

theorem row_of {w x y : Nat} (hx : x < w) : (y * w + x) / w = y := by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem index_same {w x y x' y' : Nat} (hx : x < w) (hx' : x' < w) (h : y * w + x = y' * w + x') : x = x' ∧ y = y' :=
  ⟨by rw [← column_of (y := y) hx, h, column_of hx'], by rw [← row_of (y := y) hx, h, row_of hx']⟩

theorem put_get (g : Squares) (x y x' y' : Nat) (levels : Array Int) :
    (g.put x y levels).get? x' y' = if x' = x ∧ y' = y ∧ x < g.w ∧ y < g.h then some levels else g.get? x' y' := by
  unfold Squares.put Grid.get?
  dsimp only
  by_cases inside : x' < g.w ∧ y' < g.h
  · rw [ite_eq_left inside, ite_eq_left inside]
    by_cases hx : x < g.w
    · rw [ite_eq_left hx, Array.getElem?_setIfInBounds]
      by_cases same : y * g.w + x = y' * g.w + x'
      · obtain ⟨rfl, rfl⟩ := index_same hx inside.1 same
        have room : y * g.w + x < g.values.size := by
          rw [g.size]
          have : (y + 1) * g.w ≤ g.h * g.w := Nat.mul_le_mul_right _ inside.2
          rw [Nat.add_mul] at this
          rw [Nat.mul_comm g.w g.h]
          omega
        simp [room, inside.1, inside.2]
      · rw [ite_eq_right same, ite_eq_right]
        rintro ⟨rfl, rfl, -⟩
        exact same rfl
    · rw [ite_eq_right hx, ite_eq_right (fun h => hx h.2.2.1)]
  · rw [ite_eq_right inside, ite_eq_right inside, ite_eq_right]
    rintro ⟨rfl, rfl, h⟩
    exact inside h

/-- A square of the definition only changes its own cell, and one of the sums. -/
theorem next_parts {sc : Scan} {data : File} {m next : Memory} {p : Place} (h : sc.next data m p = .ok next) :
    ∃ c, sc.square sc.parts[p.part]! data m.before[p.part]! { bit := m.bit, ends := m.ends, k := sc.first, levels := cell m.squares p } = .ok c ∧
      next = { bit := c.bit, ends := c.ends, before := m.before.setIfInBounds p.part c.levels[0]!, squares := m.squares.modify p.part (·.put p.x p.y c.levels) } := by
  unfold Scan.next at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · next c read =>
    simp only [pure, Except.pure, Except.ok.injEq] at h
    exact ⟨c, read, h.symm⟩

open Classical in
theorem modify_cell (squares : Array Squares) (p q : Place) (levels : Array Int) :
    cell (squares.modify p.part (·.put p.x p.y levels)) q = if q = p ∧ Inside squares p then levels else cell squares q := by
  unfold cell Inside
  rw [Array.getElem?_modify]
  obtain ⟨i, x, y⟩ := p
  obtain ⟨i', x', y'⟩ := q
  simp only [Place.mk.injEq]
  by_cases part : i = i'
  · subst part
    cases hg : squares[i]? with
    | none => simp
    | some g =>
      simp only [ite_true, Option.map_some, Option.bind_some, put_get, Option.some.injEq, exists_eq_left', true_and]
      by_cases all : x' = x ∧ y' = y ∧ x < g.w ∧ y < g.h
      · rw [ite_eq_left all, ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right all, ite_eq_right (by omega)]
  · rw [ite_eq_right part, ite_eq_right (fun h => part h.1.1.symm)]

theorem modify_inside (squares : Array Squares) (p q : Place) (levels : Array Int) :
    Inside (squares.modify p.part (·.put p.x p.y levels)) q ↔ Inside squares q := by
  unfold Inside
  rw [Array.getElem?_modify]
  split
  · cases squares[q.part]? with
    | none => simp
    | some g => simp [Squares.put]
  · rfl

theorem fold_cell {sc : Scan} {data : File} {q : Place} : ∀ (blocks : List Place) (m last : Memory), q ∉ blocks →
    blocks.foldlM (sc.next data) m = .ok last → cell last.squares q = cell m.squares q := by
  intro blocks
  induction blocks with
  | nil =>
    intro m last _ read
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at read
    rw [read]
  | cons p blocks ih =>
    intro m last out read
    rw [List.foldlM_cons] at read
    cases block : sc.next data m p with
    | error e => simp [block, bind, Except.bind] at read
    | ok next =>
      simp only [block, bind, Except.bind] at read
      rw [ih next last (fun h => out (by simp [h])) read]
      obtain ⟨c, -, rfl⟩ := next_parts block
      simp only [modify_cell]
      rw [ite_eq_right]
      rintro ⟨rfl, -⟩
      exact out (by simp)

/-- What the definition checks and gives for a segment -/
theorem interval_parts {sc : Scan} {data : File} {blocks : List Place} {squares after : Array Squares} (h : sc.interval data blocks squares = .ok after) :
    ∃ m, blocks.foldlM (sc.next data) { before := squares.map fun _ => 0, squares } = .ok m ∧ m.ends = 0 ∧ (m.bit + 7) / 8 = data.size ∧ m.squares = after := by
  unfold Scan.interval at h
  cases read : blocks.foldlM (sc.next data) { before := squares.map fun _ => 0, squares } with
  | error e => simp [read, bind, Except.bind] at h
  | ok m =>
    refine ⟨m, rfl, ?_⟩
    simp only [read, bind, Except.bind] at h
    by_cases ends : m.ends = 0
    · by_cases all : (m.bit + 7) / 8 = data.size
      · refine ⟨ends, all, ?_⟩
        simp only [rule, ends, all, decide_true, ite_true] at h
        split at h
        · cases h
        · split at h
          · cases h
          · simpa [pure, Except.pure] using h
      · simp [rule, ends, all] at h
    · simp [rule, ends] at h

theorem intervals_cons {sc : Scan} {n : Nat} {data : File} {others : List File} {units : List (List Place)} {squares final : Array Squares}
    (h : sc.intervals n (data :: others) units squares = .ok final) :
    units ≠ [] ∧ ∃ s, sc.interval data (units.take n).flatten squares = .ok s ∧ sc.intervals n others (units.drop n) s = .ok final := by
  unfold Scan.intervals at h
  cases units with
  | nil => simp [rule, bind, Except.bind] at h
  | cons u units =>
    refine ⟨by simp, ?_⟩
    cases one : sc.interval data ((u :: units).take n).flatten squares with
    | error e => simp [rule, one, bind, Except.bind] at h
    | ok s => exact ⟨s, rfl, by simpa [rule, one, bind, Except.bind] using h⟩

theorem intervals_nil {sc : Scan} {n : Nat} {units : List (List Place)} {squares final : Array Squares}
    (h : sc.intervals n [] units squares = .ok final) : units = [] ∧ squares = final := by
  unfold Scan.intervals at h
  cases units with
  | nil => simpa [rule, bind, Except.bind, pure, Except.pure] using h
  | cons u units => simp [rule, bind, Except.bind] at h

theorem intervals_cell {sc : Scan} {n : Nat} {q : Place} : ∀ (segments : List File) (units : List (List Place)) (squares final : Array Squares),
    q ∉ units.flatten → sc.intervals n segments units squares = .ok final → cell final q = cell squares q := by
  intro segments
  induction segments with
  | nil => intro units squares final _ h; rw [(intervals_nil h).2]
  | cons data others ih =>
    intro units squares final out h
    obtain ⟨-, s, one, rest⟩ := intervals_cons h
    obtain ⟨m, read, -, -, same⟩ := interval_parts one
    have parts : units.flatten = (units.take n).flatten ++ (units.drop n).flatten := by rw [← List.flatten_append, List.take_append_drop]
    rw [parts, List.mem_append, not_or] at out
    rw [ih _ _ _ out.2 rest, ← same]
    exact fold_cell _ _ _ out.1 read

/- ---- How far a decoder is ---- -/

/-- A scan with its data, as `State.scan` has them -/
structure Order where
  scan : Scan
  /-- The number of MCUs between two restart markers, or 0 if there are none (DRI) -/
  interval : Nat
  segments : List File
  units : List (List Place)
  /-- What is known about the components before this scan -/
  squares : Array Squares
  /-- How many MCUs are in a row, and how many rows there are -/
  across : Nat
  down : Nat
  /-- For each square of an MCU: which component of the scan it belongs to -/
  kinds : List Nat

/-- How many MCUs a segment has. The last one can have less. -/
def Order.n (o : Order) : Nat := if o.interval = 0 then o.units.length else o.interval

/-- The squares of segment j -/
def Order.now (o : Order) (j : Nat) : List Place := ((o.units.drop (j * o.n)).take o.n).flatten

/-- All squares behind the first l of segment j -/
def Order.rest (o : Order) (j l : Nat) : List Place := (o.units.drop (j * o.n)).flatten.drop l

/-- The first bit of segment j, if all segments are behind each other -/
def Order.base (o : Order) (j : Nat) : Nat := 8 * ((o.segments.take j).map (·.size)).sum

/-- A valid baseline scan -/
structure Order.Right (o : Order) (final : Array Squares) : Prop where
  read : o.scan.intervals o.n o.segments o.units o.squares = .ok final
  band : o.scan.toBand = { first := 0, last := 63, high := 0, low := 0 }
  sequential : o.scan.progressive = false
  bits : o.scan.bits = 8
  codes : ∀ p ∈ o.scan.parts, valid p.dc ∧ valid p.ac
  size : o.squares.size = o.scan.parts.length
  count : o.units.length = o.across * o.down
  some : 0 < o.units.length
  kinds : ∀ u ∈ o.units, u.map (·.part) = o.kinds
  known : ∀ k ∈ o.kinds, k < o.scan.parts.length
  any : o.kinds ≠ []
  once : o.units.flatten.Nodup
  inside : ∀ p ∈ o.units.flatten, Inside o.squares p
  blank : ∀ p ∈ o.units.flatten, cell o.squares p = blank
  small : o.base o.segments.length < 2 ^ 64

/-- What the definition knows after j segments and l squares of the next one -/
structure Stand (o : Order) (j l : Nat) (data : File) (m : Memory) : Prop where
  segment : o.segments[j]? = some data
  read : ∃ squares, o.scan.intervals o.n (o.segments.take j) (o.units.take (j * o.n)) o.squares = .ok squares ∧
    ((o.now j).take l).foldlM (o.scan.next data) { before := squares.map fun _ => 0, squares } = .ok m
  length : l ≤ (o.now j).length
  ends : m.ends = 0
  size : m.squares.size = o.scan.parts.length ∧ m.before.size = o.scan.parts.length
  fits : ∀ i, i < o.scan.parts.length → (sequential []).fits m.before[i]!
  inside : ∀ p ∈ o.rest j l, Inside m.squares p
  blank : ∀ p ∈ o.rest j l, cell m.squares p = Jpeg.blank

theorem Order.Right.positive {o : Order} {final : Array Squares} (right : o.Right final) : 0 < o.n := by
  have := right.some
  unfold Order.n
  split <;> omega

/-- The segments up to one of them, and those behind it, on their own -/
theorem intervals_split {sc : Scan} {n : Nat} (positive : 0 < n) : ∀ (front back : List File) (units : List (List Place)) (squares final : Array Squares),
    sc.intervals n (front ++ back) units squares = .ok final →
      ∃ s, sc.intervals n front (units.take (front.length * n)) squares = .ok s ∧ sc.intervals n back (units.drop (front.length * n)) s = .ok final := by
  intro front
  induction front with
  | nil => intro back units squares final h; exact ⟨squares, by simp [Scan.intervals, rule, bind, Except.bind, pure, Except.pure], by simpa using h⟩
  | cons data front ih =>
    intro back units squares final h
    rw [List.cons_append] at h
    obtain ⟨some, one, first, others⟩ := intervals_cons h
    obtain ⟨s, left, right⟩ := ih back (units.drop n) one final others
    have length : (data :: front).length * n = n + front.length * n := by rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]
    refine ⟨s, ?_, by rw [length, ← List.drop_drop]; exact right⟩
    have more : (units.take ((data :: front).length * n)).isEmpty = false := by
      rw [length]
      cases units with
      | nil => exact absurd rfl some
      | cons u units => rw [show n + front.length * n = (n - 1 + front.length * n) + 1 by omega]; rfl
    unfold Scan.intervals
    have start : (units.take ((data :: front).length * n)).take n = units.take n := by rw [length, List.take_take, Nat.min_eq_left (by omega)]
    have rest : (units.take ((data :: front).length * n)).drop n = (units.drop n).take (front.length * n) := by
      rw [length, List.drop_take, Nat.add_sub_cancel_left]
    simp only [more, start, rest, rule, first, left, bind, Except.bind, Bool.not_false, ↓reduceIte]

section
variable {o : Order} {final : Array Squares} {j l : Nat} {data : File} {m : Memory}

/-- The segment in which a decoder is, as a whole -/
theorem segment_whole (right : o.Right final) (segment : o.segments[j]? = some data) :
    ∃ squares s last, o.scan.intervals o.n (o.segments.take j) (o.units.take (j * o.n)) o.squares = .ok squares ∧
      (o.now j).foldlM (o.scan.next data) { before := squares.map fun _ => 0, squares } = .ok last ∧ last.ends = 0 ∧
      (last.bit + 7) / 8 = data.size ∧ last.squares = s ∧ o.units.drop (j * o.n) ≠ [] ∧
      o.scan.intervals o.n (o.segments.drop (j + 1)) (o.units.drop ((j + 1) * o.n)) s = .ok final := by
  have lt : j < o.segments.length := (List.getElem?_eq_some_iff.mp segment).1
  have parts : o.segments = o.segments.take j ++ data :: o.segments.drop (j + 1) := by
    have := (List.getElem?_eq_some_iff.mp segment).2
    rw [← this, ← List.drop_eq_getElem_cons lt, List.take_append_drop]
  have read := right.read
  rw [parts] at read
  obtain ⟨squares, front, back⟩ := intervals_split right.positive _ _ _ _ _ read
  rw [List.length_take, Nat.min_eq_left (by omega)] at front back
  obtain ⟨some, s, one, others⟩ := intervals_cons back
  obtain ⟨last, all, ends, bit, same⟩ := interval_parts one
  refine ⟨squares, s, last, front, all, ends, bit, same, some, ?_⟩
  rw [List.drop_drop, show j * o.n + o.n = (j + 1) * o.n by rw [Nat.add_mul, Nat.one_mul]] at others
  exact others

theorem rest_eq (o : Order) (j : Nat) : o.rest j 0 = o.now j ++ o.rest (j + 1) 0 := by
  unfold Order.rest Order.now
  rw [List.drop_zero, List.drop_zero, Nat.add_mul, Nat.one_mul, ← List.drop_drop, ← List.flatten_append, List.take_append_drop]

theorem rest_drop (o : Order) (j l : Nat) : o.rest j l = (o.rest j 0).drop l := by unfold Order.rest; rw [List.drop_zero]

theorem rest_next (o : Order) (j : Nat) : o.rest j (o.now j).length = o.rest (j + 1) 0 := by
  rw [rest_drop, rest_eq, List.drop_left]

theorem rest_cons {p : Place} (at_l : (o.now j)[l]? = some p) : o.rest j l = p :: o.rest j (l + 1) := by
  obtain ⟨lt, same⟩ := List.getElem?_eq_some_iff.mp at_l
  have longer : l < (o.rest j 0).length := by rw [rest_eq, List.length_append]; omega
  rw [rest_drop o j l, rest_drop o j (l + 1), List.drop_eq_getElem_cons longer]
  congr 1
  rw [← same]
  exact (List.getElem_of_eq (rest_eq o j) longer).trans (List.getElem_append_left lt)

theorem rest_sublist (o : Order) (j l : Nat) : (o.rest j l).Sublist o.units.flatten := by
  have parts : o.units.flatten = (o.units.take (j * o.n)).flatten ++ (o.units.drop (j * o.n)).flatten := by rw [← List.flatten_append, List.take_append_drop]
  rw [parts]
  exact (List.drop_sublist _ _).trans (List.sublist_append_right _ _)

/-- Behind the header of the scan: bit 0, sums that are 0, and no square -/
theorem stand_start (right : o.Right final) : ∃ data, Stand o 0 0 data { before := o.squares.map fun _ => 0, squares := o.squares } := by
  have some : o.segments ≠ [] := by
    intro none
    have read := right.read
    rw [none] at read
    have := (intervals_nil read).1
    have := right.some
    simp_all
  obtain ⟨data, others, eq⟩ := List.exists_cons_of_ne_nil some
  refine ⟨data, by simp [eq], ⟨o.squares, by simp [Scan.intervals, rule, bind, Except.bind, pure, Except.pure], by simp [pure, Except.pure]⟩, Nat.zero_le _, rfl,
    ⟨right.size, by simp [right.size]⟩, ?_, ?_, ?_⟩
  · intro i lt
    have : (o.squares.map fun _ => (0 : Int))[i]! = 0 := by simp [right.size, lt]
    simp only [this]
    rfl
  · exact fun p h => right.inside p ((rest_sublist o 0 0).subset h)
  · exact fun p h => right.blank p ((rest_sublist o 0 0).subset h)

/-- What a square of the definition gives, in the words of the program for one square -/
structure Gives (o : Order) (data : File) (m next : Memory) (p : Place) : Prop where
  complete : (after o.scan.parts[p.part]!.dc o.scan.parts[p.part]!.ac data 0 m.bit 63).status = .complete
  bit : next.bit = (after o.scan.parts[p.part]!.dc o.scan.parts[p.part]!.ac data 0 m.bit 63).bit
  sum : next.before[p.part]! = m.before[p.part]! + (after o.scan.parts[p.part]!.dc o.scan.parts[p.part]!.ac data 0 m.bit 63).levels 0
  others : ∀ i, i ≠ p.part → next.before[i]! = m.before[i]!
  first : (cell next.squares p)[0]? = some next.before[p.part]!
  levels : ∀ i, 0 < i → i < 64 → (cell next.squares p)[i]? = some ((after o.scan.parts[p.part]!.dc o.scan.parts[p.part]!.ac data 0 m.bit 63).levels i)
  cells : ∀ q, q ≠ p → cell next.squares q = cell m.squares q

/-- The next square: the definition never stops at it. -/
theorem stand_next (right : o.Right final) (stand : Stand o j l data m) {p : Place} (at_l : (o.now j)[l]? = some p) :
    ∃ next, Stand o j (l + 1) data next ∧ Gives o data m next p := by
  obtain ⟨squares, s, last, front, all, -⟩ := segment_whole right stand.segment
  obtain ⟨squares', front', read⟩ := stand.read
  rw [front, Except.ok.injEq] at front'
  subst front'
  obtain ⟨lt, same⟩ := List.getElem?_eq_some_iff.mp at_l
  rw [← List.take_append_drop l (o.now j), List.foldlM_append, List.drop_eq_getElem_cons lt, same] at all
  simp only [read, bind, Except.bind] at all
  rw [List.foldlM_cons] at all
  cases block : o.scan.next data m p with
  | error e => simp [block, bind, Except.bind] at all
  | ok next =>
    have rest := rest_cons at_l
    have member : p ∈ o.rest j l := by rw [rest]; simp
    have flat := (rest_sublist o j l).subset member
    have known : p.part < o.scan.parts.length := by
      obtain ⟨u, hu, hp⟩ := List.mem_flatten.mp flat
      exact right.known _ (by rw [← right.kinds u hu]; exact List.mem_map_of_mem hp)
    have part : o.scan.parts[p.part]! ∈ o.scan.parts := by simp [known]
    obtain ⟨c, square, changed⟩ := next_parts block
    have new_bit : next.bit = c.bit := by rw [changed]
    have new_ends : next.ends = c.ends := by rw [changed]
    have new_sums : next.before = m.before.setIfInBounds p.part c.levels[0]! := by rw [changed]
    have new_squares : next.squares = m.squares.modify p.part (·.put p.x p.y c.levels) := by rw [changed]
    clear changed
    have first : o.scan.first = 0 := by rw [right.band]
    rw [Places.square_alone right.band right.sequential right.bits] at square
    rw [stand.blank p member, stand.ends, first] at square
    obtain ⟨complete, bit, levels, fits⟩ := Places.squares _ _ _ _ _ (right.codes _ part).1 (right.codes _ part).2 (stand.fits _ known) square
    have ends := Places.square_ends (by rfl) square
    have raised := (Places.after_raise o.scan.parts[p.part]!.dc o.scan.parts[p.part]!.ac data m.before[p.part]! m.bit 63).1
    rw [raised] at complete bit levels fits
    simp only [Places.State.raise] at complete bit
    have zero : c.levels[0]! = m.before[p.part]! + (after o.scan.parts[p.part]!.dc o.scan.parts[p.part]!.ac data 0 m.bit 63).levels 0 := by
      rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, levels 0 (by omega)]
      simp [Places.State.raise]
    have sum : next.before[p.part]! = c.levels[0]! := by rw [new_sums]; simp [stand.size.2, known]
    have others : ∀ i, i ≠ p.part → next.before[i]! = m.before[i]! := by
      intro i other
      rw [new_sums]
      simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Ne.symm other]
    have mine : cell next.squares p = c.levels := by
      rw [new_squares, modify_cell, ite_eq_left ⟨rfl, stand.inside p member⟩]
    have cells : ∀ q, q ≠ p → cell next.squares q = cell m.squares q := by
      intro q other
      rw [new_squares, modify_cell, ite_eq_right (fun h => other h.1)]
    have once : (o.rest j l).Nodup := right.once.sublist (rest_sublist o j l)
    rw [rest, List.nodup_cons] at once
    refine ⟨next, ?_, ?_⟩
    · constructor
      case segment => exact stand.segment
      case read =>
        refine ⟨squares, front, ?_⟩
        rw [List.take_add_one, at_l, Option.toList_some, List.foldlM_append, read]
        show ([p].foldlM (o.scan.next data) m) = _
        rw [List.foldlM_cons, block]
        rfl
      case length => exact lt
      case ends => rw [new_ends]; exact ends
      case size => rw [new_squares, new_sums, Array.size_modify, Array.size_setIfInBounds]; exact stand.size
      case fits =>
        intro i inside
        by_cases mine : i = p.part
        · subst mine
          have : next.before[p.part]! = ((after o.scan.parts[p.part]!.dc o.scan.parts[p.part]!.ac data 0 m.bit 63).raise m.before[p.part]!).levels 0 := by
            rw [sum, zero]; simp [Places.State.raise]
          rw [this]
          exact fits
        · rw [others i mine]
          exact stand.fits i inside
      case inside =>
        intro q hq
        rw [new_squares, modify_inside]
        exact stand.inside q (by rw [rest]; simp [hq])
      case blank =>
        intro q hq
        rw [cells q (fun h => once.1 (h ▸ hq))]
        exact stand.blank q (by rw [rest]; simp [hq])
    · constructor
      case complete => exact complete
      case bit => rw [new_bit]; exact bit.symm
      case sum => rw [sum, zero]
      case others => exact others
      case first =>
        rw [mine, sum, levels 0 (by omega), zero]
        simp [Places.State.raise]
      case levels =>
        intro i pos small
        rw [mine, levels i small]
        simp [Places.State.raise, Nat.ne_of_gt pos]
      case cells => exact cells
end

end Kotsubu.Spec.Jpeg.WalkFollowed
