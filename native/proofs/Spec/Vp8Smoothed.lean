import Spec.Vp8Filter

/-! # Smoothing while the macroblocks are read

The definition draws the whole frame, and then it smooths one macroblock after the other (15.1).
Our reader puts a macroblock into the picture and smooths it at once, before the next one is there.
That is the same: the filter for a macroblock only looks at samples of this one, and of its
neighbours above and on the left, and it only changes these. All of them are there already, and
nothing is put over them afterwards. -/

namespace Kotsubu.Spec.Vp8.Smoothed

/-- Put the samples of a macroblock into the picture. It has n × n of them, from (x, y) on. -/
def put (samples : Nat → Nat → Nat) (n x y : Nat) (plane : Samples) : Samples :=
  .make plane.w plane.h fun column row => if x ≤ column ∧ column < x + n ∧ y ≤ row ∧ row < y + n then samples column row else plane.at column row

/-- What our reader does with a plane: whatever was there before, each macroblock is put there and smoothed. -/
def together (simple : Bool) (sharpness n w : Nat) (mbs : Array Filtered) (samples : Nat → Nat → Nat) (start : Samples) : Samples :=
  mbs.zipIdx.foldl (init := start) fun plane (mb, i) =>
    filterMacroblock simple sharpness n (n * (i % w)) (n * (i / w)) mb (put samples n (n * (i % w)) (n * (i / w)) plane)

/-- The result is the one of the definition, for any samples and any settings of the filter. -/
def SmoothedTogether : Prop :=
  ∀ (simple : Bool) (sharpness n w h : Nat) (mbs : Array Filtered) (start plane : Samples),
    n = 8 ∨ n = 16 → mbs.size = w * h → plane.w = n * w → plane.h = n * h → start.w = n * w → start.h = n * h →
    ∀ x y, x < n * w → y < n * h →
      (together simple sharpness n w mbs plane.at start).at x y = (filterPlane simple sharpness n w mbs plane).at x y

/- ---- Planes ---- -/

theorem index_less {w h x y : Nat} (hx : x < w) (hy : y < h) : y * w + x < w * h := by
  have := Nat.mul_le_mul_right w (show y + 1 ≤ h by omega)
  rw [Nat.add_mul] at this
  rw [Nat.mul_comm w h]
  omega

theorem index_same {w x y c r : Nat} (hx : x < w) (hc : c < w) : (r * w + c = y * w + x) ↔ (c = x ∧ r = y) := by
  constructor
  · intro h
    have a := congrArg (· % w) h
    have b := congrArg (· / w) h
    simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hc] at a
    have pos : 0 < w := by omega
    rw [Nat.mul_comm r, Nat.mul_comm y, Nat.mul_add_div pos, Nat.mul_add_div pos, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hc] at b
    exact ⟨a, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem at_make {α : Type} [Inhabited α] {w h : Nat} (f : Nat → Nat → α) {x y : Nat} (hx : x < w) (hy : y < h) : (Grid.make w h f).at x y = f x y := by
  have pos : 0 < w := by omega
  have a : (y * w + x) % w = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  have b : (y * w + x) / w = y := by rw [Nat.mul_comm, Nat.mul_add_div pos, Nat.div_eq_of_lt hx, Nat.add_zero]
  simp [Grid.at, Grid.get?, Grid.make, hx, hy, index_less hx hy, a, b]

theorem at_set (p : Samples) (v : Nat) {x y c r : Nat} (hx : x < p.w) (hc : c < p.w) (hr : r < p.h) :
    (p.set x y v).at c r = if c = x ∧ r = y then v else p.at c r := by
  have less : r * p.w + c < p.values.size := by rw [p.size]; exact index_less hc hr
  simp only [Grid.at, Grid.get?, Samples.set, hc, hr, and_self, ite_true, Array.getElem?_setIfInBounds]
  by_cases same : c = x ∧ r = y
  · obtain ⟨rfl, rfl⟩ := same
    simp [less]
  · have other : ¬(y * p.w + x = r * p.w + c) := fun e => same ((index_same hx hc).mp e.symm)
    simp [same, other]

/- ---- Steps that stay in a part of the picture ---- -/

/-- Both planes have the same samples there. -/
def Agree (A : Nat → Nat → Prop) (p q : Samples) : Prop := ∀ x y, x < p.w → y < p.h → A x y → p.at x y = q.at x y

/-- In planes of this size, this step only looks at samples of A, and only changes these. -/
structure Local (w h : Nat) (A : Nat → Nat → Prop) (f : Samples → Samples) : Prop where
  size : ∀ p, p.w = w → p.h = h → (f p).w = w ∧ (f p).h = h
  same : ∀ p q, p.w = w → p.h = h → q.w = w → q.h = h → Agree A p q → Agree A (f p) (f q)
  others : ∀ p, p.w = w → p.h = h → ∀ x y, x < w → y < h → ¬A x y → (f p).at x y = p.at x y

theorem Local.then {w h : Nat} {A : Nat → Nat → Prop} {f g : Samples → Samples} (a : Local w h A f) (b : Local w h A g) : Local w h A fun p => g (f p) where
  size p hw hh := let s := a.size p hw hh; b.size _ s.1 s.2
  same p q hw hh hw' hh' e :=
    let s := a.size p hw hh
    let t := a.size q hw' hh'
    b.same _ _ s.1 s.2 t.1 t.2 (a.same p q hw hh hw' hh' e)
  others p hw hh x y hx hy no := by
    have s := a.size p hw hh
    rw [b.others _ s.1 s.2 x y hx hy no, a.others p hw hh x y hx hy no]

theorem Local.none {w h : Nat} {A : Nat → Nat → Prop} : Local w h A fun p => p :=
  ⟨fun _ a b => ⟨a, b⟩, fun _ _ _ _ _ _ e => e, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem Local.all {w h : Nat} {A : Nat → Nat → Prop} (f : α → Samples → Samples) (l : List α) (each : ∀ i ∈ l, Local w h A (f i)) :
    Local w h A fun p => l.foldl (fun p i => f i p) p := by
  induction l with
  | nil => exact .none
  | cons i l ih => exact (each i (by simp)).then (ih fun j hj => each j (by simp [hj]))

/-- The new samples of one segment of an edge, one after the other, whatever they are -/
theorem set_all {w h : Nat} {A : Nat → Nat → Prop} (column row : Nat → Nat) (l : List Nat) (inside : ∀ k ∈ l, column k < w ∧ row k < h ∧ A (column k) (row k)) :
    ∀ (values values' : Nat → Nat), (∀ k ∈ l, values k = values' k) → ∀ p q : Samples, p.w = w → p.h = h → q.w = w → q.h = h → Agree A p q →
      let f := l.foldl (fun p k => p.set (column k) (row k) (values k)) p
      let g := l.foldl (fun p k => p.set (column k) (row k) (values' k)) q
      (f.w = w ∧ f.h = h) ∧ Agree A f g ∧ ∀ x y, x < w → y < h → ¬A x y → f.at x y = p.at x y := by
  induction l with
  | nil => intro _ _ _ p q a b _ _ e; exact ⟨⟨a, b⟩, e, fun _ _ _ _ _ => rfl⟩
  | cons k l ih =>
    intro values values' same p q a b a' b' e
    obtain ⟨hc, hr, there⟩ := inside k (by simp)
    have one := ih (fun j hj => inside j (by simp [hj])) values values' (fun j hj => same j (by simp [hj])) (p.set (column k) (row k) (values k)) (q.set (column k) (row k) (values' k)) a b a' b' (by
      intro x y hx hy inA
      have hx : x < p.w := hx
      have hy : y < p.h := hy
      rw [at_set p _ (by omega) hx hy, at_set q _ (by omega) (by omega) (by omega), same k (by simp), e x y hx hy inA])
    refine ⟨one.1, one.2.1, fun x y hx hy no => ?_⟩
    have := one.2.2 x y hx hy no
    simp only [List.foldl_cons]
    rw [this, at_set p _ (by omega) (by omega) (by omega), if_neg]
    rintro ⟨rfl, rfl⟩
    exact no there

theorem edge_local {w h : Nat} {A : Nat → Nat → Prop} (filter : Segment → Segment) (vertical : Bool) (x y n : Nat)
    (inside : ∀ i k, i < n → k < 8 → let c := if vertical then x + k - 4 else x + i; let r := if vertical then y + i else y + k - 4; c < w ∧ r < h ∧ A c r) :
    Local w h A (filterEdge filter vertical x y n) := by
  unfold filterEdge
  refine Local.all (fun i plane => _) _ fun i hi => ?_
  have hi : i < n := by simpa using hi
  let column (k : Nat) := if vertical then x + k - 4 else x + i
  let row (k : Nat) := if vertical then y + i else y + k - 4
  let new (p : Samples) (k : Nat) : Nat :=
    let old (k : Nat) := p.at (column k) (row k)
    let s := filter ⟨old 0, old 1, old 2, old 3, old 4, old 5, old 6, old 7⟩
    [s.p3, s.p2, s.p1, s.p0, s.q0, s.q1, s.q2, s.q3][k]!
  have places : ∀ k ∈ List.range 8, column k < w ∧ row k < h ∧ A (column k) (row k) := fun k hk => inside i k hi (by simpa using hk)
  show Local w h A fun p => (List.range 8).foldl (fun q k => q.set (column k) (row k) (new p k)) p
  have equal (p q : Samples) (a : p.w = w) (b : p.h = h) (e : Agree A p q) : ∀ k ∈ List.range 8, new p k = new q k := by
    have old : ∀ k, k < 8 → p.at (column k) (row k) = q.at (column k) (row k) := fun k hk =>
      let ⟨c, r, there⟩ := places k (by simpa using hk)
      e _ _ (by omega) (by omega) there
    intro k _
    simp only [new, old 0 (by decide), old 1 (by decide), old 2 (by decide), old 3 (by decide), old 4 (by decide), old 5 (by decide), old 6 (by decide), old 7 (by decide)]
  exact ⟨fun p a b => (set_all column row _ places (new p) (new p) (fun _ _ => rfl) p p a b a b fun _ _ _ _ _ => rfl).1,
    fun p q a b a' b' e => (set_all column row _ places (new p) (new q) (equal p q a b e) p q a b a' b' e).2.1,
    fun p a b => (set_all column row _ places (new p) (new p) (fun _ _ => rfl) p p a b a b fun _ _ _ _ _ => rfl).2.2⟩

/- ---- Macroblocks ---- -/

/-- The samples of the first macroblocks -/
def first (n w count : Nat) (x y : Nat) : Prop := y / n * w + x / n < count

theorem square_of {n x : Nat} (i : Nat) (hn : 0 < n) : (n * i ≤ x ∧ x < n * i + n) ↔ x / n = i := by
  constructor
  · intro ⟨a, b⟩
    rw [Nat.div_eq_iff hn]
    rw [Nat.mul_comm] at a b
    omega
  · rintro rfl
    have := Nat.div_add_mod x n
    have := Nat.mod_lt x hn
    omega

/-- The filter for a macroblock stays in its own samples and those in front of it, and doesn't look at more than four rows above it. -/
theorem macroblock_from {n w h : Nat} (hn : n = 8 ∨ n = 16) (simple : Bool) (sharpness column row low : Nat) (hc : column < w) (hr : row < h)
    (rows : if row = 0 then low = 0 else low + 4 ≤ n * row) (mb : Filtered) :
    Local (n * w) (n * h) (fun x y => first n w (row * w + column + 1) x y ∧ low ≤ y) (filterMacroblock simple sharpness n (n * column) (n * row) mb) := by
  have pos : 0 < n := by omega
  have right : n * column + n ≤ n * w := by have := Nat.mul_le_mul_left n (show column + 1 ≤ w by omega); rwa [Nat.mul_add, Nat.mul_one] at this
  have below : n * row + n ≤ n * h := by have := Nat.mul_le_mul_left n (show row + 1 ≤ h by omega); rwa [Nat.mul_add, Nat.mul_one] at this
  -- Every sample up to the last one of this macroblock belongs to these.
  have there (x y : Nat) (hx : x < n * column + n) (hy : y < n * row + n) (hl : n * row ≤ y + 4) : x < n * w ∧ y < n * h ∧ first n w (row * w + column + 1) x y ∧ low ≤ y := by
    refine ⟨by omega, by omega, ?_, by
      by_cases z : row = 0
      · rw [if_pos z] at rows; omega
      · rw [if_neg z] at rows; omega⟩
    have a : x / n < column + 1 := by rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]; rw [Nat.mul_add]; omega
    have b : y / n < row + 1 := by rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]; rw [Nat.mul_add]; omega
    unfold first
    have := Nat.mul_le_mul_right w (show y / n ≤ row by omega)
    omega
  have vertical (f : Segment → Segment) (k : Nat) (hk : k < n) (four : k % 4 = 0) (inner : 0 < k ∨ 0 < column) :
      Local (n * w) (n * h) (fun x y => first n w (row * w + column + 1) x y ∧ low ≤ y) (filterEdge f true (n * column + k) (n * row) n) :=
    edge_local f true _ _ n fun i j hi hj => there _ _ (by simp only [ite_true]; omega) (by simp only [ite_true]; omega) (by simp only [ite_true]; omega)
  have horizontal (f : Segment → Segment) (k : Nat) (hk : k < n) (four : k % 4 = 0) (inner : 0 < k ∨ 0 < row) :
      Local (n * w) (n * h) (fun x y => first n w (row * w + column + 1) x y ∧ low ≤ y) (filterEdge f false (n * column) (n * row + k) n) :=
    edge_local f false _ _ n fun i j hi hj => there _ _ (by simp only [Bool.false_eq_true, ite_false]; omega) (by simp only [Bool.false_eq_true, ite_false]; omega) (by simp only [Bool.false_eq_true, ite_false]; omega)
  have places : ∀ k ∈ (if mb.inner then (List.range (n / 4 - 1)).map fun k => 4 * (k + 1) else []), 0 < k ∧ k < n ∧ k % 4 = 0 := by
    intro k hk
    split at hk
    · simp only [List.mem_map, List.mem_range] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      omega
    · simp at hk
  unfold filterMacroblock
  simp only
  split
  · exact .none
  · refine Local.then (Local.then (Local.then (f := fun plane => if n * column > 0 then _ else plane) ?_ (Local.all _ _ fun k hk => ?_)) (g := fun plane => if n * row > 0 then _ else plane) ?_) (Local.all _ _ fun k hk => ?_)
    · split
      · next more => exact vertical _ 0 pos rfl (.inr (Nat.pos_of_mul_pos_left more))
      · exact .none
    · obtain ⟨a, b, c⟩ := places k hk
      exact vertical _ k b c (.inl a)
    · split
      · next more => exact horizontal _ 0 pos rfl (.inr (Nat.pos_of_mul_pos_left more))
      · exact .none
    · obtain ⟨a, b, c⟩ := places k hk
      exact horizontal _ k b c (.inl a)

theorem macroblock_local {n w h : Nat} (hn : n = 8 ∨ n = 16) (simple : Bool) (sharpness column row : Nat) (hc : column < w) (hr : row < h) (mb : Filtered) :
    Local (n * w) (n * h) (first n w (row * w + column + 1)) (filterMacroblock simple sharpness n (n * column) (n * row) mb) := by
  have := macroblock_from (h := h) hn simple sharpness column row 0 hc hr (by
    split
    · rfl
    · next some => have := Nat.mul_le_mul_left n (show 1 ≤ row by omega); omega) mb
  simpa using this

theorem steps {n w h : Nat} (hn : n = 8 ∨ n = 16) (simple : Bool) (sharpness : Nat) (samples : Nat → Nat → Nat) (l : List Filtered) :
    ∀ (k : Nat) (p q : Samples), k + l.length ≤ w * h → p.w = n * w → p.h = n * h → q.w = n * w → q.h = n * h → Agree (first n w k) p q →
      (∀ x y, x < n * w → y < n * h → ¬first n w k x y → q.at x y = samples x y) →
      let f := (l.zipIdx k).foldl (fun plane (mb, i) => filterMacroblock simple sharpness n (n * (i % w)) (n * (i / w)) mb (put samples n (n * (i % w)) (n * (i / w)) plane)) p
      (f.w = n * w ∧ f.h = n * h) ∧ Agree (first n w (k + l.length)) f
        ((l.zipIdx k).foldl (fun plane (mb, i) => filterMacroblock simple sharpness n (n * (i % w)) (n * (i / w)) mb plane) q) := by
  have pos : 0 < n := by omega
  induction l with
  | nil => intro k p q _ a b _ _ e _; exact ⟨⟨a, b⟩, by simpa using e⟩
  | cons mb l ih =>
    intro k p q some a b a' b' e rest
    simp only [List.length_cons] at some
    have less : k < w * h := by omega
    have wide : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at less
    have hc : k % w < w := Nat.mod_lt k wide
    have hr : k / w < h := by rw [Nat.div_lt_iff_lt_mul wide, Nat.mul_comm]; exact less
    have number : k / w * w + k % w = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod k w
    have step := macroblock_local hn simple sharpness (k % w) (k / w) hc hr mb
    rw [number] at step
    simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
    have there : Agree (first n w (k + 1)) (put samples n (n * (k % w)) (n * (k / w)) p) q := by
      intro x y hx hy inside
      have hx : x < p.w := hx
      have hy : y < p.h := hy
      unfold put
      rw [at_make _ hx hy]
      have column : x / n < w := by rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]; omega
      split
      · next square =>
        have c := (square_of (k % w) pos).mp ⟨square.1, square.2.1⟩
        have r := (square_of (k / w) pos).mp ⟨square.2.2.1, square.2.2.2⟩
        refine (rest x y (by omega) (by omega) ?_).symm
        unfold first
        rw [c, r, number]
        omega
      · next other =>
        refine e x y hx hy ?_
        unfold first at inside ⊢
        by_cases last : y / n * w + x / n = k
        · refine absurd ?_ other
          have same := (index_same (r := y / n) (c := x / n) (y := k / w) hc column).mp (by rw [number]; exact last)
          have c := (square_of (k % w) pos).mpr same.1
          have r := (square_of (k / w) pos).mpr same.2
          exact ⟨c.1, c.2, r.1, r.2⟩
        · omega
    have sizes := step.size (put samples n (n * (k % w)) (n * (k / w)) p) a b
    have sizes' := step.size q a' b'
    have next := ih (k + 1) _ _ (by omega) sizes.1 sizes.2 sizes'.1 sizes'.2 (step.same _ _ a b a' b' there) (by
      intro x y hx hy no
      rw [step.others q a' b' x y hx hy no]
      exact rest x y hx hy fun before => no (by unfold first at before ⊢; omega))
    rwa [show k + 1 + l.length = k + (l.length + 1) by omega] at next

theorem smoothed_together : SmoothedTogether := by
  intro simple sharpness n w h mbs start plane hn count a b a' b' x y hx hy
  have pos : 0 < n := by omega
  have all := steps (h := h) hn simple sharpness plane.at mbs.toList 0 start plane (by simp [count]) a' b' a b (by intro x y _ _ no; simp [first] at no) (by intro x y _ _ _; rfl)
  unfold together filterPlane
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_zipIdx]
  refine all.2 x y (by rw [all.1.1]; exact hx) (by rw [all.1.2]; exact hy) ?_
  · have column : x / n < w := by rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]; exact hx
    have row : y / n < h := by rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]; exact hy
    unfold first
    simp only [Array.length_toList, Nat.zero_add, count]
    exact index_less column row

/-- info: 'Kotsubu.Spec.Vp8.Smoothed.smoothed_together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms smoothed_together

end Kotsubu.Spec.Vp8.Smoothed
