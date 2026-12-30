import Spec.JpegLaneCovered

/-! # Differences in one row of the parallel reader

The single-block path leaves the new predictor in the row. For a
component with more blocks, add_up leaves it in the list of differences
and store_part copies it. On the vector path it is the last halfword
for this component, including the lower row for four brightness blocks.

Only a relation between consecutive stores of the same component is
needed. This also handles a scalar tail after any number of vector
groups. The other components between two such stores are irrelevant. -/

namespace Kotsubu.Spec.Jpeg.WalkFollowed.Parallel

open TablesSame
open Broken (Scanned)

namespace Row

/-- Search the earlier stores in reverse order. An index names a block
    of the list, including those outside the visible rectangle. -/
def last (component : Nat → Nat) (entry value : Nat → Int) (channel : Nat) :
    List Block → Int
  | [] => entry channel
  | b :: bs => if component b.kind = channel then value bs.length
               else last component entry value channel bs

def prior (component : Nat → Nat) (entry value : Nat → Int) (channel : Nat) (bs : List Block) : Int :=
  last component entry value channel bs.reverse

variable {component : Nat → Nat} {entry value exit : Nat → Int} {channel : Nat}
  {bs cs earlier later : List Block} {b : Block}

theorem snoc :
    prior component entry value channel (earlier ++ [b]) =
      if component b.kind = channel then value earlier.length
      else prior component entry value channel earlier := by
  simp only [prior, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, last, List.length_reverse]

/-- The predecessor can be in the same MCU or the preceding one. The
    index of the other component is never used as a predictor. -/
theorem previous (same : component b.kind = channel)
    (apart : ∀ a ∈ later, component a.kind ≠ channel) :
    prior component entry value channel (earlier ++ b :: later) = value earlier.length := by
  suffices skip : ∀ tail : List Block, (∀ a ∈ tail, component a.kind ≠ channel) →
      ∀ rest, last component entry value channel (tail ++ rest) = last component entry value channel rest by
    unfold prior
    rw [List.reverse_append, List.reverse_cons, List.append_assoc,
        skip later.reverse (by simpa using apart), List.singleton_append, last, ite_eq_left same, List.length_reverse]
  intro tail
  induction tail with
  | nil => intros; rfl
  | cons a tail ih =>
    intro all rest
    rw [List.cons_append, last, ite_eq_right (all a (by simp))]
    exact ih (fun c h => all c (by simp [h])) rest

/-- The local equality at each store. A group may be empty. -/
def Adds (component : Nat → Nat) (entry value : Nat → Int) (bs : List Block) : Prop :=
  ∀ before b after, bs = before ++ b :: after →
    value before.length = signedLevel (prior component entry value (component b.kind) before + b.change)

theorem Adds.front (s : Adds component entry value (bs ++ cs)) : Adds component entry value bs := by
  intro before b after split
  exact s before b (after ++ cs) (by rw [split, List.append_assoc, List.cons_append])

theorem Adds.total (s : Adds component entry value bs) (channel : Nat) :
    prior component entry value channel bs % 65536 =
      bs.foldl (Block.add component channel) (entry channel % 65536) := by
  suffices step : ∀ rev : List Block, Adds component entry value rev.reverse →
      prior component entry value channel rev.reverse % 65536 =
        rev.reverse.foldl (Block.add component channel) (entry channel % 65536) by
    simpa using step bs.reverse (by simpa using s)
  intro rev
  induction rev with
  | nil => intro; rfl
  | cons b rev ih =>
    rw [List.reverse_cons]
    intro all
    have prev := ih all.front
    rw [snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, ← prev, Block.add]
    by_cases eq : component b.kind = channel
    · rw [ite_eq_left eq, ite_eq_left eq.symm, all _ b [] rfl, eq]
      unfold signedLevel
      omega
    · rw [ite_eq_right eq, ite_eq_right (Ne.symm eq)]

/-- The low word handed to the next group is the last level of this
    component, or the original word if this component had no block. -/
def Carries (component : Nat → Nat) (entry value exit : Nat → Int) (bs : List Block) : Prop :=
  ∀ c, exit c % 65536 = prior component entry value c bs % 65536

theorem restart (first : Adds component entry value bs)
    (kept : Carries component entry value exit bs)
    {tail : Nat → Int} (second : Adds component exit tail cs) (channel : Nat) :
    prior component exit tail channel cs % 65536 =
      (bs ++ cs).foldl (Block.add component channel) (entry channel % 65536) := by
  rw [second.total, kept, first.total, List.foldl_append]

private theorem cut (split : bs ++ cs = earlier ++ b :: later) :
    (∃ rest, bs = earlier ++ b :: rest) ∨
    (∃ front, earlier = bs ++ front ∧ cs = front ++ b :: later) := by
  induction bs generalizing earlier with
  | nil => exact .inr ⟨earlier, rfl, split⟩
  | cons a bs ih =>
    cases earlier with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at split
      exact .inl ⟨bs, by rw [split.1]; rfl⟩
    | cons c earlier =>
      simp only [List.cons_append, List.cons.injEq] at split
      rcases ih split.2 with ⟨rest, here⟩ | ⟨front, there, found⟩
      · exact .inl ⟨rest, by rw [split.1, here]; rfl⟩
      · exact .inr ⟨front, by rw [split.1, there]; rfl, found⟩

theorem seam (kept : Carries component entry value exit bs) (channel : Nat) :
    prior component exit (fun i => value (bs.length + i)) channel cs % 65536 =
      prior component entry value channel (bs ++ cs) % 65536 := by
  unfold prior
  rw [List.reverse_append]
  generalize cs.reverse = rev
  induction rev with
  | nil => exact kept channel
  | cons a rev ih =>
    rw [List.cons_append, last, last, List.length_append, List.length_reverse, Nat.add_comm rev.length]
    split
    · rfl
    · exact ih

/-- A scalar tail and a vector prefix can prove their local relations
    separately. At the seam only the low words have to agree. -/
theorem join (first : Adds component entry value bs)
    (kept : Carries component entry value exit bs)
    (second : Adds component exit (fun i => value (bs.length + i)) cs) :
    Adds component entry value (bs ++ cs) := by
  intro before b after split
  rcases cut split with ⟨rest, here⟩ | ⟨front, there, found⟩
  · exact first before b rest here
  · subst before
    subst cs
    have prev := seam (cs := front) kept (component b.kind)
    have localSum := second front b after rfl
    change value (bs.length + front.length) = _ at localSum
    rw [List.length_append, localSum]
    unfold signedLevel
    congr 1
    omega

end Row

variable {o : Order} {f : File} {input component edge : Nat → Nat} {pos : Nat}
  {start finish : Point} {bs earlier later : List Block} {b : Block} {x y : Nat}
  {done : Int} {w : State} {any : Any} {final : Array Squares} {buf : ScanFollowed.Any}
  {j : Nat} {t : ScanFollowed.State} {value exit : Nat → Int}

theorem Chain.predictors {x y : Int} (chain : Chain o f input pos start bs finish)
    (right : o.Right final) (numbers : Numbers o component) (atEnd : finish.part = 0)
    (room : x + finish.units ≤ o.across) (line : y < o.down)
    (left : o.interval = 0 ∨ done + finish.units ≤ o.interval)
    (here : start.Here x y done w) (path : Path o component any f input buf pos j t w)
    (writes : Row.Adds component (low w) value bs)
    (kept : Row.Carries component (low w) value exit bs) (channel : Nat) :
    exit channel % 65536 = low (bs.foldl (Block.read o component any) w) channel := by
  obtain ⟨_, _, sums⟩ := chain.group right numbers atEnd room line left here path
  rw [kept, writes.total, sums]
  have eq : low w channel % 65536 = low w channel := by unfold low; omega
  rw [eq]

variable {first count : Nat} {seg : Segment} {pic : Photo} {s : Jpeg.State}
  {frame : Frame} {band : Band} {cs : List Channel} {ps : List Part}

/-- Join the separately stored mean and the other 63 frequencies. -/
theorem levels {a : Array Int} {mean : Int} {detail : Nat → Int}
    (dc : a[0]? = some mean) (ac : ∀ k, 0 < k → k < 64 → a[k]? = some (detail k)) :
    ∀ k, k < 64 → a[k]? = some (if k = 0 then mean else detail k) := by
  intro k small
  split
  · rename_i h
    exact h.symm ▸ dc
  · have here : a[k]? = some (detail k) := ac k (by omega) small
    exact here

/-- The stored first level and all remaining levels agree with the
    photo at this square. Index zero here is the signed 16-bit store,
    without an assumption that the predictor sum fits in a word. -/
theorem Chain.stored (photo : PhotoScan f first count seg pic s frame band cs ps final)
    (chosen : ChosenComponents frame seg.data component)
    (edges : Edges frame (octet seg.data 0) component edge)
    {strip : Strip} {mh mv : Nat} {width height : Nat → Nat}
    (grid : ScanGrid frame strip mh mv width height)
    (scan : Scanned (orderOf s frame band cs ps seg.coded) f input buf (firstData f first count))
    (path : Path (orderOf s frame band cs ps seg.coded) component any f input buf (firstData f first count) j t w)
    (chain : Chain (orderOf s frame band cs ps seg.coded) f input (firstData f first count)
      start (earlier ++ b :: later) finish)
    (atEnd : finish.part = 0)
    (room : x + finish.units ≤ (orderOf s frame band cs ps seg.coded).across)
    (line : y < (orderOf s frame band cs ps seg.coded).down)
    (left : (orderOf s frame band cs ps seg.coded).interval = 0 ∨
      done + finish.units ≤ (orderOf s frame band cs ps seg.coded).interval)
    (here : start.Here x y done w) (inside : b.trial.part < edge (octet seg.data 0))
    (writes : Row.Adds component (low w) value (earlier ++ b :: later)) :
    let o := orderOf s frame band cs ps seg.coded
    ∃ offset p shown,
      start.units * o.kinds.length + start.part + earlier.length = offset * o.kinds.length + b.trial.part ∧
      InBlock o edge (x + offset) y b.trial.part b.kind p ∧ pic.components[component b.kind]? = some shown ∧
      let loc := Strip.slot component edge (x + offset) b.trial.part b.kind ps.length p
      let place := blockPlace b.kind (b.trial.part - edge b.kind) ps.length (x + offset) y p
      strip.Fits loc ∧ place.x = loc.col ∧ place.y = y * extent ps.length p.down + loc.row ∧
      (∀ k, k < 64 → (cell final place)[k]? = some
        (if k = 0 then value earlier.length else (b.trial.square o b.kind).levels k)) ∧
      (place.x < shown.squares.w → place.y < shown.squares.h →
        shown.squares.at place.x place.y = rows (cell final place)) := by
  obtain ⟨offset, p, shown, index, block, image, dc, ac, fit, col, row, view, _⟩ :=
    chain.coefficients photo chosen edges grid scan path atEnd room line left here inside
  refine ⟨offset, p, shown, index, block, image, fit, col, row, ?_, view⟩
  refine levels ?_ ac
  obtain ⟨first, stored, _, same⟩ := dc
  have before := writes.front.total (component b.kind)
  have init : low w (component b.kind) % 65536 = low w (component b.kind) := by unfold low; omega
  rw [init] at before
  rw [stored, writes earlier b later rfl, ← same, ← before]
  unfold signedLevel
  congr 1
  omega

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Row.previous' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Row.previous
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Row.Adds.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Row.Adds.total
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Row.restart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Row.restart
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Row.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Row.join
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Chain.predictors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chain.predictors
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Chain.stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chain.stored

end Kotsubu.Spec.Jpeg.WalkFollowed.Parallel
