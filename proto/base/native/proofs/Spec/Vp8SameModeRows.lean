import Spec.Vp8SameModes

/-! # The same for the rows of a picture

The program in C watches one column of each row, `any.column`. It takes the edge above this column from
what it knows itself, and the edges above the others from the memory of the reader. CBMC proves for each column that the
reader stores there what the program says, so they are right in all others, too. -/

namespace Kotsubu.Spec.Vp8.ModeSame

open ModeFollowed
open Places (Coder edgeFits dcEdge ModeProbs Modes Rows readModes nextModes)

/-- A macroblock below this edge in the memory of the reader -/
def OneColumn (any : Any) (data : File) (up : Nat → Nat) (x y : State × Coder) : Prop :=
  ∃ z, Gets any data (vp8SaysModes any (vp8SaysColumn any x.1 up), x.2) z ∧ z.1.saidModes.question = 11 ∧
    y = (vp8SaysColumnEnd any z.1, z.2)

def SomeColumns (any : Any) (data : File) (memory : Nat → Nat → Nat) : List Nat → State × Coder → State × Coder → Prop
  | [], x, y => y = x
  | i :: l, x, y => ∃ z, OneColumn any data (memory i) x z ∧ SomeColumns any data memory l z y

/-- A row with w macroblocks -/
def OneRow (any : Any) (data : File) (memory : Nat → Nat → Nat) (w : Nat) (x y : State × Coder) : Prop :=
  ∃ z, SomeColumns any data memory (List.range w) (vp8SaysRowStart any (vp8ResumeModes any x.1), x.2) z ∧
    y = (vp8SaysModeRowEnd any z.1, z.2)

/-- The square that the program in C watches -/
def watched (any : Any) : Nat := (any.modeSquare % 2 ^ 32).toNat % 16

/-- It keeps these modes for the reader of levels. -/
structure Result (any : Any) (m : Modes) (r : SaidRow) : Prop where
  segment : r.segment = m.segment
  skipped : r.skipped = m.skipped.toNat
  brightness : r.brightness = m.brightness
  color : r.color = m.color
  small : m.brightness = 10 → r.small = m.small[watched any]!

/-- It knows the edge below any column. -/
def Top (any : Any) (above : Array (Array Nat)) (s : State) : Prop :=
  ∀ x, x < above.size → any.column = x → ∀ i, i < 4 → s.saidRow.top i = above[x]![i]!

/-- After a row, it knows the edge below any column, and which modes any macroblock of the row has. -/
def FollowsRow : Prop :=
  ∀ (any : Any) (data : File) (p : ModeProbs) (r : Rows) (memory : Nat → Nat → Nat) (s : State) (c : Coder),
    KnowProbs p s → (∀ x, x < r.above.size → edgeFits r.above[x]!) → Top any r.above s →
    (∀ x, x < r.above.size → any.column ≠ x → ∀ i, i < 4 → memory x i = r.above[x]![i]!) →
    let (t, last) := readModes p data r c
    ∃ v, OneRow any data memory r.above.size (s, c) (v, last) ∧ KnowProbs p v ∧ Top any t.above v ∧
      t.above.size = r.above.size ∧ (∀ x, x < t.above.size → edgeFits t.above[x]!) ∧
      t.modes.size = r.modes.size + r.above.size ∧
      (∀ x m, any.column = (x : Nat) → t.modes[r.modes.size + x]? = some m → Result any m v.saidRow) ∧
      v.saidRow.y = s.saidRow.y + 1

/-- Before the first row, the modes above are those of a macroblock with DC. -/
def Begins : Prop :=
  ∀ (any : Any) (s : State) (width w : Nat), let t := vp8BeginModes any s width
    Top any (.replicate w dcEdge) t ∧ (∀ x, x < w → edgeFits (Array.replicate w dcEdge)[x]!) ∧ t.saidRow.y = 0 ∧
      t.saidRow.across = ((width + 15) / 16 : Nat) ∧ t.saidProbs = s.saidProbs

variable {any : Any} {data : File}

theorem four {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, i < 4 → P i := by
  intro i hi
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals assumption

theorem column_start (s : State) (up : Nat → Nat) :
    let t := vp8SaysColumn any s up
    (∀ i, i < 4 → t.saidSquares.up i = if s.saidRow.«at» = any.column then s.saidRow.top i else up i) ∧
    (∀ i, i < 4 → t.saidSquares.side i = s.saidRow.side i) ∧ t.saidSquares.count = 0 ∧
    t.saidProbs = s.saidProbs ∧ t.saidRow = s.saidRow := by
  intro t
  by_cases here : s.saidRow.«at» = any.column
  · refine ⟨four ?_ ?_ ?_ ?_, four ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩ <;> simp [t, vp8SaysColumn, here]
  · refine ⟨four ?_ ?_ ?_ ?_, four ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩ <;> simp [t, vp8SaysColumn, here]

theorem watched_place (any : Any) : (Int.bmod ((((any.modeSquare % 2 ^ 32).toNat &&& 15) : Nat) : Int) (2 ^ 32)).toNat = watched any := by
  have e : (any.modeSquare % 2 ^ 32).toNat &&& 15 = watched any := Nat.and_two_pow_sub_one_eq_mod _ 4
  have less : watched any < 16 := Nat.mod_lt _ (by decide)
  rw [e, Int.bmod_eq_of_le (by omega) (by omega)]
  omega

theorem column_end (s : State) :
    let t := vp8SaysColumnEnd any s
    (∀ i, i < 4 → t.saidRow.side i = s.saidSquares.side i) ∧ t.saidRow.«at» = s.saidRow.«at» + 1 ∧ t.saidRow.y = s.saidRow.y ∧
    t.saidProbs = s.saidProbs ∧
    (s.saidRow.«at» ≠ any.column → (∀ i, i < 4 → t.saidRow.top i = s.saidRow.top i) ∧ t.saidRow.segment = s.saidRow.segment ∧
      t.saidRow.skipped = s.saidRow.skipped ∧ t.saidRow.brightness = s.saidRow.brightness ∧ t.saidRow.color = s.saidRow.color ∧ t.saidRow.small = s.saidRow.small) ∧
    (s.saidRow.«at» = any.column → (∀ i, i < 4 → t.saidRow.top i = s.saidSquares.up i) ∧ t.saidRow.segment = s.saidModes.segment ∧
      t.saidRow.skipped = s.saidModes.skipped ∧ t.saidRow.brightness = s.saidModes.brightness ∧ t.saidRow.color = s.saidModes.color ∧
      (s.saidModes.brightness = 10 → t.saidRow.small = s.saidSquares.small (watched any))) := by
  intro t
  have place := watched_place any
  by_cases here : s.saidRow.«at» = any.column
  · by_cases small : s.saidModes.brightness = 10
    · refine ⟨four ?_ ?_ ?_ ?_, ?_, ?_, ?_, fun h => absurd here h, fun _ => ⟨four ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, fun _ => ?_⟩⟩ <;>
        simp only [t, vp8SaysColumnEnd, here, small, place, beq_self_eq_true, ite_true, Nat.reduceEqDiff, ite_false, reduceCtorEq] <;> rfl
    · have no : (s.saidModes.brightness == 10) = false := by simp [small]
      refine ⟨four ?_ ?_ ?_ ?_, ?_, ?_, ?_, fun h => absurd here h, fun _ => ⟨four ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, fun h => absurd h small⟩⟩ <;>
        simp [t, vp8SaysColumnEnd, here, no]
  · refine ⟨four ?_ ?_ ?_ ?_, ?_, ?_, ?_, fun _ => ⟨four ?_ ?_ ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩, fun h => absurd h here⟩ <;>
      simp [t, vp8SaysColumnEnd, here]

/-- What both know before macroblock x of a row that begins behind `first` macroblocks -/
structure KnowRow (any : Any) (p : ModeProbs) (w first : Nat) (y : Int) (r : Rows) (side : Array Nat) (x : Nat) (s : State) : Prop where
  place : s.saidRow.«at» = x
  row : s.saidRow.y = y
  probs : KnowProbs p s
  width : r.above.size = w
  fits : ∀ x, x < w → edgeFits r.above[x]!
  sideFits : edgeFits side
  side : ∀ i, i < 4 → s.saidRow.side i = side[i]!
  top : Top any r.above s
  count : r.modes.size = first + x
  done : ∀ k m, k < x → any.column = (k : Nat) → r.modes[first + k]? = some m → Result any m s.saidRow

theorem column_ok {p : ModeProbs} {w first : Nat} {y : Int} {r : Rows} {side : Array Nat} {x : Nat} {s : State} (up : Nat → Nat) (c : Coder)
    (know : KnowRow any p w first y r side x s) (hx : x < w) (memory : any.column ≠ x → ∀ i, i < 4 → up i = r.above[x]![i]!) :
    let t := Places.RowsProof.step p data ((r, side), c) x
    ∃ v, OneColumn any data up (s, c) (v, t.2) ∧ KnowRow any p w first y t.1.1 t.1.2 (x + 1) v := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := column_start (any := any) s up
  have inside : x < r.above.size := by rw [know.width]; exact hx
  have edges : KnowSquares ⟨r.above[x]!, side, #[]⟩ 0 (vp8SaysColumn any s up) := by
    refine ⟨a3, fun i hi => ?_, fun i hi => (a2 i hi).trans (know.side i hi), rfl, fun i hi => by omega, know.fits x hx, know.sideFits⟩
    rw [a1 i hi, know.place]
    split
    · next h => exact know.top x inside h.symm i hi
    · next h => exact memory (Ne.symm h) i hi
  have probs : KnowProbs p (vp8SaysColumn any s up) := by
    obtain ⟨b1, b2, b3, b4⟩ := know.probs
    exact ⟨by rw [a4]; exact b1, by rw [a4]; exact b2, by rw [a4]; exact b3, by rw [a4]; exact b4⟩
  have run := follows_modes any data p r.above[x]! side _ c probs edges
  unfold Places.RowsProof.step
  simp only
  generalize nextModes p data r.above[x]! side c = found at run ⊢
  obtain ⟨m, last⟩ := found
  simp only at run ⊢
  obtain ⟨t, gets, read⟩ := run
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := column_end (any := any) t
  have row : t.saidRow = s.saidRow := read.row.trans a5
  have here : t.saidRow.«at» = x := by rw [row, know.place]
  have table (k : Nat) : (r.above.set! x m.up)[k]! = if x = k then m.up else r.above[k]! := Places.written _ _ _ inside k
  refine ⟨_, ⟨(t, last), gets, read.question, rfl⟩, ?_, ?_, ?_, ?_, ?_, read.sideFits, ?_, ?_, ?_, ?_⟩
  · rw [e2, here]; rfl
  · rw [e3, row, know.row]
  · obtain ⟨b1, b2, b3, b4⟩ := probs
    rw [← read.probs, ← e4] at b1 b2 b3 b4
    exact ⟨b1, b2, b3, b4⟩
  · simp [know.width]
  · intro k hk
    rw [table]
    split
    · exact read.upFits
    · exact know.fits k hk
  · intro i hi; rw [e1 i hi]; exact read.side i hi
  · intro k hk column i hi
    have hk : k < r.above.size := by simpa using hk
    rw [table]
    by_cases same : x = k
    · subst same
      rw [ite_eq_left rfl, (e6 (by rw [here, column])).1 i hi]
      exact read.up i hi
    · rw [ite_eq_right same, (e5 (by rw [here, column]; omega)).1 i hi, row]
      exact know.top k hk column i hi
  · simp [know.count, Nat.add_assoc]
  · intro k v hk column found
    by_cases same : k = x
    · subst same
      have : v = m.next := by
        rw [← know.count, Array.getElem?_push_size] at found
        exact (Option.some.inj found).symm
      subst this
      obtain ⟨-, g1, g2, g3, g4, g5⟩ := e6 (by rw [here, column])
      refine ⟨g1.trans read.segment, g2.trans read.skipped, g3.trans read.brightness, g4.trans read.color, fun ten => ?_⟩
      rw [g5 (by rw [read.brightness, ten]; rfl), read.small ten (watched any) (Nat.mod_lt _ (by decide))]
    · obtain ⟨-, g1, g2, g3, g4, g5⟩ := e5 (by rw [here, column]; omega)
      have old := know.done k v (by omega) column (by
        have less : first + k < r.modes.size := by rw [know.count]; omega
        rw [Array.getElem?_push_lt less] at found
        rw [Array.getElem?_eq_getElem less]; exact found)
      obtain ⟨o1, o2, o3, o4, o5⟩ := old
      exact ⟨by rw [g1, row, o1], by rw [g2, row, o2], by rw [g3, row, o3], by rw [g4, row, o4], fun ten => by rw [g5, row, o5 ten]⟩

theorem columns_append {memory : Nat → Nat → Nat} (l k : List Nat) : ∀ {x y z : State × Coder},
    SomeColumns any data memory l x y → SomeColumns any data memory k y z → SomeColumns any data memory (l ++ k) x z := by
  induction l with
  | nil => intro x y z a b; subst a; exact b
  | cons i l ih =>
    intro x y z a b
    obtain ⟨u, one, rest⟩ := a
    exact ⟨u, one, ih rest b⟩

theorem follows_row : FollowsRow := by
  intro any data p r memory s c probs fits top right
  have start : KnowRow any p r.above.size r.modes.size s.saidRow.y r dcEdge 0 (vp8SaysRowStart any (vp8ResumeModes any s)) :=
    ⟨rfl, rfl, ⟨probs.map, probs.segment, probs.skips, probs.skip⟩, rfl, fits, ⟨rfl, by decide⟩, four rfl rfl rfl rfl, top, rfl, fun k m hk => by omega⟩
  have steps (n : Nat) (hn : n ≤ r.above.size) :
      let t := (List.range n).foldl (Places.RowsProof.step p data) ((r, dcEdge), c)
      ∃ v, SomeColumns any data memory (List.range n) (vp8SaysRowStart any (vp8ResumeModes any s), c) (v, t.2) ∧
        KnowRow any p r.above.size r.modes.size s.saidRow.y t.1.1 t.1.2 n v ∧
        ∀ x, n ≤ x → t.1.1.above[x]! = r.above[x]! := by
    induction n with
    | zero => exact ⟨_, rfl, start, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨u, run, know, same⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      generalize (List.range n).foldl (Places.RowsProof.step p data) ((r, dcEdge), c) = t at run know same ⊢
      obtain ⟨⟨q, side⟩, d⟩ := t
      have memory_ok : any.column ≠ (n : Nat) → ∀ i, i < 4 → memory n i = q.above[n]![i]! := by
        intro h i hi
        have e : q.above[n]! = r.above[n]! := same n (Nat.le_refl _)
        rw [e]; exact right n (by omega) h i hi
      obtain ⟨v, one, next⟩ := column_ok (any := any) (data := data) (memory n) d know (by omega) memory_ok
      refine ⟨v, columns_append _ _ run ⟨_, one, rfl⟩, next, fun x hx => ?_⟩
      have width : n < q.above.size := by have := know.width; simp only at this; omega
      have e : (Places.RowsProof.step p data ((q, side), d) n).1.1.above = q.above.set! n (nextModes p data q.above[n]! side d).1.up := rfl
      simp only [List.foldl_cons, List.foldl_nil]
      rw [e, Places.written _ _ _ width, ite_eq_right (by omega)]
      exact same x (by omega)
  have paired := Places.RowsProof.loop p data (List.range r.above.size) ((r, dcEdge), c)
  have all : readModes p data r c =
      (fun t : (Rows × Array Nat) × Coder => (t.1.1, t.2)) ((List.range r.above.size).foldl (Places.RowsProof.step p data) ((r, dcEdge), c)) :=
    congrArg (fun q : Rows × Array Nat × Coder => (q.1, q.2.2)) paired.symm
  obtain ⟨v, run, know, -⟩ := steps _ (Nat.le_refl _)
  rw [all]
  generalize (List.range r.above.size).foldl (Places.RowsProof.step p data) ((r, dcEdge), c) = t at run know ⊢
  obtain ⟨⟨q, side⟩, d⟩ := t
  have width : q.above.size = r.above.size := know.width
  have count : q.modes.size = r.modes.size + r.above.size := know.count
  refine ⟨_, ⟨_, run, rfl⟩, ⟨know.probs.map, know.probs.segment, know.probs.skips, know.probs.skip⟩, know.top, width,
    fun x hx => know.fits x (Nat.lt_of_lt_of_eq hx width), count, fun x m column found => ?_, ?_⟩
  · have found : q.modes[r.modes.size + x]? = some m := found
    have less : r.modes.size + x < q.modes.size := by
      by_cases h : r.modes.size + x < q.modes.size
      · exact h
      · rw [Array.getElem?_eq_none (by omega)] at found; cases found
    obtain ⟨o1, o2, o3, o4, o5⟩ := know.done x m (by omega) column found
    exact ⟨o1, o2, o3, o4, o5⟩
  · show v.saidRow.y + 1 = _
    rw [know.row]

theorem begins : Begins := by
  intro any s width w t
  have dc : ∀ x, x < w → (Array.replicate w dcEdge)[x]! = dcEdge := fun x hx => by simp [hx]
  refine ⟨fun x hx _ => ?_, fun x hx => ?_, rfl, ?_, rfl⟩
  · rw [dc x (by simpa using hx)]; exact four rfl rfl rfl rfl
  · rw [dc x hx]; exact ⟨rfl, by decide⟩
  · show ((width : Int) + 15).tdiv 16 = _
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega

/-- info: 'Kotsubu.Spec.Vp8.ModeSame.follows_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms follows_row
/-- info: 'Kotsubu.Spec.Vp8.ModeSame.begins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms begins

end Kotsubu.Spec.Vp8.ModeSame
