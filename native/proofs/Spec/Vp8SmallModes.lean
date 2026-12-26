import Spec.Vp8Probabilities

/-! # The modes of sixteen small squares in a VP8 macroblock

The definition looks into the array of all the modes it has read. The
program updates just four neighbours above and four on the left. -/

namespace Kotsubu.Spec.Vp8.Places

theorem pushed [Inhabited α] (xs : Array α) (x : α) (i : Nat) :
    (xs.push x)[i]! = if i = xs.size then x else xs[i]! := by
  by_cases h : i = xs.size <;> simp [h, getElem!_def, Array.getElem?_push]

theorem written [Inhabited α] (xs : Array α) (i : Nat) (x : α) (hi : i < xs.size) (j : Nat) :
    (xs.set! i x)[j]! = if i = j then x else xs[j]! := by
  by_cases h : i = j
  · subst j
    simp [hi]
  · simp [getElem!_def, h]

theorem same_array [Inhabited α] {xs ys : Array α} (sz : xs.size = ys.size)
    (each : ∀ i, i < xs.size → xs[i]! = ys[i]!) : xs = ys := by
  apply Array.ext sz
  intro i hx hy
  simpa only [getElem!_pos xs i hx, getElem!_pos ys i hy] using each i hx

/-- Follow the reads of the definition, keeping the correspondence between
    the state in the two programs after each square or macroblock. -/
theorem follow (n : Nat) (data : File) (read : α → Nat → Reader α) (step : β × Coder → Nat → β × Coder)
    (agree : Nat → α → β → Prop) {a : α} {s : β} (init : agree 0 a s)
    (each : ∀ i, i < n → ∀ a s d e v, agree i a s → (coderOf d).good → d.data = data → read a i d = .ok (v, e) →
      ∃ t, step (s, coderOf d) i = (t, coderOf e) ∧ agree (i + 1) v t ∧ (coderOf e).good ∧ e.data = data)
    {d e : Decoder} {v : α} (g : (coderOf d).good) (hd : d.data = data)
    (h : (List.range n).foldlM read a d = .ok (v, e)) :
    ∃ t, (List.range n).foldl step (s, coderOf d) = (t, coderOf e) ∧ agree n v t ∧ (coderOf e).good ∧ e.data = data := by
  induction n generalizing e v with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨s, rfl, init, g, hd⟩
  | succ n ih =>
    rw [List.range_succ, List.foldlM_append] at h
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure] at h
    simp only [bind, StateT.bind, Except.bind] at h
    split at h
    · contradiction
    next pair hr =>
      obtain ⟨b, m⟩ := pair
      obtain ⟨u, eq, ok, gm, hm⟩ := ih (fun i hi => each i (by omega)) hr
      rw [List.range_succ, List.foldl_append, eq, List.foldl_cons, List.foldl_nil]
      exact each n (by omega) b u m e v ok gm hm h

namespace Small

theorem number_lt (m : BMode) : smallNumber m < 10 := by cases m <;> decide

theorem table (a l : BMode) :
    modeProbs (smallNumber a) (smallNumber l) = kfBmodeProbs[a.ctorIdx]![l.ctorIdx]! := by
  have index (m : BMode) : #[0, 1, 2, 3, 5, 6, 4, 7, 8, 9][smallNumber m % 16]! = m.ctorIdx := by
    cases m <;> rfl
  unfold modeProbs
  simp only [index]

theorem sizes : Sized 10 (Sized 10 (Sized 9 (· < 256))) kfBmodeProbs := by
  simp only [Sized]
  decide +kernel

theorem row {a l : Nat} (ha : a < 10) (hl : l < 10) : Sized 9 (· < 256) (modeProbs a l) := by
  have index : ∀ i, i < 10 → #[0, 1, 2, 3, 5, 6, 4, 7, 8, 9][i % 16]! < 10 := by decide
  have get {α : Type} {xs : Array α} [Inhabited α] {P : α → Prop} {i : Nat} (h : Sized 10 P xs) (hi : i < 10) :
      P xs[i]! := by
    have lt : i < xs.size := by rw [h.1]; exact hi
    rw [getElem!_pos xs i lt]
    exact h.2 _ (Array.mem_iff_getElem.mpr ⟨i, lt, rfl⟩)
  exact get (get sizes (index a ha)) (index l hl)

theorem one {data : File} {p : Array Nat} (hp : ∀ i : Nat, p[i]! < 256)
    {d e : Decoder} {m : BMode} (g : (coderOf d).good) (hd : d.data = data)
    (h : bmodeTree.read p d = .ok (m, e)) :
    nextSmall (bool data) id (p[·]!) (coderOf d) = (smallNumber m, coderOf e) ∧
    (coderOf e).good ∧ e.data = data := by
  simp only [bmodeTree, Tree.read] at h
  simp only [nextSmall, id_eq]
  repeat' first
    | (obtain ⟨b, n, h, eq, g, hd⟩ := step_ok (hp _) g hd h
       cases b <;> simp [eq] at h ⊢)
    | (obtain ⟨rfl, rfl⟩ := h
       exact ⟨⟨rfl, rfl⟩, g, hd⟩)


def outside (mb : Option MbHeader) (i : Nat) : BMode := (mb.map (·.bModes[i]!)).getD .dc

def top (a : Option MbHeader) (ms : Array BMode) (i : Nat) : BMode :=
  if i < 4 then outside a (i + 12) else ms[i - 4]!

def beside (l : Option MbHeader) (ms : Array BMode) (i : Nat) : BMode :=
  if i % 4 = 0 then outside l (i + 3) else ms[i - 1]!

/-- The last square already read in row y, possibly in the next macroblock to the left. -/
def sideAt (l : Option MbHeader) (ms : Array BMode) (n y : Nat) : BMode :=
  if 4 * y < n then ms[min (n - 1) (4 * y + 3)]! else outside l (4 * y + 3)

theorem at_row (l : Option MbHeader) (ms : Array BMode) (n : Nat) :
    sideAt l ms n (n / 4) = beside l ms n := by
  unfold sideAt beside
  split <;> split
  · omega
  · rw [Nat.min_eq_left (by omega)]
  · rw [show 4 * (n / 4) + 3 = n + 3 by omega]
  · omega

variable {a l : Option MbHeader} {n : Nat} {ms : Array BMode} {s : Squares}

theorem bottom_size (sz : ms.size = 16) : (bottom ms).size = 4 := by
  simp [bottom, sz]

theorem bottom_get (sz : ms.size = 16) (i : Nat) (hi : i < 4) :
    (bottom ms)[i]! = smallNumber ms[i + 12]! := by
  have ok : i < (bottom ms).size := by rw [bottom_size sz]; exact hi
  rw [getElem!_pos (bottom ms) i ok, getElem!_pos ms (i + 12) (by omega)]
  simp only [bottom, Array.getElem_map, Array.getElem_extract, Nat.add_comm 12]

theorem right_get (i : Nat) (hi : i < 4) :
    (rightEdge ms)[i]! = smallNumber ms[4 * i + 3]! := by
  have ix : ∀ i : Nat, i < 4 → #[3, 7, 11, 15][i]! = 4 * i + 3 := by decide
  have ok : i < (rightEdge ms).size := by simpa [rightEdge] using hi
  rw [getElem!_pos (rightEdge ms) i ok]
  simp only [rightEdge, Array.getElem_map, ← ix i hi, getElem!_pos #[3, 7, 11, 15] i hi]

theorem edge (i : Nat) (hi : i < 4) : dcEdge[i]! = 0 := by
  have h : ∀ j : Nat, j < 4 → dcEdge[j]! = 0 := by decide
  exact h i hi

/-- The four top entries give the context of the next four reads, even
    across the end of a row. The left entries each describe one row. -/
structure Edges (a l : Option MbHeader) (n : Nat) (ms : Array BMode) (s : Squares) : Prop where
  size : ms.size = n
  upSize : s.up.size = 4
  sideSize : s.side.size = 4
  small : s.small = ms.map smallNumber
  up : ∀ i, n ≤ i → i < n + 4 → s.up[i % 4]! = smallNumber (top a ms i)
  side : ∀ y, y < 4 → s.side[y]! = smallNumber (sideAt l ms n y)

theorem start (fit : neighboursFit a l) : Edges a l 0 #[] ⟨upOf a, sideOf l, #[]⟩ := by
  refine ⟨rfl, ?_, ?_, by simp, ?_, ?_⟩
  · cases a with
    | none => rfl
    | some m => exact bottom_size (fit.1 m rfl)
  · cases l <;> simp [sideOf, rightEdge, dcEdge]
  · intro i _ hi
    change (upOf a)[i % 4]! = _
    rw [Nat.mod_eq_of_lt hi, top, ite_eq_left hi]
    cases a with
    | none => exact edge i hi
    | some m => exact bottom_get (fit.1 m rfl) i hi
  · intro y hy
    cases l with
    | none => exact edge y hy
    | some m => exact right_get y hy (ms := m.bModes)


def put (s : Squares) (n v : Nat) : Squares :=
  ⟨s.up.set! (n % 4) v, s.side.set! (n / 4) v, s.small.push v⟩

theorem Edges.push (ok : Edges a l n ms s) (hn : n < 16) (v : BMode) :
    Edges a l (n + 1) (ms.push v) (put s n (smallNumber v)) := by
  have sz := ok.size
  have ix : n % 4 < s.up.size := by rw [ok.upSize]; omega
  have iy : n / 4 < s.side.size := by rw [ok.sideSize]; omega
  refine ⟨by simp [sz], by simp [put, ok.upSize], by simp [put, ok.sideSize],
    by simp [put, ok.small], ?_, ?_⟩
  · intro i lo hi
    simp only [put, written _ _ _ ix]
    by_cases endOfRow : i = n + 4
    · subst i
      rw [ite_eq_left (by omega), top, ite_eq_right (by omega), pushed, ite_eq_left (by omega)]
    · rw [ite_eq_right (by omega), ok.up i (by omega) (by omega)]
      unfold top
      split
      · rfl
      · rw [pushed, ite_eq_right (by omega)]
  · intro y hy
    simp only [put, written _ _ _ iy]
    by_cases eq : n / 4 = y
    · rw [ite_eq_left eq, sideAt, ite_eq_left (by omega), Nat.min_eq_left (by omega)]
      rw [pushed, ite_eq_left (by omega)]
    · rw [ite_eq_right eq, ok.side y hy]
      by_cases lt : 4 * y < n
      · rw [sideAt, ite_eq_left lt, sideAt, ite_eq_left (by omega),
          Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), pushed, ite_eq_right (by omega)]
      · rw [sideAt, ite_eq_right lt, sideAt, ite_eq_right (by omega)]

theorem finish (ok : Edges a l 16 ms s) : s = squaresOf ms := by
  have up : s.up = bottom ms := by
    refine same_array (ok.upSize.trans (bottom_size ok.size).symm) ?_
    intro i hi
    rw [ok.upSize] at hi
    have h := ok.up (i + 16) (by omega) (by omega)
    rw [show (i + 16) % 4 = i by omega, top, ite_eq_right (by omega),
      show i + 16 - 4 = i + 12 by omega, ← bottom_get ok.size i hi] at h
    exact h
  have side : s.side = rightEdge ms := by
    refine same_array (by simp [ok.sideSize, rightEdge]) ?_
    intro y hy
    rw [ok.sideSize] at hy
    rw [ok.side y hy, sideAt, ite_eq_left (by omega), Nat.min_eq_right (by omega), right_get y hy]
  rw [squaresOf, ← up, ← side, ← ok.small]


def read (a l : Option MbHeader) (ms : Array BMode) (n : Nat) : Reader (Array BMode) := do
  let p := kfBmodeProbs[(top a ms n).ctorIdx]![(beside l ms n).ctorIdx]!
  return ms.push (← bmodeTree.read p)

def step (data : File) (pair : Squares × Coder) (n : Nat) : Squares × Coder :=
  let (s, c) := pair
  let p := modeProbs s.up[n % 4]! s.side[n / 4]!
  let (v, next) := nextSmall (bool data) id (p[·]!) c
  (put s n v, next)

theorem each (a l : Option MbHeader) (data : File) (i : Nat) (hi : i < 16)
    (ms : Array BMode) (s : Squares) (d e : Decoder) (vs : Array BMode)
    (ok : Edges a l i ms s) (g : (coderOf d).good) (hd : d.data = data)
    (h : read a l ms i d = .ok (vs, e)) :
    ∃ t, step data (s, coderOf d) i = (t, coderOf e) ∧ Edges a l (i + 1) vs t ∧
      (coderOf e).good ∧ e.data = data := by
  simp only [read, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at h
  split at h
  · contradiction
  next pair hr =>
    obtain ⟨v, next⟩ := pair
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have p := row (number_lt (top a ms i)) (number_lt (beside l ms i))
    rw [table] at p
    obtain ⟨eq, gn, hn⟩ := one (Updates.entry p.2 (by decide)) g hd hr
    refine ⟨_, ?_, ok.push hi v, gn, hn⟩
    simp only [step, ok.up i (by omega) (by omega), ok.side (i / 4) (by omega), at_row, table, eq]

end Small

theorem small_modes : SmallModes := by
  intro a l d e ms fit g h
  obtain ⟨s, eq, ok, ge, he⟩ := follow 16 d.data (Small.read a l) (Small.step d.data)
    (Small.Edges a l) (Small.start fit) (Small.each a l d.data) g rfl h
  rw [Small.finish ok] at eq
  exact ⟨eq, ok.size, ge, he⟩

/-- info: 'Kotsubu.Spec.Vp8.Places.small_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms small_modes

end Kotsubu.Spec.Vp8.Places
