import Spec.Vp8SameSettings

/-! # The probabilities in the header of a VP8 frame

The program in C keeps one row of 11 probabilities at a time, and only the number at `any.chance` of all of them. -/

namespace Kotsubu.Spec.Vp8.HeaderSame

open HeaderFollowed
open Places (Coder bool extra decision nextBits nextSigned readChanges readChances byContext)

variable {any : Any} {data : File}

/-- One probability: a bool says whether the file has another one than the usual. -/
def oneChance (any : Any) (data : File) (x : State × Coder) : State × Coder :=
  let (new, c) := bool data (vp8UpdateChance any x.1).toNat x.2
  let (v, c) := if new then nextBits data 8 c else ((vp8UsualChance any x.1).toNat, c)
  (vp8ChangeAnswer any x.1 v, c)

/-- The reader does this for each of the 96 rows. -/
def oneContext (any : Any) (data : File) (x : State × Coder) : State × Coder :=
  let y := (List.range 11).foldl (fun x _ => oneChance any data x) (vp8SaysChanges any x.1, x.2)
  (vp8SaysContextEnd any y.1, y.2)

def allContexts (any : Any) (data : File) (x : State × Coder) : State × Coder :=
  (List.range 96).foldl (fun x _ => oneContext any data x) (vp8SaysChances any x.1, x.2)

/-- `any.chance` is a place in the memory of the reader, which has space for 4 contexts and 16 numbers. This is number i of a row. -/
def ChanceAt (any : Any) (row i : Nat) : Prop := any.chance = (row / 3 * 64 + row % 3 * 16 + i : Nat)

def updatesOf (r : Nat) : Array Nat := coeffUpdateProbs[r / 24]![r / 3 % 8]![r % 3]!
def usualOf (r : Nat) : Array Nat := defaultCoeffProbs[r / 24]![r / 3 % 8]![r % 3]!

theorem update_table : ∀ r, r < 96 → ∀ i, i < 11 → vp8UpdateProbs[r / 24]![r / 3 % 8]![r % 3]![i]! = (updatesOf r)[i]! := by decide +kernel
theorem usual_table : ∀ r, r < 96 → ∀ i, i < 11 → vp8TokenProbs[r / 24]![r / 3 % 8]![r % 3]![i]! = (usualOf r)[i]! ∧ (usualOf r)[i]! < 256 := by decide +kernel

/-- What the program in C knows in row r before a number, and what stays the same -/
structure Row (before : State) (r : Nat) (xs : Array Nat) (s : State) : Prop where
  row : s.saidChances.row = r
  index : s.saidChanges.index = xs.size
  values : ∀ k, k < xs.size → s.saidChanges.values k = xs[k]!
  value : s.saidChances.value = before.saidChances.value
  same : s = { before with saidChances := s.saidChances, saidChanges := s.saidChanges }

theorem places (s : State) {r i : Nat} (row : s.saidChances.row = r) (index : s.saidChanges.index = i) :
    (s.saidChances.row.tdiv 24).toNat = r / 24 ∧ (Int.tmod (s.saidChances.row.tdiv 3) 8).toNat = r / 3 % 8 ∧
    (Int.tmod s.saidChances.row 3).toNat = r % 3 ∧ s.saidChanges.index.toNat = i := by
  rw [row, index]
  refine ⟨?_, ?_, ?_, by omega⟩
  · rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  · rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.tmod_eq_emod_of_nonneg (by omega)]; omega
  · rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega

theorem context_ok {before s : State} {r : Nat} (hr : r < 96) (c : Coder) (h : Row before r #[] { s with saidChanges.index := 0 }) :
    let y := (List.range 11).foldl (fun x _ => oneChance any data x) ({ s with saidChanges.index := 0 }, c)
    let row := readChanges data (updatesOf r) (usualOf r) c
    y.2 = row.2 ∧ row.1.size = 11 ∧ Row before r row.1 y.1 := by
  refine steps_each (oneChance any data) (Row before r) (fun i => do if ← decision data (updatesOf r)[i]! then nextBits data 8 else return (usualOf r)[i]!) 11
    (fun xs s c less h => ?_) _ c h
  obtain ⟨p1, p2, p3, p4⟩ := places s h.row h.index
  have update : (vp8UpdateChance any s).toNat = (updatesOf r)[xs.size]! := by
    simp only [vp8UpdateChance, p1, p2, p3, p4, update_table r hr _ less]; omega
  obtain ⟨same, small⟩ := usual_table r hr _ less
  have usual : (vp8UsualChance any s).toNat = (usualOf r)[xs.size]! := by
    simp only [vp8UsualChance, p1, p2, p3, p4, same]; omega
  have answer (v : Nat) (hv : v < 256) : Row before r (xs.push v) (vp8ChangeAnswer any s v) := by
    refine ⟨h.row, ?_, fun k hk => ?_, h.value, ?_⟩
    · simp [vp8ChangeAnswer, h.index]
    · simp only [vp8ChangeAnswer, p4, byte hv]
      rw [Places.pushed]
      by_cases here : k = xs.size
      · simp [here]
      · simp only [here, ite_false]; exact h.values k (by simp at hk; omega)
    · have e := h.same
      rw [e]
      rfl
  have start : oneChance any data (s, c) = (let (new, c) := bool data (updatesOf r)[xs.size]! c
      let (v, c) := if new then nextBits data 8 c else ((usualOf r)[xs.size]!, c)
      (vp8ChangeAnswer any s v, c)) := by
    simp only [oneChance, update, usual]
  have run : (do if ← decision data (updatesOf r)[xs.size]! then nextBits data 8 else return (usualOf r)[xs.size]! : StateM Coder Nat) c =
      (let (new, c) := bool data (updatesOf r)[xs.size]! c; if new then nextBits data 8 c else ((usualOf r)[xs.size]!, c)) := by
    show (if (bool data (updatesOf r)[xs.size]! c).1 = true then nextBits data 8 else pure (usualOf r)[xs.size]!) (bool data (updatesOf r)[xs.size]! c).2 = _
    rcases bool data (updatesOf r)[xs.size]! c with ⟨_ | _, d⟩ <;> rfl
  rw [start, run]
  rcases bool data (updatesOf r)[xs.size]! c with ⟨_ | _, d⟩
  · exact ⟨rfl, answer _ small⟩
  · exact ⟨rfl, answer _ (Follows.bits_less data 8 d)⟩

/-- What it knows after some rows: the number at its place, if that is in one of them -/
structure Rows (any : Any) (before : State) (rows : Array (Array Nat)) (s : State) : Prop where
  row : s.saidChances.row = rows.size
  value : ∀ r i, r < rows.size → i < 11 → ChanceAt any r i → s.saidChances.value = rows[r]![i]!
  same : s = { before with saidChances := s.saidChances, saidChanges := s.saidChanges }

theorem used {r i : Nat} (hr : r < 96) (hi : i < 11) (h : ChanceAt any r i) :
    (((decide (any.chance ≥ 0)) && (decide (any.chance < 2048))) && (decide (Int.tmod (any.chance.tdiv 16) 4 < 3)) && (decide (Int.tmod any.chance 16 < 11))) = true ∧
    any.chance.tdiv 64 * 3 + Int.tmod (any.chance.tdiv 16) 4 = r ∧ (Int.tmod any.chance 16).toNat = i := by
  unfold ChanceAt at h
  have d (n : Int) : any.chance.tdiv n = any.chance / n := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw [d, d, Int.tmod_eq_emod_of_nonneg (by omega), Int.tmod_eq_emod_of_nonneg (by omega)]
  refine ⟨?_, by omega, by omega⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem context_end (s : State) :
    (vp8SaysContextEnd any s).saidChances.row = s.saidChances.row + 1 ∧
    (∀ r i : Nat, r < 96 → i < 11 → ChanceAt any r i → (vp8SaysContextEnd any s).saidChances.value =
      if s.saidChances.row = r then (s.saidChanges.values i : Int) else s.saidChances.value) ∧
    vp8SaysContextEnd any s = { s with saidChances := (vp8SaysContextEnd any s).saidChances } := by
  refine ⟨?_, ?_, ?_⟩
  · unfold vp8SaysContextEnd; simp only; split <;> rfl
  · intro r i hr hi h
    obtain ⟨u1, u2, u3⟩ := used (any := any) hr hi h
    simp only [Bool.and_eq_true] at u1
    unfold vp8SaysContextEnd
    simp only [u1, u2, u3, Bool.and_true, Bool.true_and, beq_iff_eq]
    by_cases here : s.saidChances.row = r
    · simp [here]
    · simp [here, Ne.symm here]
  · unfold vp8SaysContextEnd; simp only; split <;> rfl

theorem chances_ok (s : State) (c : Coder) :
    let y := allContexts any data (s, c)
    let rows := readChances data c
    y.2 = rows.2 ∧ rows.1.size = 96 ∧ Rows any s rows.1 y.1 := by
  refine steps_each (oneContext any data) (Rows any s) (fun i => readChanges data (updatesOf i) (usualOf i)) 96 (fun xs t c less h => ?_)
    { s with saidChances.row := 0 } c ⟨rfl, fun r i hr => by simp at hr, rfl⟩
  have start : Row t xs.size #[] { t with saidChanges.index := 0 } := ⟨h.row, rfl, fun k hk => by simp at hk, rfl, rfl⟩
  obtain ⟨g1, g2, g3⟩ := context_ok (any := any) (data := data) (s := t) less c start
  unfold oneContext vp8SaysChanges
  simp only
  generalize (List.range 11).foldl (fun x _ => oneChance any data x) ({ t with saidChanges.index := 0 }, c) = y at g1 g3 ⊢
  obtain ⟨u, d⟩ := y
  simp only at g1 g3 ⊢
  obtain ⟨e1, e2, e3⟩ := context_end (any := any) u
  refine ⟨g1, ?_, ?_, ?_⟩
  · rw [e1, g3.row]; simp
  · intro r i hr hi place
    have hr : r < xs.size + 1 := by simpa using hr
    rw [e2 r i (by omega) hi place, g3.row, Places.pushed]
    by_cases here : r = xs.size
    · subst here
      rw [ite_eq_left rfl, ite_eq_left rfl, g3.values i (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right here, g3.value]
      exact h.value r i (by omega) hi place
  · rw [e3, g3.same, h.same]

/-- The reader of levels finds a number by its kind, band and context. -/
theorem by_context (rows : Array (Array Nat)) (kind band context : Nat) (hk : kind < 4) (hb : band < 8) (hc : context < 3) :
    (byContext rows)[kind]![band]![context]! = rows[24 * kind + 3 * band + context]! := by
  unfold byContext
  rw [getElem!_pos _ kind (by simp [hk]), Array.getElem_map, Array.getElem_range, getElem!_pos _ band (by simp [hb]), Array.getElem_map, Array.getElem_range,
    getElem!_pos _ context (by simp [hc]), Array.getElem_map, Array.getElem_range]

/-- So the number at `any.chance` is that of the definition, in the way in which Vp8Same.lean asks for it. -/
theorem chance_right {s t : State} {rows : Array (Array Nat)} (h : Rows any s rows t) (all : rows.size = 96)
    (kind band context i : Nat) (hk : kind < 4) (hb : band < 8) (hc : context < 3) (hi : i < 11)
    (place : any.chance = (kind * 8 + band) * 64 + context * 16 + i) :
    t.saidChances.value = (byContext rows)[kind]![band]![context]![i]! := by
  rw [by_context rows kind band context hk hb hc]
  refine h.value _ i (by omega) hi ?_
  unfold ChanceAt
  rw [place, show (24 * kind + 3 * band + context) / 3 = kind * 8 + band by omega, show (24 * kind + 3 * band + context) % 3 = context by omega]
  omega

end Kotsubu.Spec.Vp8.HeaderSame
