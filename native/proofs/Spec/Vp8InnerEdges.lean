import Spec.Vp8Places
import Spec.Vp8Transform

/-! # The edges inside of a macroblock

The filter smooths them if any block has levels (15.1). Our reader looks at something else: which
blocks change their samples. For the block of first levels, that is only the same if one of the
numbers that it gives to the other blocks isn't zero. This is so because its steps are at least 8.
The transform divides by 8 at the end, and 16 zeros behind that need smaller numbers before it. -/

namespace Kotsubu.Spec.Vp8.Places

/-- The levels of a block aren't all zero, if there are any. -/
theorem level_there {data : File} {p : Array Nat} {c d : Coder} {a : Option Int} (h : level data p true c = (a, d)) : a ≠ none := by
  intro none
  subst none
  unfold level at h
  simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false] at h
  repeat' split at h
  all_goals simp_all

theorem some_level {probs : Array (Array (Array Nat))} (hp : small probs) (n : Nat) {context : Nat} {afterZero : Bool} {d e : Decoder} {levels : Levels}
    (g : (coderOf d).good) (h : readLevels probs n context afterZero d = .ok (levels, e)) :
    levels.length ≤ n ∧ (levels = [] → afterZero = false) ∧ (levels ≠ [] → ∃ i, i < levels.length ∧ levels.getD i 0 ≠ 0) := by
  induction n generalizing context afterZero d levels with
  | zero =>
    cases afterZero
    · simp only [readLevels, rule, Bool.not_false, ite_true, bind, StateT.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · simp [readLevels, rule, bind, StateT.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift] at h
  | succ n ih =>
    rw [readLevels] at h
    simp only [bind, StateT.bind, Except.bind] at h
    cases hl : readLevel probs[coeffBands[15 - n]!]![context]! afterZero d with
    | error f => simp [hl] at h
    | ok r =>
      obtain ⟨x, m⟩ := r
      simp only [hl] at h
      have one := level_ok (fun i => hp _ _ i) g rfl hl
      cases x with
      | none =>
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simp, fun _ => ?_, by simp⟩
        cases afterZero
        · rfl
        · exact absurd rfl (level_there one.1)
      | some x =>
        simp only [StateT.bind, bind, Except.bind] at h
        cases hr : readLevels probs n (min x.natAbs 2) (decide (x = 0)) m with
        | error f => simp [hr] at h
        | ok r =>
          obtain ⟨others, o⟩ := r
          simp only [hr, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have next := ih one.2.1 hr
          refine ⟨by simp only [List.length_cons]; omega, by simp, fun _ => ?_⟩
          by_cases zero : x = 0
          · have more : others ≠ [] := fun none => by simpa [zero] using next.2.1 none
            obtain ⟨i, less, other⟩ := next.2.2 more
            exact ⟨i + 1, by simp only [List.length_cons]; omega, by simpa using other⟩
          · exact ⟨0, by simp, by simpa using zero⟩

theorem members (a b c d : Int) (P : Int → Prop) : (∀ v ∈ wht1 a b c d, P v) ↔ P (a + d + (b + c)) ∧ P (b - c + (a - d)) ∧ P (a + d - (b + c)) ∧ P (a - d - (b - c)) := by
  simp [wht1]

theorem small_row (a b c d : Int) (h : ∀ v ∈ wht1 a b c d, (v + 3) >>> 3 = 0) :
    (-4 ≤ a ∧ a ≤ 4) ∧ (-4 ≤ b ∧ b ≤ 4) ∧ (-4 ≤ c ∧ c ≤ 4) ∧ (-4 ≤ d ∧ d ≤ 4) := by
  rw [members] at h
  simp only [Int.shiftRight_eq_div_pow] at h
  omega

theorem small_column (a b c d : Int) (h : ∀ v ∈ wht1 a b c d, -4 ≤ v ∧ v ≤ 4) :
    (-4 ≤ a ∧ a ≤ 4) ∧ (-4 ≤ b ∧ b ≤ 4) ∧ (-4 ≤ c ∧ c ≤ 4) ∧ (-4 ≤ d ∧ d ≤ 4) := by
  rw [members] at h
  omega

/-- The passes of the transform, without the rule about 16 bits -/
def middle (input : Array Int) : Array Int :=
  let columns := (List.range 4).map fun x => wht1 input[x]! input[4 + x]! input[8 + x]! input[12 + x]!
  Array.ofFn fun k : Fin 16 => columns[k.val % 4]![k.val / 4]!

def outputOf (middle : Array Int) : List Int :=
  ((List.range 4).flatMap fun y => wht1 middle[4 * y]! middle[4 * y + 1]! middle[4 * y + 2]! middle[4 * y + 3]!).map fun (v : Int) => (v + 3) >>> 3

theorem passes {input out : Array Int} (h : inverseWht input = .ok out) :
    out = (outputOf (middle input)).toArray := by
  change (fits input >>= fun _ => fits (middle input) >>= fun _ => pure (outputOf (middle input)).toArray) = .ok out at h
  generalize (outputOf (middle input)).toArray = result at h ⊢
  generalize fits input = first at h
  generalize fits (middle input) = second at h
  cases first <;> cases second <;> simp [bind, Except.bind, pure, Except.pure] at h
  exact h.symm

theorem middle_at (input : Array Int) (x y : Nat) (hx : x < 4) (hy : y < 4) :
    (middle input)[4 * y + x]! = (wht1 input[x]! input[4 + x]! input[8 + x]! input[12 + x]!)[y]! := by
  have less : 4 * y + x < 16 := by omega
  have a : (4 * y + x) % 4 = x := by omega
  have b : (4 * y + x) / 4 = y := by omega
  simp only [middle, getElem!_def, Array.getElem?_ofFn, less, dite_true, a, b, List.getElem?_map, List.getElem?_range hx, Option.map_some]

/-- If all 16 numbers behind the transform are zero, those before it are small. -/
theorem zeros_from_small {input out : Array Int} (h : inverseWht input = .ok out) (zero : ∀ i : Nat, i < 16 → out[i]! = 0) :
    ∀ i : Nat, i < 16 → -4 ≤ input[i]! ∧ input[i]! ≤ 4 := by
  have out_eq := passes h
  have rows : ∀ y : Nat, y < 4 → ∀ v ∈ wht1 (middle input)[4 * y]! (middle input)[4 * y + 1]! (middle input)[4 * y + 2]! (middle input)[4 * y + 3]!, (v + 3) >>> 3 = 0 := by
    intro y hy v hv
    have inside : (v + 3) >>> 3 ∈ out := by
      rw [out_eq, outputOf]
      simp only [List.mem_toArray, List.mem_map, List.mem_flatMap, List.mem_range]
      exact ⟨v, ⟨y, hy, hv⟩, rfl⟩
    have size : out.size = 16 := by rw [out_eq]; simp [outputOf, wht1, List.range, List.range.loop]
    obtain ⟨i, less, e⟩ := Array.mem_iff_getElem.mp inside
    have := zero i (by omega)
    rw [getElem!_pos out i less, e] at this
    exact this
  have between : ∀ x y : Nat, x < 4 → y < 4 → -4 ≤ (middle input)[4 * y + x]! ∧ (middle input)[4 * y + x]! ≤ 4 := by
    intro x y hx hy
    have := small_row _ _ _ _ (rows y hy)
    match x, hx with
    | 0, _ => exact this.1
    | 1, _ => exact this.2.1
    | 2, _ => exact this.2.2.1
    | 3, _ => exact this.2.2.2
  have columns : ∀ x : Nat, x < 4 → _ := fun x hx => small_column input[x]! input[4 + x]! input[8 + x]! input[12 + x]! (by
    intro v hv
    obtain ⟨y, less, e⟩ := List.mem_iff_getElem.mp hv
    have four : y < 4 := by simpa [wht1] using less
    have := between x y hx four
    rw [middle_at input x y hx four, getElem!_pos _ y less, e] at this
    exact this)
  intro i hi
  have := columns (i % 4) (by omega)
  have place : i = i % 4 ∨ i = 4 + i % 4 ∨ i = 8 + i % 4 ∨ i = 12 + i % 4 := by omega
  rcases place with e | e | e | e <;> rw [e]
  · exact this.1
  · exact this.2.1
  · exact this.2.2.1
  · exact this.2.2.2

set_option maxRecDepth 4000 in
/-- The steps of the block of first levels are at least 8 in every file. -/
theorem second_steps (h : Header) (segment : Nat) : 8 ≤ (h.steps segment).secondMean ∧ 8 ≤ (h.steps segment).secondWaves := by
  have means : ∀ i : Nat, i < 128 → 4 ≤ meanSteps[i]! := by decide
  refine ⟨?_, ?_⟩
  · simp only [Header.steps]
    refine Nat.mul_le_mul (Nat.le_refl 2) (means _ ?_)
    omega
  · simp only [Header.steps]; omega

/-- If the definition reads any level for the block of first levels, one of the 16 numbers behind its transform isn't zero.
    So the filter smooths the inner edges of the same macroblocks if it looks at these numbers. -/
def InnerEdges : Prop :=
  ∀ (probs : Array (Array (Array Nat))) (d e : Decoder) (context : Nat) (levels : Levels) (dc ac : Nat) (out : Array Int),
    small probs → (coderOf d).good → 8 ≤ dc → 8 ≤ ac → readLevels probs 16 context false d = .ok (levels, e) →
    inverseWht (Block.of 0 levels dc ac).products = .ok out →
    ((∃ i : Nat, i < 16 ∧ out[i]! ≠ 0) ↔ levels ≠ [])

/-- The same for any levels, if one of them isn't zero unless there are none -/
theorem inner_edges_of {levels : Levels} (known : levels ≠ [] → ∃ i, i < 16 ∧ levels.getD i 0 ≠ 0) {dc ac : Nat} (hdc : 8 ≤ dc) (hac : 8 ≤ ac) {out : Array Int}
    (transformed : inverseWht (Block.of 0 levels dc ac).products = .ok out) : (∃ i : Nat, i < 16 ∧ out[i]! ≠ 0) ↔ levels ≠ [] := by
  have product (k : Nat) (hk : k < 16) : (Block.of 0 levels dc ac).products[k]! = levels.getD (zigzag.toList.idxOf k) 0 * ((if k = 0 then dc else ac : Nat) : Int) := by
    simp [Block.products, Block.of, Block.step, getElem!_def, hk]
  constructor
  · intro ⟨i, hi, other⟩ none
    subst none
    apply other
    have all : (Block.of 0 [] dc ac).products = Array.ofFn fun _ : Fin 16 => (0 : Int) := by
      apply Array.ext <;> simp [Block.products, Block.of]
    rw [all] at transformed
    have zeros : ∀ i : Nat, i < 16 → (outputOf (middle (Array.ofFn fun _ : Fin 16 => (0 : Int)))).toArray[i]! = 0 := by decide
    rw [passes transformed]
    exact zeros i hi
  · intro any
    obtain ⟨n, less, other⟩ := known any
    refine Classical.byContradiction fun none => ?_
    have zero : ∀ i : Nat, i < 16 → out[i]! = 0 := fun i hi => Classical.byContradiction fun e => none ⟨i, hi, e⟩
    have place : ∀ n : Nat, n < 16 → zigzag[n]! < 16 ∧ zigzag.toList.idxOf zigzag[n]! = n := by decide
    obtain ⟨hk, back⟩ := place n (by omega)
    have := zeros_from_small transformed zero zigzag[n]! hk
    rw [product _ hk, back] at this
    generalize levels.getD n 0 = level at this other
    split at this
    · rcases Int.lt_or_gt_of_ne other with neg | pos
      · have := Int.mul_le_mul_of_nonneg_right (show level ≤ -1 by omega) (show (0 : Int) ≤ (dc : Int) by omega); omega
      · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ level by omega) (show (0 : Int) ≤ (dc : Int) by omega); omega
    · rcases Int.lt_or_gt_of_ne other with neg | pos
      · have := Int.mul_le_mul_of_nonneg_right (show level ≤ -1 by omega) (show (0 : Int) ≤ (ac : Int) by omega); omega
      · have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ level by omega) (show (0 : Int) ≤ (ac : Int) by omega); omega

theorem inner_edges : InnerEdges := by
  intro probs d e context levels dc ac out hp g hdc hac h transformed
  have known := some_level hp 16 g h
  exact inner_edges_of (fun any => let ⟨i, less, other⟩ := known.2.2 any; ⟨i, by omega, other⟩) hdc hac transformed

/-- info: 'Kotsubu.Spec.Vp8.Places.inner_edges' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inner_edges

end Kotsubu.Spec.Vp8.Places
