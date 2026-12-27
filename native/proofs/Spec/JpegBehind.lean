import Spec.JpegPlaces

/-! # What follows a square of a JPEG file doesn't matter

Our readers look at up to 64 bits at once. Behind the end of a segment, one of them finds zeros, one finds ones, and
both can find the next segment there. `behind` proves that this changes nothing: a square that ends inside of some
bits is the same wherever these bits are, whatever comes after them. -/

namespace Kotsubu.Spec.Jpeg.Places

/-- One bit, as in bitsAt -/
def bitAt (data : File) (i : Nat) : Nat := (highBit data i).toOption.getD 0

/-- Up to bit `stop`, `other` has the same bits, but `d` places further on. -/
def Alike (data other : File) (d stop : Nat) : Prop := ∀ i, i < stop → bitAt data i = bitAt other (i + d)

/-- The same state, but `d` places further on -/
def State.shift (s : State) (d : Nat) : State := { s with bit := s.bit + d }

theorem bitsAt_alike {data other : File} {d stop : Nat} (same : Alike data other d stop) (i n : Nat) (h : i + n ≤ stop) :
    bitsAt data i n = bitsAt other (i + d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have next := same (i + n) (by omega)
    unfold bitAt at next
    rw [bitsAt, bitsAt, ih (by omega), next, show i + n + d = i + d + n by omega]

theorem length_most (c : Code) (next : Nat) : length c next ≤ 17 := by
  unfold length
  cases e : ((List.range 16).map (· + 1)).find? (next < limit c ·) with
  | none => simp
  | some n =>
    have := List.mem_of_find?_eq_some e
    simp only [List.mem_map, List.mem_range] at this
    simp only [Option.getD_some]
    omega

/-- `length` finds the first length whose codes reach this far. -/
theorem length_first (c : Code) (next : Nat) (h : length c next ≤ 16) :
    1 ≤ length c next ∧ next < limit c (length c next) ∧ ∀ m, 1 ≤ m → m < length c next → ¬next < limit c m := by
  have found : ((List.range 16).map (· + 1)).find? (next < limit c ·) = some (length c next) := by
    unfold length at h ⊢
    cases e : ((List.range 16).map (· + 1)).find? (next < limit c ·) with
    | none => rw [e] at h; simp at h
    | some n => rfl
  have one : 1 ≤ length c next := by
    have := List.mem_of_find?_eq_some found
    simp only [List.mem_map, List.mem_range] at this
    omega
  refine ⟨one, by simpa using List.find?_some found, ?_⟩
  -- The least one of them would be the length.
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro m1 less hit
    have := length_eq c next m m1 (by omega) hit (fun k k1 km => ih k km k1 (by omega))
    omega

/-- A code only depends on its own bits. -/
theorem code_alike (c : Code) {data other : File} {d stop : Nat} (same : Alike data other d stop) (i : Nat)
    (short : length c (bitsAt data i 16) ≤ 16) (h : i + length c (bitsAt data i 16) ≤ stop) :
    length c (bitsAt other (i + d) 16) = length c (bitsAt data i 16) ∧
      value c (bitsAt other (i + d) 16) (length c (bitsAt data i 16)) = value c (bitsAt data i 16) (length c (bitsAt data i 16)) := by
  obtain ⟨one, hit, longer⟩ := length_first c _ short
  generalize length c (bitsAt data i 16) = n at *
  have front (m : Nat) (hm : m ≤ n) : bitsAt data i 16 / 2 ^ (16 - m) = bitsAt other (i + d) 16 / 2 ^ (16 - m) := by
    have a := bitsAt_prefix data i m (16 - m)
    have b := bitsAt_prefix other (i + d) m (16 - m)
    rw [show m + (16 - m) = 16 by omega] at a b
    rw [a, b, bitsAt_alike same i m (by omega)]
  constructor
  · apply length_eq c _ n one short
    · rw [below, ← front n (Nat.le_refl n), ← below]; exact hit
    · intro m m1 less
      rw [below, ← front m (by omega), ← below]; exact longer m m1 less
  · unfold value; rw [front n (Nat.le_refl n)]

theorem begin_alike (dc : Code) {data other : File} {d stop : Nat} (same : Alike data other d stop) (before : Int) (bit : Nat)
    (right : (begin dc data before bit).status ≠ .wrong) (h : (begin dc data before bit).bit ≤ stop) :
    begin dc other before (bit + d) = (begin dc data before bit).shift d := by
  have n16 : length dc (bitsAt data bit 16) ≤ 16 := by
    have most : length dc (bitsAt data bit 16) ≤ 17 := length_most dc _
    have : length dc (bitsAt data bit 16) ≠ 17 := by
      intro e; apply right; simp [begin, e]
    omega
  simp only [begin] at h
  obtain ⟨n_eq, v_eq⟩ := code_alike dc same bit n16 (by omega)
  simp only [begin, State.shift, n_eq, v_eq]
  rw [show bit + d + length dc (bitsAt data bit 16) = bit + length dc (bitsAt data bit 16) + d by omega,
    ← bitsAt_alike same _ _ h]
  congr 1
  omega

theorem step_wrong (ac : Code) (data : File) (s : State) (h : s.status = .wrong) : step ac data s = s := by
  unfold step; rw [ite_eq_left (by simp [h])]

theorem step_bit (ac : Code) (data : File) (s : State) : s.bit ≤ (step ac data s).bit := by
  unfold step
  dsimp only
  repeat' split
  all_goals first | exact Nat.le_refl _ | (dsimp only; omega)

theorem step_alike (ac : Code) {data other : File} {d stop : Nat} (same : Alike data other d stop) (s : State)
    (right : (step ac data s).status ≠ .wrong) (h : (step ac data s).bit ≤ stop) :
    step ac other (s.shift d) = (step ac data s).shift d := by
  by_cases running : s.status = .running
  · have n16 : length ac (bitsAt data s.bit 16) ≤ 16 := by
      have most : length ac (bitsAt data s.bit 16) ≤ 17 := length_most ac _
      have : length ac (bitsAt data s.bit 16) ≠ 17 := by
        intro e; apply right; unfold step; simp [running, e]
      omega
    have inside : s.bit + length ac (bitsAt data s.bit 16) ≤ stop := by
      revert right h
      unfold step
      dsimp only
      rw [ite_eq_right (by simp [running]), ite_eq_right (by omega)]
      repeat' split
      all_goals (dsimp only; intro right h; first | omega | exact absurd rfl right)
    obtain ⟨n_eq, v_eq⟩ := code_alike ac same s.bit n16 inside
    revert right h
    unfold step State.shift
    dsimp only
    simp only [running, ne_eq, not_true_eq_false, ite_false, n_eq, v_eq]
    rw [show s.bit + d + length ac (bitsAt data s.bit 16) = s.bit + length ac (bitsAt data s.bit 16) + d by omega]
    generalize length ac (bitsAt data s.bit 16) = n at *
    generalize value ac (bitsAt data s.bit 16) n = v at *
    have no17 : ¬n = 17 := by omega
    simp only [no17, ite_false]
    by_cases ends : v % 16 = 0 ∧ v / 16 < 15
    · simp only [ite_eq_left ends]; intros; trivial
    · simp only [ite_eq_right ends]
      by_cases bad : 64 < s.k + v / 16 + 1 ∨ (v % 16 = 0 ∧ s.k + v / 16 + 1 = 64) ∨ 10 < v % 16
      · simp only [ite_eq_left bad]; intro right; simp at right
      · simp only [ite_eq_right bad]
        intro _ h
        rw [← bitsAt_alike same _ _ h]
        congr 1
        omega
  · unfold step State.shift
    dsimp only
    rw [ite_eq_left running, ite_eq_left running]

theorem run_alike (ac : Code) {data other : File} {d stop : Nat} (same : Alike data other d stop) (m : Nat) (s : State)
    (right : (run ac data m s).status ≠ .wrong) (h : (run ac data m s).bit ≤ stop) :
    run ac other m (s.shift d) = (run ac data m s).shift d := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    have bits : ∀ m s, s.bit ≤ (run ac data m s).bit := by
      intro m
      induction m with
      | zero => intro s; exact Nat.le_refl _
      | succ m ih => intro s; exact Nat.le_trans (step_bit ac data s) (ih _)
    have stays : ∀ m (s : State), s.status = .wrong → (run ac data m s).status = .wrong := by
      intro m
      induction m with
      | zero => intro s hs; exact hs
      | succ m ih => intro s hs; rw [run, step_wrong ac data s hs]; exact ih s hs
    rw [run] at right h ⊢
    rw [step_alike ac same s (fun e => right (stays m _ e)) (Nat.le_trans (bits m _) h)]
    rw [ih _ right h, run]

/-- A square that is complete, and ends inside of the first `stop` bits, is the same with `other`: the same levels, the
    same number of codes, and the end `d` places further on. -/
theorem behind (dc ac : Code) {data other : File} {d stop : Nat} (same : Alike data other d stop) (before : Int) (bit m : Nat)
    (complete : (after dc ac data before bit m).status = .complete) (h : (after dc ac data before bit m).bit ≤ stop) :
    after dc ac other before (bit + d) m = (after dc ac data before bit m).shift d := by
  rw [after_eq] at complete h ⊢
  rw [after_eq]
  have bits : ∀ m (s : State), s.bit ≤ (run ac data m s).bit := by
    intro m
    induction m with
    | zero => intro s; exact Nat.le_refl _
    | succ m ih => intro s; exact Nat.le_trans (step_bit ac data s) (ih _)
  have right : (begin dc data before bit).status ≠ .wrong := by
    intro wrong
    have stays : ∀ m, run ac data m (begin dc data before bit) = begin dc data before bit := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [run, step_wrong ac data _ wrong]; exact ih
    rw [stays, wrong] at complete
    exact absurd complete (by decide)
  rw [begin_alike dc same before bit right (Nat.le_trans (bits m _) h)]
  exact run_alike ac same m _ (by rw [complete]; decide) h

/-- info: 'Kotsubu.Spec.Jpeg.Places.behind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms behind

end Kotsubu.Spec.Jpeg.Places
