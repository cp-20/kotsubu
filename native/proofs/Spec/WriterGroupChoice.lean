import Spec.WriterGroupSearch

/-! # A choice of two WebP group runs

Each direction has its own remembered endpoint. Ties go to the row
above. A run shorter than eight writes a literal and remembers both
endpoints for the next search. -/

namespace Kotsubu.Spec.Writer.Followed.GroupChoice
open GroupSearch

structure Pick where
  ends : Nat → Int
  left : Bool
  run : Int

def pick (tiles : Tiles) (n across : Int) (fuel : Nat) (i : Int) (ends : Nat → Int) : Pick :=
  let a := inspect tiles n across fuel i (ends 0)
  let b := inspect tiles n 1 fuel i (ends 1)
  let best := if a.2 < b.2 then b.2 else a.2
  ⟨fun k => if k = 1 then b.1 else if k = 0 then a.1 else ends k,
    decide (a.2 < b.2), if best ≥ 8 then best else 0⟩

theorem endpoint (s : SameGroups.State) (fuel : Nat) :
    (SameGroups.run fuel s).«end» 0 =
      (inspect s.tiles s.n s.distance fuel s.i (s.«end» 0)).1 :=
  congrArg Prod.fst (searched s fuel)

theorem count (s : SameGroups.State) (fuel : Nat) :
    (SameGroups.run fuel s).result =
      (inspect s.tiles s.n s.distance fuel s.i (s.«end» 0)).2 :=
  congrArg Prod.snd (searched s fuel)

/-- No initial result or saved call state is needed. -/
theorem chosen (s : RunOfGroups.State) (fuel : Nat) :
    let r := RunOfGroups.run fuel s
    let p := pick s.tiles s.n s.across fuel s.i s.ends
    r.ends = p.ends ∧ r.far 0 = p.left.toNat ∧ r.result = p.run := by
  simp [RunOfGroups.run, pick, endpoint, count]

def advance (p : Pick) (i : Int) := i + if p.run ≠ 0 then p.run else 1
def distance (p : Pick) (across : Int) := if p.left then 1 else across

structure Ready (tiles : Tiles) (n across i : Int) (ends : Nat → Int) : Prop where
  above : Saved tiles n across i (ends 0)
  left : Saved tiles n 1 i (ends 1)

theorem start {tiles : Tiles} {n across : Int} (room : 0 ≤ n) :
    Ready tiles n across 0 (fun _ => 0) := by
  constructor <;> exact ⟨by omega, by omega, fun j lo hi => by omega⟩

structure Right (tiles : Tiles) (n across i : Int) (p : Pick) : Prop where
  length : p.run = 0 ∨ 8 ≤ p.run ∧ p.run ≤ 4096
  step : i < advance p i ∧ advance p i ≤ n
  next : Ready tiles n across (advance p i) p.ends
  copy : p.run ≠ 0 → distance p across ≤ i ∧
    ∀ j, i ≤ j → j < advance p i → same tiles j (distance p across)

theorem right {tiles : Tiles} {n across i : Int} {ends : Nat → Int}
    (ready : Ready tiles n across i ends) (wide : 1 ≤ across) (room : i < n) (fuel : Nat) :
    Right tiles n across i (pick tiles n across fuel i ends) := by
  let a := inspect tiles n across fuel i (ends 0)
  let b := inspect tiles n 1 fuel i (ends 1)
  obtain ⟨above, ma, ha, ra⟩ := valid fuel ready.above wide (by omega)
  obtain ⟨left, mb, hb, rb⟩ := valid fuel ready.left (by decide) (by omega)
  let p := pick tiles n across fuel i ends
  have beyond : p.ends 0 = a.1 ∧ p.ends 1 = b.1 := by simp [p, pick, a, b]
  have base : Ready tiles n across i p.ends := by
    refine ⟨?_, ?_⟩
    · rw [beyond.1]
      exact above
    · rw [beyond.2]
      exact left
  have each : p.run = 0 ∨ (8 ≤ p.run ∧ p.run ≤ 4096 ∧
      distance p across ≤ i ∧ ∃ e, Saved tiles n (distance p across) i e ∧ i + p.run ≤ e) := by
    by_cases choose : a.2 < b.2
    · have way : distance p across = 1 := by
        change (if decide (a.2 < b.2) then (1 : Int) else across) = _
        simp [choose]
      have size : p.run = if b.2 ≥ 8 then b.2 else 0 := by
        change (if (if a.2 < b.2 then b.2 else a.2) ≥ 8 then (if a.2 < b.2 then b.2 else a.2) else 0) = _
        rw [ite_eq_left choose]
      rw [way, size]
      split
      · rename_i long
        obtain ⟨enough, there⟩ := rb (show 0 < b.2 by omega)
        exact .inr ⟨long, hb, enough, b.1, left, there⟩
      exact .inl rfl
    · have way : distance p across = across := by
        change (if decide (a.2 < b.2) then (1 : Int) else across) = _
        simp [choose]
      have size : p.run = if a.2 ≥ 8 then a.2 else 0 := by
        change (if (if a.2 < b.2 then b.2 else a.2) ≥ 8 then (if a.2 < b.2 then b.2 else a.2) else 0) = _
        rw [ite_eq_right choose]
      rw [way, size]
      split
      · rename_i long
        obtain ⟨enough, there⟩ := ra (show 0 < a.2 by omega)
        exact .inr ⟨long, ha, enough, a.1, above, there⟩
      exact .inl rfl
  have moved : i < advance p i ∧ advance p i ≤ n := by
    unfold advance
    rcases each with zero | ⟨long, _, _, e, saved, fits⟩
    · simp only [zero, ne_eq, not_true_eq_false, ite_false]
      omega
    · have := saved.limits
      split <;> omega
  change Right tiles n across i p
  refine ⟨?_, moved, ⟨later base.above (Int.le_of_lt moved.1), later base.left (Int.le_of_lt moved.1)⟩, ?_⟩
  · rcases each with zero | ⟨lo, hi, _⟩
    exact .inl zero
    exact .inr ⟨lo, hi⟩
  · intro copy
    obtain ⟨_, _, enough, e, saved, fits⟩ := each.resolve_left copy
    refine ⟨enough, fun j lo hi => saved.right j lo ?_⟩
    change j < advance p i at hi
    rw [advance, ite_eq_left copy] at hi
    omega
/-- info: 'Kotsubu.Spec.Writer.Followed.GroupChoice.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms endpoint

/-- info: 'Kotsubu.Spec.Writer.Followed.GroupChoice.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Writer.Followed.GroupChoice.chosen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chosen

/-- info: 'Kotsubu.Spec.Writer.Followed.GroupChoice.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms start

/-- info: 'Kotsubu.Spec.Writer.Followed.GroupChoice.right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms right

end Kotsubu.Spec.Writer.Followed.GroupChoice
