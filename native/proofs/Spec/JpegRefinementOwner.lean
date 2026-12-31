import Spec.JpegACRebuild

/-! # Which block owns a JPEG refinement end

The slot ahead of a new sign can describe the preceding block
and several intervening blocks. A preceding block with a new sign
in the last position is already complete. In that case the run
starts with the first intervening block and can even be absent. -/

namespace Kotsubu.Spec.Jpeg.RefinementOwner
open ACNotes ACRecord ACCorrections

def length (full : Bool) (between : Nat) := if full then between else between + 1

def ending (full marked : Bool) (between : Nat) : RefineEnd.Kind :=
  if full then
    if between = 0 then .covered else .run between
  else if marked || between != 0 then .run (between + 1) else .packed

def quiet (bs : List Block) := ∀ b ∈ bs, b.signs = 0

variable {b : Block} {between : List Block}

theorem span (s : ACNotes.State) (has : 0 < b.signs) (none : quiet between) :
    let t := walk s (b :: between)
    t.index = s.index + 1 + b.signs ∧ t.pending = length b.full between.length ∧
      (t.plain = true ↔ between = [] ∧ b.full = false) := by
  obtain ⟨place, run, one⟩ := following s b has between none
  refine ⟨place, run.trans ?_, one⟩
  cases b.full <;> simp [length]

theorem record (s : ACNotes.State) (has : 0 < b.signs) (none : quiet between) :
    needed (walk s (b :: between)) = false ↔ between = [] ∧ b.full = false := by
  obtain ⟨place, _, one⟩ := span s has none
  have live : (walk s (b :: between)).index ≠ 0 := by omega
  simp [needed, live, one]

theorem selected (s : ACNotes.State) (marked : Bool) (has : 0 < b.signs)
    (none : quiet between) :
    choice (walk s (b :: between)) marked = ending b.full marked between.length := by
  have run := (span s has none).2.1
  have next := record s has none
  unfold choice
  rw [run]
  generalize needed (walk s (b :: between)) = need at next ⊢
  cases between <;> cases h : b.full <;> cases need <;> cases marked <;>
    simp [h, length, ending] at next ⊢

theorem atNext (run : Nat) (left : List Block) (marked : Bool) (has : 0 < b.signs)
    (none : quiet between) :
    let before := walk (beginAt run) left
    let now := walk (beginAt run) (left ++ b :: between)
    now.index = before.index + 1 + b.signs ∧ now.pending = length b.full between.length ∧
      choice now marked = ending b.full marked between.length := by
  dsimp only
  rw [after]
  have count := span (walk (beginAt run) left) has none
  exact ⟨count.1, count.2.1, selected _ _ has none⟩
/-- info: 'Kotsubu.Spec.Jpeg.RefinementOwner.span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms span

/-- info: 'Kotsubu.Spec.Jpeg.RefinementOwner.record' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms record

/-- info: 'Kotsubu.Spec.Jpeg.RefinementOwner.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms selected

/-- info: 'Kotsubu.Spec.Jpeg.RefinementOwner.atNext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms atNext

end Kotsubu.Spec.Jpeg.RefinementOwner
