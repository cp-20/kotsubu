import Spec.JpegMeanChunk

/-! # The addresses used by the progressive DC vector loops

DC_AT counts by two across the top and bottom brightness rows.
Each color plane follows all brightness rows. DC_BASE chooses
the previous brightness of the same group, the final value of
the preceding group, or the saved signed halfword. -/

namespace Kotsubu.Spec.Jpeg.MeanAddress
open SequentialPredict SequentialOrder SequentialStrip

def light (per : Nat) := if per = 2 then 4 else 1

def componentAt (per i : Nat) :=
  if i < light per ∨ i ≥ light per + 2 then 0 else i - light per + 1

def place (per w x i : Nat) :=
  if i ≥ light per then i * w + x
  else if per = 2 then 2 * (x + i / 2 * w) + i % 2 else x

def half (v : Int) := (v + 32768) % 65536 - 32768

def base (p : State) (r : Source) (per w x y j i : Nat) :=
  let c := componentAt per i
  if 0 < i ∧ i < light per then r.levels y (place per w (x + j) (i - 1)) 0
  else if j = 0 then half (p c)
  else r.levels y (place per w (x + j - 1) (light per - 1 + c)) 0

variable {per w x y j i c : Nat} {p : State} {r : Source}

theorem blocks (size : per = 1 ∨ per = 2) : light per = per * per := by
  rcases size with rfl | rfl <;> rfl

theorem component (size : per = 1 ∨ per = 2) (valid : i < per * per + 2) :
    componentAt per i = channel per i := by
  rw [componentAt, blocks size, channel]
  split <;> split <;> omega

theorem address (size : per = 1 ∨ per = 2) (w x i : Nat) :
    place per w x i = offset per w x i := by
  rcases size with rfl | rfl
  · by_cases h : i = 0
    · subst i
      simp [place, light, offset]
    · have pos : 1 ≤ i := by omega
      simp [place, light, offset, pos, h]
  · by_cases h : 4 ≤ i
    · simp [place, light, offset, h, Nat.not_lt.mpr h]
    · simp only [place, light, ite_true, ite_eq_right h, offset,
        show 2 * 2 = 4 from rfl, ite_eq_left (Nat.lt_of_not_ge h)]
      omega

theorem kept (old : within p) (c : Nat) : half (p c) = p c := by
  have h := old c
  unfold SequentialBlock.range at h
  unfold half
  omega

theorem value (size : per = 1 ∨ per = 2) (old : within p) (valid : i < per * per + 2) :
    base p r per w x y j i =
      MeanOrder.prior (MeanChunk.before p r per w x y j) r per w (x + j) y i := by
  dsimp only [base, MeanOrder.prior, MeanChunk.before, MeanOrder.after]
  rw [component size valid, blocks size, address size, address size, kept old]

theorem final (size : per = 1 ∨ per = 2) (part : c < 3) (active : 0 < j) :
    last p (MeanChunk.row r per w x y j) c =
      r.levels y (place per w (x + j - 1) (light per - 1 + c)) 0 := by
  rw [MeanChunk.carried p r size _ _ _ _ part, MeanChunk.before,
    ite_eq_right (Nat.ne_of_gt active), MeanOrder.after, blocks size, address size]
/-- info: 'Kotsubu.Spec.Jpeg.MeanAddress.blocks' does not depend on any axioms -/
#guard_msgs in #print axioms blocks

/-- info: 'Kotsubu.Spec.Jpeg.MeanAddress.component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms component

/-- info: 'Kotsubu.Spec.Jpeg.MeanAddress.address' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms address

/-- info: 'Kotsubu.Spec.Jpeg.MeanAddress.kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms kept

/-- info: 'Kotsubu.Spec.Jpeg.MeanAddress.value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms value

/-- info: 'Kotsubu.Spec.Jpeg.MeanAddress.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms final

end Kotsubu.Spec.Jpeg.MeanAddress
