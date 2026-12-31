import Spec.JpegMeanAddress

/-! # From the DC vector observations to the MCU fields

Use the conditional relation checked at a stored word. The
bounds on actual means imply both of its range conditions,
including the predictor inherited from an earlier call. None
of the unused tail positions require a bounded source value. -/

namespace Kotsubu.Spec.Jpeg.MeanObserved
open SequentialBlock SequentialPredict SequentialOrder SequentialStrip MeanAddress

def bounded (r : Source) (per w x y n : Nat) :=
  ∀ j, j < n → ∀ i, i < per * per + 2 → range (r.levels y (offset per w (x + j) i) 0)

def wrote (p : State) (r : Source) (per w x y n : Nat) (tokens : List Nat) :=
  ∀ j, j < n → ∀ i, i < light per + 2 →
    let a := place per w (x + j) i
    let current := r.levels y a 0
    let old := base p r per w x y j i
    let side := if componentAt per i = 0 then 0 else 1
    ∃ t, tokens[j * (light per + 2) + i]? = some t ∧ r.raw y a = [t] ∧
      (range old → range current → MeanField.Says side t (current - old))

variable {per w x y n j i : Nat} {p : State} {r : Source} {tokens : List Nat}

theorem previous (size : per = 1 ∨ per = 2) (old : within p) (room : bounded r per w x y n)
    (mcu : j < n) (item : i < per * per + 2) : range (base p r per w x y j i) := by
  rw [value size old item, MeanOrder.prior]
  split
  · exact room j mcu (i - 1) (by omega)
  · rw [MeanChunk.before]
    split
    · exact old _
    · rename_i later
      have part : channel per i < 3 := by unfold channel; split <;> omega
      have positive : 0 < per * per := by rcases size with rfl | rfl <;> decide
      rw [MeanOrder.after, show x + j - 1 = x + (j - 1) from by omega]
      exact room (j - 1) (by omega) _ (by omega)

theorem field (size : per = 1 ∨ per = 2) (old : within p) (room : bounded r per w x y n)
    (seen : wrote p r per w x y n tokens) (mcu : j < n) (item : i < per * per + 2) :
    MeanOrder.field (MeanChunk.before p r per w x y j) r per w (x + j) y i ∧
      ∃ t, tokens[j * (per * per + 2) + i]? = some t ∧ r.raw y (offset per w (x + j) i) = [t] := by
  obtain ⟨t, placeOk, raw, result⟩ := seen j mcu i (by rw [blocks size]; exact item)
  have valid := result (previous size old room mcu item)
  rw [MeanAddress.address size, value size old item, component size item] at valid
  rw [MeanAddress.address size] at raw
  rw [blocks size] at placeOk
  have current := room j mcu i item
  exact ⟨⟨current, t, raw, valid current⟩, t, placeOk, raw⟩

theorem all (size : per = 1 ∨ per = 2) (old : within p) (room : bounded r per w x y n)
    (seen : wrote p r per w x y n tokens) : MeanChunk.all p r per w x y n :=
  fun _ mcu _ item => (field size old room seen mcu item).1
/-- info: 'Kotsubu.Spec.Jpeg.MeanObserved.previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms previous

/-- info: 'Kotsubu.Spec.Jpeg.MeanObserved.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms field

/-- info: 'Kotsubu.Spec.Jpeg.MeanObserved.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms all

end Kotsubu.Spec.Jpeg.MeanObserved
