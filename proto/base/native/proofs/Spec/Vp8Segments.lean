import Spec.Vp8Probabilities

/-! # Segments of the VP8 frame header

The first two flags after segmentation is enabled control independent
parts of the header. A frame can carry the map without changing the
numbers for any of the four segments, or the numbers without the map. -/

namespace Kotsubu.Spec.Vp8.Places

namespace Reads

variable {data : File}

theorem fair : Reads data flag (decision data 128) id (fun _ => True) :=
  bit (by decide)

theorem delta (n : Nat) :
    Reads data (optional (signed n) 0) (nextSigned data n) id (fun _ => True) := by
  unfold optional nextSigned
  apply fair.bind
  intro use _
  cases use
  · exact result rfl trivial
  · simp only [id_eq, Bool.not_true, Bool.false_eq_true, ite_false, given, ite_true, signed]
    apply (bits n).bind
    intro value _
    apply fair.bind
    exact fun _ _ => result rfl trivial

theorem repeat_read {α : Type} {r : Reader α} {p : StateM Coder α} {valid : α → Prop}
    (n : Nat) (ok : Reads data r p id valid) :
    Reads data (repeated n r) ((Array.range n).mapM fun _ => p) id (Sized n valid) := by
  have same : repeated n r = ((Array.range n).mapM fun _ => r) := by
    simp [repeated, Array.mapM_eq_mapM_toList]
  rw [same]
  simpa only [Array.size_range] using
    (Reads.array (r := fun _ => r) (p := fun _ => p) (Array.range n) (fun _ _ => ok))

end Reads

namespace Segment

variable {data : File}

def store (s : Segmentation) : Segments :=
  ⟨s.probs, s.absolute, s.quantizer, s.filterLevel⟩

def valid (s : Segmentation) : Prop := ∀ p ∈ s.probs, Sized 3 (· < 256) p

theorem byte : Reads data (optional (literal 8) 255)
    (do if ← decision data 128 then nextBits data 8 else return 255) id (· < 256) := by
  unfold optional
  apply Reads.fair.bind
  intro use _
  cases use
  · exact Reads.result rfl (by decide)
  · exact Reads.bits 8

/-- The map is independent of the features. Without it, all macroblocks
    use segment zero and there are no segment probabilities. -/
theorem map (hasMap : Bool) (s : Segmentation) (empty : s.probs = none) :
    Reads data
      (do let probs ← given hasMap (some <$> repeated 3 (optional (literal 8) 255)) none
          return { s with probs })
      (do if !hasMap then return store s
          let probs ← (Array.range 3).mapM fun _ => do
            if ← decision data 128 then nextBits data 8 else return 255
          return { store s with probs := some probs })
      store valid := by
  cases hasMap with
  | false =>
    simp only [given, Bool.false_eq_true, ite_false, pure_bind, Bool.not_false, ite_true]
    exact Reads.result (by simp [store, empty]) (by simp [valid])
  | true =>
    simp only [given, ite_true, bind_map_left, Bool.not_true, Bool.false_eq_true, ite_false]
    apply (Reads.repeat_read 3 byte).bind
    intro probs hp
    exact Reads.result rfl (by simpa [valid] using hp)

theorem read : Reads data (optional updateSegmentation {}) (readSegments data) store valid := by
  unfold optional readSegments
  apply Reads.fair.bind
  intro enabled _
  cases enabled with
  | false => exact Reads.result rfl (by simp [valid])
  | true =>
    simp only [given, ite_true, id_eq, Bool.not_true, Bool.false_eq_true, ite_false, updateSegmentation]
    apply Reads.fair.bind
    intro hasMap _
    apply Reads.fair.bind
    intro hasData _
    cases hasData with
    | false =>
      simp only [id_eq, Bool.false_eq_true, ite_false, pure_bind]
      exact map hasMap {} rfl
    | true =>
      simp only [id_eq, ite_true, updateSegmentation.segmentFeatureData, bind_assoc, pure_bind]
      apply Reads.fair.bind
      intro absolute _
      apply (Reads.repeat_read 4 (Reads.delta 7)).bind
      intro step _
      apply (Reads.repeat_read 4 (Reads.delta 6)).bind
      intro level _
      exact map hasMap ⟨none, absolute, step, level⟩ rfl

end Segment

theorem read_segments : ReadSegments := by
  intro d e s g h
  obtain ⟨eq, _, ge, hd⟩ := Segment.read g rfl h
  exact ⟨eq, ge, hd⟩

/-- info: 'Kotsubu.Spec.Vp8.Places.read_segments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read_segments

end Kotsubu.Spec.Vp8.Places
