import Spec.Vp8HeaderSettings

/-! # The settings after reading the compressed VP8 frame header -/

namespace Kotsubu.Spec.Vp8.Places
namespace HeaderSettings

/-- The program reads the first two flags at once. It also ignores the
    refresh flag after reading it, so its value can be a one-bit literal. -/
def grouped : Reader Header := do
  let _ ← literal 2
  let s ← optional updateSegmentation {}
  let f ← readFilter
  let log ← literal 2
  let q ← quantIndices
  let _ ← literal 1
  let p ← tokenProbUpdate
  let skip ← optional (some <$> literal 8) none
  return ⟨s, f.simple, f.level, f.sharpness, f.deltas, 2 ^ log, q, p, skip⟩

theorem together : frameHeader = grouped := by
  have one : literal 1 = (do let b ← flag; return b.toNat) := by
    simp [literal, flag, readBits, List.replicate_succ]
  have two : literal 2 = (do let a ← flag; let b ← flag; return 2 * a.toNat + b.toNat) := by
    simp [literal, flag, readBits, List.replicate_succ]
  simp only [frameHeader, grouped, readFilter, one, two, bind_assoc, pure_bind]

def valid (h : Header) : Prop :=
  (modeProbsOf h).valid ∧ Updates.Valid h.coeffProbs ∧ h.partitions ∈ [1, 2, 4, 8]

theorem correct (s : Segmentation) (f : Filter) (log : Nat) (q : QuantIndices)
    (p : CoeffProbs) (skip : Option Nat) :
    Settings.mk ⟨(Segment.store s).probs, skip⟩ (filters s f).1 (filters s f).2
      ((1 <<< log) - 1) (steps s q) p.flatten.flatten =
    settingsOf ⟨s, f.simple, f.level, f.sharpness, f.deltas, 2 ^ log, q, p, skip⟩ := by
  let h : Header := ⟨s, f.simple, f.level, f.sharpness, f.deltas, 2 ^ log, q, p, skip⟩
  have fs : filters s f = (f.simple, (Array.range 4).map fun i => #[limitsOf h i false, limitsOf h i true]) :=
    filters_eq h
  have qs : steps s q = (Array.range 4).map fun i => stepsOfHeader (h.steps i) := steps_eq h
  rw [fs, qs, Nat.shiftLeft_eq, Nat.one_mul]
  rfl

theorem settings_valid {s : Segmentation} (hs : Segment.valid s) (f : Filter) {log : Nat}
    (hl : log < 2 ^ 2) (q : QuantIndices) {p : CoeffProbs} (hp : Updates.Valid p)
    {skip : Option Nat} (hk : ∀ v ∈ skip, v < 256) :
    valid ⟨s, f.simple, f.level, f.sharpness, f.deltas, 2 ^ log, q, p, skip⟩ := by
  have allowed : ∀ n : Nat, n < 2 ^ 2 → 2 ^ n ∈ [1, 2, 4, 8] := by decide
  exact ⟨⟨hs, hk⟩, hp, allowed log hl⟩

theorem all (data : File) : Reads data grouped (readHeader data) settingsOf valid := by
  unfold grouped readHeader
  apply (Reads.bits 2).bind
  intro _ _
  apply Segment.read.bind
  intro s hs
  apply (filter_read s).bind
  intro f _
  apply (Reads.bits 2).bind
  intro log hl
  apply (steps_read s).bind
  intro q _
  apply (Reads.bits 1).bind
  intro _ _
  apply (Updates.reads data).bind
  intro p hp
  simp only [optional, bind_assoc]
  apply Reads.fair.bind
  intro hasSkip _
  cases hasSkip with
  | false =>
    simp only [given, id_eq, Bool.false_eq_true, ite_false, pure_bind]
    exact Reads.result (correct s f log q p none) (settings_valid hs f hl q hp (by simp))
  | true =>
    simp only [given, id_eq, ite_true, bind_map_left]
    apply (Reads.bits 8).bind
    intro v hv
    exact Reads.result (correct s f log q p (some v)) (settings_valid hs f hl q hp (by simpa using hv))

end HeaderSettings

theorem frame_header : FrameHeader := by
  intro d e h g read
  rw [HeaderSettings.together] at read
  obtain ⟨eq, ok, ge, hd⟩ := HeaderSettings.all d.data g rfl read
  exact ⟨eq, ge, hd, ok.1, Updates.bytes h.coeffProbs ok.2.1, ok.2.2⟩

/-- info: 'Kotsubu.Spec.Vp8.Places.frame_header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frame_header

end Kotsubu.Spec.Vp8.Places
