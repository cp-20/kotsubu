import Spec.Vp8OpenFrames
import Spec.Vp8ModeRows
import Spec.Vp8FastModes

/-! # The opening and the modes of a complete VP8 frame

Use the intermediate states from the same successful read, including the
starts of the token partitions that supply the levels. -/

namespace Kotsubu.Spec.Vp8.Places

theorem headers_and_modes : HeadersAndModes := by
  intro f t keep frame tag read
  unfold readFrame at read
  obtain ⟨data, part, read⟩ := Plain.bind_ok read
  obtain ⟨first, init, read⟩ := Plain.bind_ok read
  obtain ⟨⟨h, d⟩, head, read⟩ := Plain.bind_ok read
  obtain ⟨⟨ms, e⟩, modes, read⟩ := Plain.bind_ok read
  obtain ⟨files, parts, read⟩ := Plain.bind_ok read
  obtain ⟨ds, starts, read⟩ := Plain.bind_ok read
  obtain ⟨levels, _, read⟩ := Plain.bind_ok read
  simp only [pure, Except.pure, Except.ok.injEq] at read
  subst frame
  obtain ⟨opened, same, good, valid, _⟩ :=
    open_frames f t keep data first d h files ds tag part init head parts starts
  obtain ⟨fit, slice⟩ := Plain.part_ok part
  unfold tagSize at fit
  obtain ⟨_, _, _, _, width, height, _⟩ := Plain.tag (by omega) tag
  obtain ⟨rows, _⟩ := mode_rows h ((t.width + 15) / 16) ((t.height + 15) / 16)
    d e ms (by omega) (by omega) valid good modes
  refine ⟨data, first, d, e, files, openedOf t keep h d files, part, init, head, modes, parts,
    opened, rfl, rfl, rfl, ?_⟩
  rw [same, ← slice] at rows
  exact rows

/-- info: 'Kotsubu.Spec.Vp8.Places.headers_and_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms headers_and_modes

end Kotsubu.Spec.Vp8.Places
