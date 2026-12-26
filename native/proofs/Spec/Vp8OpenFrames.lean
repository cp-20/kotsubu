import Spec.Vp8FrameHeader
import Spec.Vp8Partitions

/-! # The open VP8 frame and the arguments to the level tables -/

namespace Kotsubu.Spec.Vp8.Places
namespace Opening

/-- The allocation includes an extra stride behind the three planes.
    Each color plane has eight rows at half stride per macroblock row. -/
theorem planes (room stride : Nat) :
    let u := (24 * room * stride + stride - stride) / 6 * 4
    u = 16 * room * stride ∧ u + u / 4 = 20 * room * stride := by
  simp only [Nat.mul_assoc]
  omega

theorem place (t : Tag) (keep : Nat) : layout t.width t.height keep = layoutOf t keep := by
  have kept : (min keep t.height + 15) / 16 = min ((t.height + 15) / 16) ((keep + 15) / 16) := by omega
  have stride : (16 * ((t.width + 15) / 16) + 63) / 64 * 64 + 64 = 64 * ((t.width + 63) / 64 + 1) := by omega
  have room (n : Nat) : 2 * (n + 2) = 2 * n + 4 := by omega
  simp only [layout, layoutOf, kept, stride, room]
  obtain ⟨hu, hv⟩ := planes (min ((t.height + 15) / 16) (2 * min ((t.height + 15) / 16) ((keep + 15) / 16) + 4))
    (64 * ((t.width + 63) / 64 + 1))
  rw [hv, hu]

theorem kinds (p : CoeffProbs) (size : p.size = 4) :
    ((Array.range 4).map fun k => (p[k]!, if k = 0 then 1 else 0)) = p.zip #[1, 0, 0, 0] := by
  have band : ∀ k : Nat, k < 4 → (if k = 0 then 1 else 0) = #[1, 0, 0, 0][k]! := by decide
  apply Array.ext (by simp [size])
  intro k hk _
  have lt : k < 4 := by simpa using hk
  rw [Array.getElem_map, Array.getElem_range, Array.getElem_zip,
    getElem!_pos p k (by omega), band k lt, getElem!_pos #[1, 0, 0, 0] k lt]

theorem tables (t : Tag) (keep : Nat) (h : Header) (d : Decoder) (files : List File)
    (valid : Updates.Valid h.coeffProbs) (few : Nat) :
    (openedOf t keep h d files).tableInputs few = tableInputsOf h files few := by
  simp only [openedOf, Opened.tableInputs, settingsOf, Partition.bytes, tableInputsOf, Updates.arrange _ valid]
  split
  · rfl
  · exact kinds _ valid.1

end Opening

theorem open_frames : OpenFrames := by
  intro f t keep data first d h files ds tag part start_ok head parts init
  obtain ⟨len, slice⟩ := first_part f data t tag part
  obtain ⟨initial, bytes, good, _, _⟩ := start_bools data first start_ok
  rw [HeaderSettings.together] at head
  obtain ⟨settings, ⟨modes, valid, count⟩, g, same⟩ := HeaderSettings.all data good bytes head
  obtain ⟨spans, _, _, _, _⟩ := token_partitions f _ _ files ds count parts init
  refine ⟨?_, same, g, modes, Updates.arrange _ valid, Updates.bytes _ valid, Opening.tables _ _ _ _ _ valid⟩
  unfold tagSize at spans
  have last : (settingsOf h).lastPart = h.partitions - 1 := rfl
  have got {α β : Type} {v : α} {k : α → Option β} : (some v >>= k) = k v := rfl
  delta vp8Open
  generalize readHeader = header, openParts = token at settings spans ⊢
  as_aux_lemma =>
    simp only [len, got, Span.data, slice, initial, settings, last, spans, Opening.place]
    rfl

/-- info: 'Kotsubu.Spec.Vp8.Places.open_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms open_frames

end Kotsubu.Spec.Vp8.Places
