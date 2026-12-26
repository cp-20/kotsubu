import Spec.Vp8OpenFrames
import Spec.Vp8ModeRows
import Spec.Vp8FastModes

/-! # The opening and the modes of a complete VP8 frame

Use the intermediate states from the same successful read, including the
starts of the token partitions that supply the levels. -/

namespace Kotsubu.Spec.Vp8.Places

namespace Opening

theorem kinds_from_modes (w : Nat) (ms : Array MbHeader) :
    (rowsOf w ms).kind = fun i => levelKind ms[i]! := by
  funext i
  simp only [Rows.kind, rowsOf, Array.getElem?_map, getElem!_def]
  cases ms[i]? with
  | none => rfl
  | some m =>
    change (modesOf m).kind = levelKind m
    cases m with
    | mk _ _ y _ _ =>
      cases y with
      | none => rfl
      | some mode => cases mode <;> rfl

theorem initial_states {files : List File} {ds : List Decoder} (starts : files.mapM Decoder.start = .ok ds) :
    files = ds.map (·.data) ∧ ∀ d ∈ ds, (coderOf d).good ∧ Short d.data (coderOf d) 8 (2 ^ 63) := by
  induction files generalizing ds with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at starts
    subst ds
    simp
  | cons file files ih =>
    obtain ⟨d, rest, read, tail, rfl⟩ := Partition.map_cons starts
    obtain ⟨_, eq, good, _, short⟩ := start_bools file d read
    obtain ⟨same, later⟩ := ih tail
    refine ⟨by simp [eq, same], ?_⟩
    intro e he
    rcases List.mem_cons.mp he with rfl | mem
    · exact ⟨good, eq.symm ▸ short⟩
    · exact later e mem

theorem inputs {f data : File} {t : Tag} {keep : Nat} {frame : Frame} {first d e : Decoder}
    {files : List File} {ds : List Decoder} {o : Opened}
    (tag : readTag f = .ok t) (part : part f tagSize t.firstPartSize = .ok data)
    (init : Decoder.start data = .ok first) (head : frameHeader first = .ok (frame.header, d))
    (parts : tokenPartitions f (tagSize + t.firstPartSize) frame.header.partitions = .ok files)
    (starts : files.mapM Decoder.start = .ok ds)
    (read : readResidues frame.header frame.w frame.h frame.mbs ds.toArray = .ok frame.residues)
    (result : FrameResult f t keep frame d e files o) :
    LevelInputs f data frame first files ds o := by
  obtain ⟨initial, bytes, good, size, short⟩ := start_bools data first init
  obtain ⟨_, _, _, _, _, allowed⟩ := frame_header first d frame.header good head
  obtain ⟨_, len, slices, coders, _⟩ := token_partitions f _ _ files ds allowed parts starts
  obtain ⟨_, _, _, _, chances, small, _⟩ := open_frames f t keep data first d frame.header files ds tag part init head parts starts
  obtain ⟨sources, all⟩ := initial_states starts
  have pos : 0 < frame.header.partitions := by
    simp at allowed
    omega
  have last : o.settings.lastPart + 1 = frame.header.partitions := by
    rw [result.1]
    change frame.header.partitions - 1 + 1 = _
    omega
  have count : ds.toArray.size = o.settings.lastPart + 1 := by
    rw [last, ← len, sources, List.length_map]
    rfl
  have spans : o.levelData f = files.toArray := by
    unfold Opened.levelData
    rw [last, result.1]
    exact congrArg List.toArray slices
  refine ⟨bytes, initial, good, size, short, starts, last, last.symm ▸ allowed, count, by omega,
    (Partition.starts starts).2, ?_, fun d hd => (all d hd).2, spans, ?_, ?_, ?_, small, ?_, read⟩
  · intro k hk
    rw [getElem!_pos ds.toArray k hk]
    exact (all _ (List.mem_toArray.mp (Array.getElem_mem hk))).1
  · rw [spans, sources, List.map_toArray]
  · rw [spans, List.map_toArray, List.map_toArray, coders]
  · rw [result.1]
    exact chances
  · rw [result.2.2.2]
    exact kinds_from_modes _ _

theorem levels {f data : File} {t : Tag} {keep : Nat} {frame : Frame} {first d e : Decoder}
    {files : List File} {ds : List Decoder} {o : Opened}
    (result : FrameResult f t keep frame d e files o)
    (inputs : LevelInputs f data frame first files ds o) : FrameLevels f frame o := by
  have levels := levelRows_right frame.header frame.w frame.h frame.mbs ds.toArray frame.residues
    inputs.small inputs.positive inputs.good inputs.read
  unfold FrameLevels Opened.levels
  simp only [inputs.chances, inputs.kinds, result.2.1, result.2.2.1, inputs.initial]
  rw [inputs.sources]
  exact levels

end Opening

theorem headers_and_modes : HeadersAndModes := by
  intro f t keep frame tag read
  unfold readFrame at read
  obtain ⟨data, part, read⟩ := Plain.bind_ok read
  obtain ⟨first, init, read⟩ := Plain.bind_ok read
  obtain ⟨⟨h, d⟩, head, read⟩ := Plain.bind_ok read
  obtain ⟨⟨ms, e⟩, modes, read⟩ := Plain.bind_ok read
  obtain ⟨files, parts, read⟩ := Plain.bind_ok read
  obtain ⟨ds, starts, read⟩ := Plain.bind_ok read
  obtain ⟨levels, residues, read⟩ := Plain.bind_ok read
  simp only [pure, Except.pure, Except.ok.injEq] at read
  subst frame
  obtain ⟨opened, same, good, valid, _⟩ :=
    open_frames f t keep data first d h files ds tag part init head parts starts
  obtain ⟨fit, slice⟩ := Plain.part_ok part
  unfold tagSize at fit
  obtain ⟨_, _, _, _, width, height, _⟩ := Plain.tag (by omega) tag
  obtain ⟨rows, _⟩ := mode_rows h ((t.width + 15) / 16) ((t.height + 15) / 16)
    d e ms (by omega) (by omega) valid good modes
  rw [same, ← slice] at rows
  let frame : Frame := ⟨h, (t.width + 15) / 16, (t.height + 15) / 16, ms, levels⟩
  have result : FrameResult f t keep frame d e files (openedOf t keep h d files) := ⟨rfl, rfl, rfl, rows⟩
  have inputs := Opening.inputs (frame := frame) (d := d) (e := e) (keep := keep) tag part init head parts starts residues result
  exact ⟨data, first, d, e, files, ds, openedOf t keep h d files, part, init, head, modes, parts,
    opened, result, inputs, Opening.levels (frame := frame) (d := d) (e := e) (keep := keep) result inputs⟩

/-- info: 'Kotsubu.Spec.Vp8.Places.headers_and_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms headers_and_modes

end Kotsubu.Spec.Vp8.Places
