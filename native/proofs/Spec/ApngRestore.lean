import Spec.ApngCopyFollowed
import Spec.AnimationDisplay

/-! # When an APNG reader needs a saved rectangle

The search for a temporary frame starts with the first chunk.
If it finishes without asking for memory, no frame in the
definition can require a previous rectangle to be restored. -/

namespace Kotsubu.Spec.Png.Moving.Backup

open CopyFollowed
open GifPlaces (ok_bind byte_ok)
open _root_.Kotsubu.Spec.Png.Places (big32 nameAt)

variable {file : File} {cs : List Chunk} {step : Step} {m : Movie}

/-- A search that returned zero. A complete chunk contributes its
    own length, including the length field, name and CRC. -/
inductive Missing (file : File) : Nat → Prop
  | short {i} (stop : file.size < i + 12 + big32 file i) : Missing file i
  | next {i} (fit : i + 12 + big32 file i ≤ file.size)
      (skip : apngCopyBackup default default (nameAt file i) (big32 file i)
        (if big32 file i = 26 then (file.get! (i + 32)).toNat else 0) = 0)
      (more : Missing file (i + 12 + big32 file i)) : Missing file i

theorem Missing.not_previous {i steps : Nat} (pass : Missing file i)
    (read : chunks file steps i = .ok cs) :
    ∀ c ∈ cs, isFrame c = true → c.data.size = 26 → (c.data.get! 24).toNat ≠ 2 := by
  induction steps generalizing cs i with
  | zero => contradiction
  | succ steps ih =>
    rw [chunks] at read
    obtain ⟨c, head, read⟩ := ok_bind read
    have here := sees head
    have size := here.size
    have room := here.inside
    cases pass with
    | short stop => omega
    | next _ skip more =>
      have first : isFrame c = true → c.data.size = 26 → (c.data.get! 24).toNat ≠ 2 := by
        intro frame size' gone
        have dispose : (file.get! (i + 32)).toNat = 2 := by
          rw [here.bytes 24 (by omega)] at gone
          exact gone
        rw [here.frame.mp frame, ← size, size', ite_eq_left rfl, dispose] at skip
        contradiction
      split at read
      · cases read
        simpa only [List.mem_singleton, forall_eq] using first
      · obtain ⟨tail, rest, read⟩ := ok_bind read
        cases read
        rw [← size] at more
        intro other mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact first
        · exact ih more rest other mem

theorem restore_code {l : Look} {first : Bool} {g : File}
    (read : frame l first g cs = .ok step) (restore : step.after = .restore) :
    (g.get! 24).toNat = 2 := by
  have flag := (display read).2.2
  have allowed : (g.get! 24).toNat ≤ 2 := by
    unfold frame at read
    obtain ⟨_, _, read⟩ := ok_bind read
    obtain ⟨_, _, read⟩ := ok_bind read
    obtain ⟨_, _, read⟩ := ok_bind read
    obtain ⟨_, _, read⟩ := ok_bind read
    obtain ⟨_, _, read⟩ := ok_bind read
    obtain ⟨_, _, read⟩ := ok_bind read
    obtain ⟨_, _, read⟩ := ok_bind read
    obtain ⟨_, _, read⟩ := ok_bind read
    obtain ⟨_, _, read⟩ := ok_bind read
    obtain ⟨way, readWay, read⟩ := ok_bind read
    obtain ⟨inside, value⟩ := byte_ok readWay
    have same : (g.get! 24).toNat = way := by
      rw [ReadFacts.get_at inside]
      simpa [_root_.Kotsubu.Spec.Places.at0, inside] using value
    rw [same]
    dsimp only at read
    split at read
    all_goals obtain ⟨_, code, _⟩ := ok_bind read
    case h_4 => cases code
    all_goals omega
  rw [restore, afterFrame] at flag
  split at flag
  · contradiction
  · split at flag
    · contradiction
    · omega

/-- A frame asking for restoration forces has_temporary_frame to
    find a control before the end of the input. -/
theorem requested (valid : readPng file = .ok m) (animated : m.animated = true)
    {n : Nat} (showing : m.steps[n]? = some step) (restore : step.after = .restore) :
    ¬ Missing file 8 := by
  intro pass
  obtain ⟨chunks', _, all, _, _, _, _, _, _, moves⟩ := file_ok valid animated
  obtain ⟨_, _, _, len, each⟩ := animation_ok moves
  have inside : n < m.steps.length := by
    by_cases bad : n < m.steps.length
    · exact bad
    rw [List.getElem?_eq_none (by omega)] at showing
    contradiction
  obtain ⟨c, get⟩ : ∃ c, (chunks'.filter isFrame)[n]? = some c :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨mem, control⟩ := List.mem_filter.mp (List.mem_of_getElem? get)
  obtain ⟨shown, _, _, atStep, read⟩ := each n c get
  rw [showing] at atStep
  cases atStep
  exact pass.not_previous all c mem control (frame_ok read).1 (restore_code read restore)

end Kotsubu.Spec.Png.Moving.Backup
