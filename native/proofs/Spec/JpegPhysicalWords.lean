import Spec.JpegACFinish
import Spec.JpegEntries

/-! # A table entry at every observed JPEG word offset

Match words by position, even when several tokens have the same kind
or the buffer contains several copies of the same word. The prefix
and suffix may contain tokens from other squares. -/

namespace Kotsubu.Spec.Jpeg.PhysicalWords
open HeaderNames

def atWord (s : HeaderNames.Scan) (xs : List Input) (i x : Nat) :=
  ∃ t, xs[i]? = some t ∧ TokenBuffer.value s.mode t = x ∧
    Entries.names s t ∧ Entries.issued s (s.item t) ∧
    Passes.load s.bits s.mode x = Issued.word s.output (s.item t) ∧
    (Separated.first s.mode (s.item t)).extra.join .jpeg (Separated.rest s.mode (s.item t)) =
      ⟨t.meaning.plain, t.payload⟩

variable {s : HeaderNames.Scan} {xs left right : List Input} {raw : List Nat}

theorem offset {i : Nat} {t : Input} (here : xs[i]? = some t) (left right : List Input) :
    (left ++ xs ++ right)[left.length + i]? = some t := by
  obtain ⟨inside, _⟩ := List.getElem?_eq_some_iff.mp here
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left inside, here]

theorem all (header : SquareBytes.Tables s (left ++ xs ++ right))
    (fit : Events.fits s.mode (left ++ xs ++ right)) (seen : xs.map (TokenBuffer.value s.mode) = raw) :
    raw.length = xs.length ∧ ∀ i x, raw[i]? = some x →
      atWord s xs i x ∧ atWord s (left ++ xs ++ right) (left.length + i) x := by
  have record := (SquareBytes.accounted header fit).1
  rw [← seen]
  refine ⟨List.length_map _, ?_⟩
  intro i x here
  rw [List.getElem?_map] at here
  cases h : xs[i]? with
  | none => simp [h] at here
  | some t =>
    simp only [h, Option.map_some, Option.some.injEq] at here
    subst x
    have belongs := List.mem_of_getElem? h
    obtain ⟨name, issued, got, word⟩ := Entries.value (t := t) record (by simp [belongs])
    exact ⟨⟨t, h, rfl, name, issued, got, word⟩,
      ⟨t, offset h left right, rfl, name, issued, got, word⟩⟩

theorem sent (header : SquareBytes.Tables s (left ++ xs ++ right))
    (fit : Events.fits s.mode (left ++ xs ++ right)) (seen : xs.map (TokenBuffer.value s.mode) = raw)
    (w : Writer.Buffer) (tail : List UInt8) (back : List Bool) :
    (∀ i x, raw[i]? = some x → atWord s (left ++ xs ++ right) (left.length + i) x) ∧
    ACFinish.file s left right raw w tail back = SquareBytes.file s (left ++ xs ++ right) w tail back := by
  refine ⟨fun i x here => ((all header fit seen).2 i x here).2, ?_⟩
  rw [ACFinish.same seen left right w tail back]
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalWords.offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms offset

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalWords.all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms all

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalWords.sent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sent

end Kotsubu.Spec.Jpeg.PhysicalWords
