import Spec.PngSame
import Spec.StreamCalls

/-! # The rows of a picture are made of what its stream says

PngReading.lean proves that the reader gives the right rows if the decompressor appends the first
bytes of the data. StreamCalls.lean proves that zlib_read() does this, if its caller keeps the
last bytes in front of the new ones. Here both are put together. The caller is the PNG reader:
its window is the one that the decompressor sees. -/

namespace Kotsubu.Spec.Png.Places.Machine

open Streams (Calls)

variable {w h bits : Nat} {plain direct : Bool} {ps : List Pass} {parts : Parts} {m : Machine}

/-- The window has everything from some byte on that the decompressor has appended, and at least the
    last 32,768 bytes, or all if there are fewer. No copy goes back further. -/
theorem history (run : Run w h bits plain direct ps parts m) :
    ∃ gone, gone ≤ parts.flatten.length ∧ m.window.data = parts.flatten.drop gone ∧
      (gone = 0 ∨ 32768 ≤ m.window.data.length) := by
  induction run with
  | begin => exact ⟨0, Nat.le_refl _, rfl, .inl rfl⟩
  | @receive parts m part _ ih =>
    obtain ⟨gone, inside, data, enough⟩ := ih
    refine ⟨gone, by simp only [List.flatten_append, List.length_append]; omega, ?_, ?_⟩
    · change m.window.data ++ part = _
      rw [data, List.flatten_append, List.drop_append_of_le_length inside]; simp
    · change _ ∨ 32768 ≤ (m.window.data ++ part).length
      rw [List.length_append]; omega
  | @slide parts m _ ih =>
    obtain ⟨gone, inside, data, enough⟩ := ih
    have size := congrArg List.length data
    rw [List.length_drop] at size
    have most : m.window.skip ≤ m.window.data.length - 32768 := Nat.min_le_left _ _
    refine ⟨gone + m.window.skip, ?_, ?_, ?_⟩
    · omega
    · simp only [slide, Window.slide]
      rw [← List.drop_drop, ← data]
    · simp only [slide, Window.slide, List.length_drop]
      omega
  | decode _ _ _ _ ih | copy _ _ _ _ _ ih | take _ _ ih | next _ _ _ _ _ _ _ _ ih => exact ih

/-- There is data for all rows of a picture that the definition can read. -/
theorem enough {l : Look} {compressed data : File} {stop : Nat} {image : Image}
    (inflated : inflate compressed 0 = .ok (data, stop)) (ok : l.image w h compressed = .ok image) :
    used w h (l.header.type.samples * l.header.depth) (passes l.header.interlaced) ≤ data.data.toList.length := by
  rw [Look.image, ReadFacts.bind_ok] at ok
  obtain ⟨pair, eq, ok⟩ := ok
  rw [inflated] at eq
  cases Except.ok.inj eq
  obtain ⟨found, rows, _⟩ := ReadFacts.bind_ok.mp ok
  exact (covered rows).1

/-- For every valid PNG image, the parts that the decompressor appends are those of `complete`, in
    whatever pieces the stream arrives and however many bytes each call gives. So the rows are
    those of the definition.

    The reader has no reason to refuse the data either. The stream never seems wrong. When the
    decompressor says that it is complete, no row lacks bytes. And when all of the stream has
    arrived, it is complete, or the decompressor can take another step. -/
theorem from_stream {l : Look} {got rest data : File} {stop : Nat} {image : Image} {s : Streams.State} (resizing : Bool)
    (inflated : inflate (got ++ rest) 0 = .ok (data, stop)) (ok : l.image w h (got ++ rest) = .ok image)
    (calls : Calls got s parts)
    (run : Run w h (l.header.type.samples * l.header.depth) plain direct (passes l.header.interlaced) parts m) :
    (m.finished w h (l.header.type.samples * l.header.depth) plain →
      (∀ x y, x < w → y < h →
        ((m.result plain).filter (writesAt ⟨w, h, l.header.interlaced, resizing⟩ x y)).length = 1) ∧
      display ⟨w, h, l.header.interlaced, resizing⟩ l (m.result plain) = image) ∧
    (s.status = .complete ∧ m.left ≤ m.pending.length ∨
      s.status = .running ∧ (rest = .empty →
        (Streams.step got s).status = .running ∨ (Streams.step got s).status = .complete)) := by
  have data' : unchecked (got ++ rest) 0 = .ok (data, stop - 4) := by
    unfold inflate at inflated
    obtain ⟨⟨all, behind⟩, eq, next⟩ := ReadFacts.bind_ok.mp inflated
    obtain ⟨_, _, next⟩ := ReadFacts.bind_ok.mp next
    obtain ⟨_, _, next⟩ := ReadFacts.bind_ok.mp next
    cases next
    simpa using eq
  obtain ⟨before, status⟩ := Streams.calls_statement got rest s parts data _ data' calls
  refine ⟨fun done => complete resizing inflated before ok run done, ?_⟩
  rcases status with ⟨over, all⟩ | runs
  · exact .inl ⟨over, never_waits run (by rw [all]; exact enough inflated ok)⟩
  · exact .inr runs

/-- info: 'Kotsubu.Spec.Png.Places.Machine.from_stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms from_stream

end Kotsubu.Spec.Png.Places.Machine
