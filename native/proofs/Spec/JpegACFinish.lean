import Spec.JpegACFinal
import Spec.JpegSquareBytes

/-! # Reading the pending run from the bytes of its stored words

The caller supplies the pending count and the actual one or two
words recorded at end_run. Other tokens are allowed on both sides.
Write these words in the scan's byte order before looking up their
kinds, and remove JPEG byte stuffing before reading the end code. -/

namespace Kotsubu.Spec.Jpeg.ACFinish
open Writer Coefficient

def encoded (m a b n : Nat) :=
  if m = 2 then RunToken.says 2 a n ∧ n ≤ 32767 else ACFinal.says a b n

def words (m a b : Nat) := if m = 2 then [a] else ACFinal.stored a b

def file (s : HeaderNames.Scan) (left right : List HeaderNames.Input) (raw : List Nat)
    (w : Writer.Buffer) (tail : List UInt8) (back : List Bool) :=
  let data := TokenBuffer.buffer s.mode left ++ raw.flatMap (TokenBuffer.put s.mode) ++
    TokenBuffer.buffer s.mode right
  Entropy.finish (Entropy.send s (data ++ tail) (left.length + raw.length + right.length) w) back

theorem range {m a b n} (h : encoded m a b n) : 0 < n ∧ n ≤ 32767 := by
  unfold encoded at h
  split at h
  next => exact ⟨RunToken.positive h.1, h.2⟩
  next => exact ⟨(ACFinal.bounds h).1, (ACFinal.bounds h).2.1⟩

theorem stored {m a b n} (mode : m = 1 ∨ m = 2) (h : encoded m a b n) :
    (Events.run m n).map (TokenBuffer.value m) = words m a b := by
  rcases mode with rfl | rfl
  · exact ACFinal.both h
  · change RunToken.says 2 a n ∧ n ≤ 32767 at h
    rw [RunToken.single h.1 (.inr ⟨rfl, h.2⟩), List.map_singleton, RunToken.packed h.1]
    rfl

theorem bytes (m : Nat) (xs : List HeaderNames.Input) :
    (xs.map (TokenBuffer.value m)).flatMap (TokenBuffer.put m) = TokenBuffer.buffer m xs := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, List.flatMap_cons, ih]
    rfl

theorem same {s : HeaderNames.Scan} {xs : List HeaderNames.Input} {raw : List Nat}
    (agree : xs.map (TokenBuffer.value s.mode) = raw)
    (left right : List HeaderNames.Input) (w : Writer.Buffer) (tail : List UInt8) (back : List Bool) :
    file s left right raw w tail back = SquareBytes.file s (left ++ xs ++ right) w tail back := by
  rw [← agree]
  simp only [file, bytes, List.length_map, SquareBytes.file, List.length_append,
    TokenBuffer.buffer, List.flatMap_append]

theorem entry {s : HeaderNames.Scan} {a b n left right}
    (mode : s.mode = 1 ∨ s.mode = 2) (h : encoded s.mode a b n)
    (header : SquareBytes.Tables s (left ++ Events.run s.mode n ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right) :
    ∀ x ∈ words s.mode a b, ∃ t ∈ Events.run s.mode n, TokenBuffer.value s.mode t = x ∧
      Entries.names s t ∧ Entries.issued s (s.item t) ∧
      Passes.load s.bits s.mode x = Issued.word s.output (s.item t) := by
  obtain ⟨pos, bound⟩ := range h
  have record := (SquareBytes.accounted header
    (Events.append (Events.append before (Events.run_fits mode pos bound)) after)).1
  rw [← stored mode h]
  intro x hx
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hx
  obtain ⟨name, issued, got, _⟩ := Entries.value (t := t) record (by simp [ht])
  exact ⟨t, ht, rfl, name, issued, got⟩

theorem read {s : HeaderNames.Scan} {a b n left right}
    (scan : Scan) (c : Cursor) (progressive : scan.progressive)
    (mode : s.mode = 1 ∨ s.mode = 2) (h : encoded s.mode a b n)
    (header : SquareBytes.Tables s (left ++ Events.run s.mode n ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right)
    (w : Writer.Buffer) (clean : w.held.Clean ∧ w.held.size < 8) (tail : List UInt8) (back : List Bool) :
    let start := (w.bits .jpeg).length + (s.stream left).length
    let data := file s left right (words s.mode a b) w tail back
    let cursor := { c with bit := start }
    let finish := { c with bit := start + (s.stream (Events.run s.mode n)).length, ends := n }
    (unpack .jpeg data >>= fun raw => scan.firstAc (book s 2) raw cursor) = .ok finish ∧
    (unpack .jpeg data >>= fun raw => scan.laterAc (book s 2) raw cursor) = .ok finish := by
  obtain ⟨pos, bound⟩ := range h
  obtain ⟨known, data, got, feed⟩ := SquareBytes.bits header
    (Events.append (Events.append before (Events.run_fits mode pos bound)) after) w clean tail back
  dsimp only
  rw [same (s := s) (stored mode h), got, read_bind, read_bind]
  exact EndCodes.run scan { c with bit := (w.bits .jpeg).length + (s.stream left).length }
    progressive pos bound known feed

/-- info: 'Kotsubu.Spec.Jpeg.ACFinish.range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms range

/-- info: 'Kotsubu.Spec.Jpeg.ACFinish.stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stored

/-- info: 'Kotsubu.Spec.Jpeg.ACFinish.bytes' depends on axioms: [propext] -/
#guard_msgs in #print axioms bytes

/-- info: 'Kotsubu.Spec.Jpeg.ACFinish.same' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms same

/-- info: 'Kotsubu.Spec.Jpeg.ACFinish.entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entry

/-- info: 'Kotsubu.Spec.Jpeg.ACFinish.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.ACFinish
