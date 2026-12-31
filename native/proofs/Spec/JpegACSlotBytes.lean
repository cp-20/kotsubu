import Spec.JpegACFinish
import Spec.JpegACEndValue

/-! # The actual bytes of a leading JPEG end slot

Compose sparse block records, token replacement, table selection
and the scan reader. The initial state, both neighboring lists and
the remainder of the last byte are arbitrary. Only the count and
table observations refer to the full list. -/

namespace Kotsubu.Spec.Jpeg.ACSlotBytes
open Writer ACNotes ACRecord ACEndSlot

def raw (m : Nat) (marked : Bool) (run : Nat) (earlier : List Block) (b : Block) (suffix : List Block) :=
  let t := walk (beginAt run) earlier
  ACEndSlot.write m marked t.index (notes (beginAt run) (earlier ++ b :: suffix))

def recover (s : HeaderNames.Scan) (scan : Scan) (data : File) (c : Cursor) (blocks : Nat) :=
  unpack .jpeg data >>= fun file => ACEndValue.read s scan file c blocks

theorem stored {m : Nat} (mode : m = 1 ∨ m = 2) (marked : Bool) (run : Nat)
    (earlier : List Block) (b : Block) (suffix : List Block)
    (has : 0 < b.signs) (few : (earlier ++ b :: suffix).length ≤ 32)
    (fit : ∀ a ∈ earlier ++ b :: suffix, a.signs ≤ 63) (start : run ≤ 32735) :
    let t := walk (beginAt run) earlier
    raw m marked run earlier b suffix = (wanted m marked t).map (TokenBuffer.value m) ∧
    Events.fits m (wanted m marked t) ∧ t.pending ≤ 32767 := by
  have small : earlier.length < 32 := by simp only [List.length_append, List.length_cons] at few; omega
  have prior : ∀ a ∈ earlier, a.signs ≤ 63 := fun a ha => fit a (by simp [ha])
  have bound := (room small prior start has).2.1
  exact ⟨select mode marked run earlier b suffix has few fit start, ACEndValue.fits mode _ _ bound, bound⟩

theorem bytes {s : HeaderNames.Scan} {left right}
    (scan : Scan) (c : Cursor) (progressive : scan.progressive)
    (mode : s.mode = 1 ∨ s.mode = 2) (marked : Bool) (run : Nat)
    (earlier : List Block) (b : Block) (suffix : List Block)
    (has : 0 < b.signs) (few : (earlier ++ b :: suffix).length ≤ 32)
    (fit : ∀ a ∈ earlier ++ b :: suffix, a.signs ≤ 63) (start : run ≤ 32735)
    (header : SquareBytes.Tables s (left ++ wanted s.mode marked (walk (beginAt run) earlier) ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right)
    (w : Writer.Buffer) (clean : w.held.Clean ∧ w.held.size < 8) (tail : List UInt8) (back : List Bool) :
    let t := walk (beginAt run) earlier
    let words := raw s.mode marked run earlier b suffix
    let data := ACFinish.file s left right words w tail back
    let cursor := { c with bit := (w.bits .jpeg).length + (s.stream left).length }
    (t.pending = 0 → words = []) ∧
    (∀ x ∈ words, ∃ input ∈ wanted s.mode marked t,
        TokenBuffer.value s.mode input = x ∧ Entries.names s input ∧ Entries.issued s (s.item input) ∧
        Passes.load s.bits s.mode x = Issued.word s.output (s.item input)) ∧
    recover s scan data cursor t.pending = .ok (ACEndValue.next s cursor marked t) := by
  obtain ⟨out, valid, bound⟩ := stored mode marked run earlier b suffix has few fit start
  have full := Events.append (Events.append before valid) after
  obtain ⟨record, _⟩ := SquareBytes.accounted header full
  obtain ⟨_, data, got, feed⟩ := SquareBytes.bits header full w clean tail back
  have validState := state (ACNotes.initial run) earlier
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro empty
    rw [out, absent validState empty]
    rfl
  · intro x hx
    rw [out] at hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨name, issued, got, _⟩ := Entries.value (t := u) record (by simp [hu])
    exact ⟨u, hu, rfl, name, issued, got⟩
  · unfold recover
    rw [ACFinish.same (s := s) out.symm, got, read_bind]
    exact ACEndValue.counted scan { c with bit := (w.bits .jpeg).length + (s.stream left).length }
      progressive mode marked _ validState bound record (fun u hu => by simp [hu]) feed

/-- info: 'Kotsubu.Spec.Jpeg.ACSlotBytes.stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stored

/-- info: 'Kotsubu.Spec.Jpeg.ACSlotBytes.bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bytes

end Kotsubu.Spec.Jpeg.ACSlotBytes
