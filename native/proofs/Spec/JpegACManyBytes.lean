import Spec.JpegACManyEnd

/-! # From the last JPEG mask to the corrected blocks in scan bytes

The reader gets only the run and the concatenated bits. It has no
record of internal block boundaries. The old levels of each block
determine which positions consume a bit. -/

namespace Kotsubu.Spec.Jpeg.ACManyBytes
open Writer ACMany

def file (s : HeaderNames.Scan) (a z : List HeaderNames.Input)
    (xs : Nat → ACChange.Cell) (n run : Nat) (t : Nat → Nat)
    (w : Writer.Buffer) (tail : List UInt8) (back : List Bool) :=
  ACFinish.file s a z (ACTailWords.send (ACWindow.flags xs) n run t).1 w tail back

def received (s : HeaderNames.Scan) (scan : Scan) (data : File) (bs : List Block) (i : Nat) :=
  unpack .jpeg data >>= fun buf => ACMany.read scan (SequentialBlock.component s 0 1 1) buf bs i 0

attribute [local irreducible] ACFinish.file ACMany.read ACManyEnd.words ACMany.corrections

theorem written {s : HeaderNames.Scan} {xs string t n} {bs : List Block}
    (small : n ≤ 2048) (known : ACTailWords.saved xs string t n)
    (some : ACTailWords.corrections xs n ≠ [])
    (same : ACTailWords.corrections xs n = corrections bs)
    (pos : 0 < bs.length) (bound : bs.length ≤ 32767) (mode : s.mode = 2) :
    ACTailWords.send (ACWindow.flags xs) n bs.length t =
      ((ACManyEnd.words s.mode bs).map (TokenBuffer.value s.mode), 0) := by
  rw [ACTailWords.sent small known some pos bound, same, mode, ACManyEnd.words]

theorem restored {s : HeaderNames.Scan} {scan : Scan} {xs string t n}
    {b : Block} {bs : List Block} {a z}
    (size : n ≤ 2048) (known : ACTailWords.saved xs string t n)
    (some : ACTailWords.corrections xs n ≠ [])
    (same : ACTailWords.corrections xs n = corrections (b :: bs))
    (bound : (b :: bs).length ≤ 32767) (mode : s.mode = 2)
    (ac : 0 < scan.first) (later : scan.high ≠ 0) (small : scan.last < 64)
    (prog : scan.progressive) (start : b.first ≤ scan.last)
    (ok : ∀ x ∈ b :: bs, valid scan x)
    (header : SquareBytes.Tables s (a ++ ACManyEnd.words s.mode (b :: bs) ++ z))
    (before : Events.fits s.mode a) (after : Events.fits s.mode z)
    (w : Writer.Buffer) (clean : w.held.Clean ∧ w.held.size < 8) (tail : List UInt8) (back : List Bool) :
    let data := file s a z xs n (b :: bs).length t w tail back
    let i := (w.bits .jpeg).length + (s.stream a).length
    let count := (s.stream (ACManyEnd.words s.mode (b :: bs))).length
    received s scan data (b :: bs) i =
      .ok ((b :: bs).map (updated scan), i + count, 0) := by
  have pos : 0 < (b :: bs).length := Nat.succ_pos _
  have raw := written size known some same pos bound mode
  have fit : Events.fits s.mode (ACManyEnd.words s.mode (b :: bs)) := by
    rw [mode]
    exact ACManyEnd.fits pos bound
  obtain ⟨all, data, got, feed⟩ := SquareBytes.bits header
    (Events.append (Events.append before fit) after) w clean tail back
  have restored := ACManyEnd.squares ac later small prog start ok bound all feed
  dsimp only [file, received]
  rw [raw, ACFinish.same (s := s) (xs := ACManyEnd.words s.mode (b :: bs)) rfl, got, read_bind]
  exact restored
/-- info: 'Kotsubu.Spec.Jpeg.ACManyBytes.written' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms written

/-- info: 'Kotsubu.Spec.Jpeg.ACManyBytes.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms restored

end Kotsubu.Spec.Jpeg.ACManyBytes
