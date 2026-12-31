import Spec.JpegACClose

/-! # Reading a refinement end after both walks of the block list

A slot in the first list and the bits in the 16-entry masks come
from the same interval. The requested block can be anywhere in
the chunk. Walk the records to change the slot, and look it up
again when the changed slot requires the second list. -/

namespace Kotsubu.Spec.Jpeg.ACReadEnd
open ACNotes ACRecord ACRunUpdate ACRebuild ACCorrections ACWindow Refine

def masks (xs : Nat → ACChange.Cell) (string : Nat → Nat) (start n : Nat) :=
  ∀ i, start ≤ i → i < start + n →
    (string (i / 16)).testBit (15 - i % 16) = ACWindow.bit (xs i)

theorem collected {xs string start n} (saved : masks xs string start n) :
    RawCorrections.source string start (start + n) = ACWindow.raw xs start n := by
  induction n with
  | zero => simp [RawCorrections.source, ACWindow.raw]
  | succ n ih =>
    have rest : masks xs string start n := fun i a b => saved i a (by omega)
    specialize ih rest
    unfold RawCorrections.source at ih ⊢
    simp only [Nat.add_sub_cancel_left] at ih ⊢
    rw [List.range_succ, List.map_append, ih, List.map_singleton,
      saved (start + n) (by omega) (by omega), ACWindow.raw]

def separate (t string : Nat → Nat) (start n : Nat) :=
  RawCorrections.written t n ((n + 15) / 16) ∧
  ∀ i, start ≤ i → i < start + n →
    Last.checked t start (start + n) i = (string (i / 16)).testBit (15 - i % 16)

theorem matchBits {xs string start n t}
    (same : ACRank.rank (flags xs) start = ACRank.rank (flags xs) (start + n))
    (saved : masks xs string start n) (written : separate t string start n) :
    source t string start (start + n) (bits (path xs start n)) := by
  refine ⟨?_, written.2, (collected saved).trans (exactBits same)⟩
  rw [Nat.add_sub_cancel_left]
  exact written.1

theorem length (xs : Nat → ACChange.Cell) (start n : Nat) : (path xs start n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [path, ih]

def held (xs : Nat → ACChange.Cell) (start n words : Nat) (v : Cell) :=
  v.odd = false → ¬ ACWrap.odd (flags xs) words start (start + n) ∧
    v.token = ACSlot.packed xs (start + n) n 0 none

def copied (run : Nat) (left : List Block) (b : Block) (right : List Block) (v : Cell) :=
  let k := (ACNotes.walk (beginAt run) left).index
  (ACUpdates.visit (change 2) k v (notes (beginAt run) (left ++ b :: right))).odd

def slots (run : Nat) (left : List Block) (b : Block) (right : List Block)
    (v : Cell) (t : Nat → Nat) (start n : Nat) :=
  let k := (ACNotes.walk (beginAt run) left).index
  rebuilt v k (notes (beginAt run) (left ++ b :: right)) (physical t start (start + n))

-- The last step identifies two calls with identical arguments.
-- The proofs about the byte buffer and packing are separate.
attribute [local irreducible] ACSlot.packed ACRebuild.rebuilt ACRebuild.physical
  ACFinish.file ACClose.close ACClose.next ACNotes.walk Refine.bits

theorem read {s : HeaderNames.Scan} {scan : Scan} {c : Cursor}
    {xs string start n t words} {v : Cell} {run left b right a z}
    (same : ACRank.rank (flags xs) start = ACRank.rank (flags xs) (start + n))
    (saved : masks xs string start n) (fits : start + n < 16 * words)
    (slot : held xs start n words v)
    (written : copied run left b right v = true → separate t string start n)
    (has : 0 < b.signs) (few : (left ++ b :: right).length ≤ 32)
    (fit : ∀ x ∈ left ++ b :: right, x.signs ≤ 63) (atStart : run ≤ 32735)
    (mode : s.mode = 2) (prog : scan.progressive) (small : scan.last < 64)
    (pos : validAt scan c (ACNotes.walk (beginAt run) left))
    (old : Valid scan c (path xs start n)) (endAt : c.k + n = scan.last + 1)
    (header : SquareBytes.Tables s (a ++ RefineEnd.words s.mode
      (choice (ACNotes.walk (beginAt run) left) v.odd) (bits (path xs start n)) ++ z))
    (before : Events.fits s.mode a) (after : Events.fits s.mode z)
    (w : Writer.Buffer) (clean : w.held.Clean ∧ w.held.size < 8) (tail : List UInt8) (back : List Bool)
    (atBit : c.bit = (w.bits .jpeg).length + (s.stream a).length) :
    let out := slots run left b right v t start n
    let data := ACFinish.file s a z out w tail back
    let state := ACNotes.walk (beginAt run) left
    let count := (s.stream (RefineEnd.words s.mode (choice state v.odd) (bits (path xs start n)))).length
    ACClose.close s scan c data = .ok (ACClose.next scan c state (path xs start n) (c.bit + count)) := by
  have fewLeft : left.length < 32 := by simp only [List.length_append, List.length_cons] at few; omega
  have prior : ∀ x ∈ left, x.signs ≤ 63 := fun x hx => fit x (by simp [hx])
  have bound := (room fewLeft prior atStart has).2.1
  have consistent := ACCorrections.short v same fits (fun clean => (slot clean).1) (fun clean => (slot clean).2)
  have stored := ACRebuild.values (t := t) (string := string) (first := start) (last := start + n)
    consistent run left b right has few fit atStart (fun isOdd => matchBits same saved (written isOdd))
  dsimp only [slots]
  exact ACClose.read mode prog small (ACNotes.state (ACNotes.initial _) _) consistent bound pos old
    (by rw [length]; exact endAt) stored header before after w clean tail back atBit
/-- info: 'Kotsubu.Spec.Jpeg.ACReadEnd.collected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms collected

/-- info: 'Kotsubu.Spec.Jpeg.ACReadEnd.matchBits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms matchBits

/-- info: 'Kotsubu.Spec.Jpeg.ACReadEnd.length' depends on axioms: [propext] -/
#guard_msgs in #print axioms length

/-- info: 'Kotsubu.Spec.Jpeg.ACReadEnd.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.ACReadEnd
