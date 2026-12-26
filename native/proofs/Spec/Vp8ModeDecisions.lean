import Spec.Vp8ModeAvailability
import Spec.Vp8ModeBuffer

/-! # The checked decisions of the first partition

The test for missing data is after the load and before normalization.
Show that the output of one successful decision is a state for the next
one, even if the last decision left some of the eight bits unloaded. -/

namespace Kotsubu.Spec.Vp8.Places.Availability

open Jpeg.Places (bitsAt)

/-- One iteration of the loop at the end of a partition. -/
def anotherByte (data : File) (b : Buffer) : Buffer :=
  if b.pos ≥ data.size ∨ b.value % 2 ^ 32 ≠ 0 then b else
  let zeros := if b.value = 0 then 64 else (b.value &&& (2 ^ 64 - b.value)).log2
  let byte := bitsAt data (8 * b.pos) 8
  { b with pos := b.pos + 1, value := b.value + (2 * byte + 1) * 2 ^ (zeros - 8) - 2 ^ zeros }

/-- `fill` takes four bytes together or up to three singly. -/
def fill (data : File) (b : Buffer) : Buffer :=
  if b.pos + 4 ≤ data.size then moreBits data b
  else anotherByte data (anotherByte data (anotherByte data b))

/-- The second result is the bit that `checked_bool` adds to `missing`. -/
def checked (data : File) (p : Nat) (b : Buffer) : Bool × Bool × Buffer :=
  let full := fill data b
  let (one, last) := bufferedBool p full
  (one, (full.value <<< 8) % 2 ^ 64 == 0, last)

/-- Every successful read sees enough data, and leaves the word for a
    following read. If four or more bytes are left, the fast path can
    use the word as it is. -/
def CheckedDecision : Prop :=
  ∀ (d e : Decoder) (p : Nat) (one : Bool) (b : Buffer),
    p < 256 → (coderOf d).good → Records d.data (coderOf d) b → readBool p d = .ok (one, e) →
    ∃ last, checked d.data p b = (one, false, last) ∧ (coderOf e).good ∧ e.data = d.data ∧
      Records e.data (coderOf e) last ∧
      (last.pos < e.data.size ∨ e.used ≤ 8 * e.data.size → Holds e.data (coderOf e) last)

-- The initial marker, a decision exactly at the end and then one seven
-- bits past it. Checking after normalization would reject the second one.
private def first : Buffer := ⟨0, 255, 2 ^ 63⟩
private def here : Buffer := ⟨1, 128, 2 ^ 55⟩
private def past : Buffer := ⟨1, 128, 2 ^ 62⟩

#guard checked ⟨#[0]⟩ 128 first == (false, false, here)
#guard checked ⟨#[0]⟩ 1 here == (false, false, past)
#guard (checked ⟨#[0]⟩ 1 past).2.1
#guard !((checked ⟨#[0]⟩ 1 here).2.1 == nothingLeft 1 past.value 1)

-- A shift by one extra bit changes the word, for every number of bytes loaded.
#guard (List.range 5).all fun i =>
  let data := (⟨#[0x64, 0xfe, 0xca, 0, 0xff]⟩ : File).extract 0 (i + 1)
  let pos := min 4 (i + 1)
  let expected := Buffer.mk pos 255 (word data (start data) (8 * pos - 8))
  let wrong := (2 * bitsAt data 0 (8 * pos) + 1) * 2 ^ (64 - 8 * pos)
  decide (fill data first = expected) && expected.value != wrong

end Kotsubu.Spec.Vp8.Places.Availability
