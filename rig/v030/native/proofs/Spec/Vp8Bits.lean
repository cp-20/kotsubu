import Spec.Basic

/-! # The bools of VP8 (RFC 6386, 7 and 8)

Almost everything in a VP8 frame is a sequence of bools. An arithmetic coder
turns such a sequence into one long number, so that a bool with a good guess
needs less than a bit. Both sides keep an interval in which the number is. For
each bool, they split it in proportion to the probability of a 0. The number is
below the split for a 0, and not below it for a 1. That part is the next
interval. -/

namespace Kotsubu.Spec.Vp8

/-- The state of the decoder (7.2). It moves through the data bit by bit. The C
    code in 7.3 does the same with whole bytes. -/
structure Decoder where
  data : File
  /-- How many bits of the data were moved into `value` -/
  used : Nat
  /-- The size of the interval. It's from 128 to 255 between two bools. -/
  range : Nat
  /-- How far the number is above the start of the interval, without the bits of
      the data that follow -/
  value : Nat
  deriving Inhabited

/-- Move the next bit of the data into `value`. Behind the end there are only
    zeros, but `Decoder.complete` makes sure that nobody uses them. -/
def Decoder.shift (d : Decoder) : Decoder :=
  { d with used := d.used + 1, value := 2 * d.value + (highBit d.data d.used).toOption.getD 0 }

/-- All bits of `value` are in the data. An encoder ends a partition with the 8 bits
    of the start of its interval (7.2), so this is true until all bools are read, and
    each partition has at least a byte. libwebp refuses files where this isn't true.
    Other decoders go on with zeros in some cases. -/
def Decoder.complete (d : Decoder) : Read Unit :=
  rule "nothing is missing at the end" (d.used ≤ 8 * d.data.size)

/-- The state at the start of a partition. The number is in the first interval, so
    the first byte is never 255. Decoders differ if it is. -/
def Decoder.start (data : File) : Read Decoder := do
  let d := (List.range 8).foldl (fun d _ => d.shift) { data, used := 0, range := 255, value := 0 }
  d.complete
  rule "a partition starts with a byte below 255" (d.value < d.range)
  return d

/-- Double `range` until it's at least 128 again. That needs up to 7 steps. -/
def Decoder.double : (steps : Nat) → Decoder → Decoder
  | 0, d => d
  | n + 1, d => if d.range < 128 then Decoder.double n { d.shift with range := 2 * d.range } else d

/-- Reading changes the state of the decoder, or finds a broken rule. -/
abbrev Reader := StateT Decoder Read

/-- B(p): a bool that is 0 with the probability p / 256 (7.2, `read_bool` in 7.3) -/
def readBool (p : Nat) : Reader Bool := fun d => do
  d.complete
  let split := 1 + (d.range - 1) * p / 256
  if d.value < split then
    return (false, Decoder.double 7 { d with range := split })
  else
    return (true, Decoder.double 7 { d with range := d.range - split, value := d.value - split })

-- The encoder in 7.3 writes these bytes for the bools on the right.
#guard (Decoder.start ⟨#[0x64, 0xfe, 0xca, 0x00]⟩ >>= ([100, 1, 255, 128, 10, 200].mapM readBool).run').toOption
  == some [true, false, true, false, true, true]

/-- A number whose bits have these probabilities, and whose first bit counts the
    most (`DCTextra` in 13.2) -/
def readBits : (probs : List Nat) → Reader Nat
  | [] => return 0
  | p :: rest => do return 2 ^ rest.length * (← readBool p).toNat + (← readBits rest)

/-- L(n): a number of n bits without better guesses (8, `read_literal` in 7.3) -/
def literal (n : Nat) : Reader Nat := readBits (.replicate n 128)

/-- F: a flag (8) -/
def flag : Reader Bool := readBool 128

/-- An absolute value of n bits, and then a sign: 1 for a negative number (9.3) -/
def signed (n : Nat) : Reader Int := do
  let value ← literal n
  return if ← flag then -value else value

/-- X if the condition holds. Otherwise the value is Y, and nothing is read. -/
def given (condition : Bool) (x : Reader α) (y : α) : Reader α := if condition then x else pure y

/-- F? X : Y (8): a flag, and X if it's 1. Otherwise the value is Y. -/
def optional (x : Reader α) (y : α) : Reader α := do given (← flag) x y

/-- The same n times -/
def repeated (n : Nat) (x : Reader α) : Reader (Array α) := return (← (List.range n).mapM fun _ => x).toArray

/-- A tree with a value at each leaf (8.1). At a node, the next bool chooses a
    branch. The nodes have numbers, which are their places in an array of
    probabilities. In the RFC's arrays, node n is at 2n and 2n + 1. -/
inductive Tree (α : Type) where
  | leaf (value : α)
  | node (n : Nat) (zero one : Tree α)

/-- T: a value from a tree (8.1, `treed_read`) -/
def Tree.read (probs : Array Nat) : Tree α → Reader α
  | .leaf value => return value
  | .node n zero one => do if ← readBool probs[n]! then one.read probs else zero.read probs

/-- All values and their bools, as in the RFC's comments -/
def Tree.codes : Tree α → List (String × α)
  | .leaf value => [("", value)]
  | .node _ zero one =>
    let behind (bit : String) (code : String × α) := (bit ++ code.1, code.2)
    zero.codes.map (behind "0") ++ one.codes.map (behind "1")

end Kotsubu.Spec.Vp8
