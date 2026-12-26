import Spec.WriterLengths
import Spec.Deflate
import Spec.JpegCodes
import Spec.Vp8l

/-! # From lengths to bits in the order of the file

The writers number codes of the same length consecutively. The definitions
of the formats give intervals of numbers, a tree, or the contents of a DHT
segment. Compare the actual bits of each symbol with these definitions. -/

namespace Kotsubu.Spec.Writer

inductive Format where
  | deflate | webp | jpeg
  deriving DecidableEq, Repr

def Kind.format : Kind → Format
  | .deflate | .deflateLengths => .deflate
  | .jpeg => .jpeg
  | _ => .webp

/-- A code or some extra bits, as a writer receives them. The value is
    right aligned. In JPEG its highest bit comes first, elsewhere its lowest. -/
structure Word where
  size : Nat
  value : Nat
  deriving Repr, DecidableEq, Inhabited

def Word.bits (w : Word) (f : Format) : List Bool :=
  (List.range w.size).map fun i => w.value.testBit (if f = .jpeg then w.size - 1 - i else i)

/-- The codeword of each symbol. A code of zero bits still has an entry. -/
abbrev Book := List (Nat × Word)

def reverseBits (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => x % 2 * 2 ^ n + reverseBits (x / 2) n

/-- Start a new length just behind the last shorter code, with one more bit. -/
def first (table : Table) : Nat → Nat
  | 0 | 1 => 0
  | n + 2 => 2 * (first table (n + 1) + (table.map Prod.snd).count (n + 1))

/-- Length, code and symbol, in the order used by Jpeg.Code.all. -/
abbrev Entry := Nat × Nat × Nat

/-- In the order of the symbols in the header take the next code of the
    right length. Each assignment advances just that counter. -/
def assign (next : Nat → Nat) : Table → List Entry
  | [] => []
  | (s, n) :: rest =>
    (n, next n, s) :: assign (fun i => if i = n then next i + 1 else next i) rest

def storeCode (f : Format) : Entry → Nat × Word
  | (n, x, s) => (s, ⟨n, if f = .jpeg then x else reverseBits x n⟩)

/-- codes_from, number_codes and order_codes -/
def number (f : Format) (table : Table) : Book :=
  match f, table with
  | .webp, [(s, _)] => [(s, ⟨0, 0⟩)]
  | _, _ => (assign (first table) table).map (storeCode f)

/- ---- The same bits according to the formats ---- -/

/-- Zero in a list of lengths means that the symbol has no code. -/
def listed (size : Nat) (table : Table) : Array Nat :=
  ((List.range size).map fun s => (table.lookup s).getD 0).toArray

/-- The counts BITS and the values HUFFVAL in a DHT segment -/
def dht (table : Table) : Jpeg.Code where
  counts := (List.range' 1 16).map fun n => (table.map Prod.snd).count n
  values := (table.map Prod.fst).toArray

abbrev Paths := List (Nat × List Bool)

def paths : Vp8l.Code → Paths
  | .symbol s => [(s, [])]
  | .next zero one =>
    (paths zero).map (fun (s, p) => (s, false :: p)) ++ (paths one).map (fun (s, p) => (s, true :: p))

/-- The first bit of a code counts the most in all three formats, even
    when that bit has to go to the lowest free bit of a byte. -/
def specified (f : Format) (size : Nat) (table : Table) : Option Paths :=
  match f with
  | .deflate => some ((Deflate.codes (listed size table)).zipIdx.flatMap fun ((first, symbols), i) =>
      symbols.toList.mapIdx fun j s => (s, (Word.mk (i + 1) (first + j)).bits .jpeg))
  | .webp => (Vp8l.codeOf (listed size table).toList).toOption.map paths
  | .jpeg => some ((dht table).all.map fun (n, x, s) => (s, (Word.mk n x).bits .jpeg))

/-- No high bits can spill into the next code, and each path has exactly
    the bits that the format assigns to this symbol. -/
def agrees (f : Format) (size : Nat) (table : Table) (book : Book) : Bool :=
  book.all (fun (_, w) => w.value < 2 ^ w.size) &&
    (specified f size table).any fun want => want.isPerm (book.map fun (s, w) => (s, w.bits f))

/-- This claim doesn't depend on how the writer chose the lengths. -/
def Canonical : Prop :=
  ∀ k size table, valid k size table → agrees k.format size table (number k.format table)

end Kotsubu.Spec.Writer
