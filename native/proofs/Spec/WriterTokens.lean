import Spec.WriterCodes
import Spec.JpegMarkers

/-! # Writing a sequence of codes and extra bits

An outer parser knows which table to use next. The decoded symbol tells how
many extra bits follow. For example a deflate block switches to the distance
table after a length. A JPEG scan can also have bits without a code. Here
we take the sequence of table choices and the rule for the extra bits as
given. Neither the symbols nor the values of the extra bits go to the reader.

The statement is about the interface to the bit writers. It doesn't say
which tokens make a picture, or that a header transmits the right tables. -/

namespace Kotsubu.Spec.Writer

structure Alphabet where
  kind : Kind
  size : Nat
  table : Table
  more : Nat → Nat := fun _ => 0

structure Token where
  /-- Table number and symbol, or just plain bits -/
  code : Option (Nat × Nat)
  extra : Word := ⟨0, 0⟩
  deriving Repr, DecidableEq

def Token.fits (t : Token) (tables : Array Alphabet) : Bool :=
  t.extra.value < 2 ^ t.extra.size && match t.code with
    | none => true
    | some (i, s) => tables[i]?.any fun a => (a.table.lookup s).isSome && a.more s = t.extra.size

def emit (f : Format) (books : Array Book) (t : Token) : Option (List Bool) := do
  let extra := t.extra.bits f
  match t.code with
  | none => return extra
  | some (i, s) =>
    let book ← books[i]?
    let code ← book.lookup s
    return code.bits f ++ extra

/-- The bits that go to the output, in order. -/
def write (f : Format) (tables : Array Alphabet) (tokens : List Token) : Option (List Bool) :=
  let books := tables.map fun a => number f a.table
  (tokens.mapM (emit f books)).map List.flatten

/-- The bits at places 0, 1, ..., n-1 of a number, lowest first. -/
def gather : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | n + 1, b => (b 0).toNat + 2 * gather n (fun j => b (j + 1))

def place (f : Format) (j : Nat) := if f = .jpeg then 7 - j else j

/-- Fill the last byte with zeros, or in JPEG with ones. -/
def packedBytes (f : Format) (bits : List Bool) : List UInt8 :=
  (List.range ((bits.length + 7) / 8)).map fun i =>
    (gather 8 fun j => bits[8 * i + place f j]?.getD (f == .jpeg)).toUInt8

def escape (bytes : List UInt8) : List UInt8 :=
  bytes.flatMap fun b => if b = 255 then [255, 0] else [b]

def pack (f : Format) (bits : List Bool) : File :=
  let bytes := packedBytes f bits
  ⟨(if f = .jpeg then escape bytes else bytes).toArray⟩

/- ---- Reading with the definitions of the formats ---- -/

/-- Let the definition remove the zero after each FF. It must find the
    marker behind the data, never one in the middle. -/
def unpack (f : Format) (file : File) : Read File := do
  if f ≠ .jpeg then return file
  let (data, stop) ← Jpeg.entropyCoded (file ++ ⟨#[0xff, 0xd9]⟩) 0 .empty (file.size + 1)
  rule "the marker follows the last byte" (stop = file.size)
  return data

def Alphabet.read (a : Alphabet) (file : File) (i : Nat) : Read (Nat × Nat) := do
  match a.kind.format with
  | .deflate => Deflate.symbol file (Deflate.codes (listed a.size a.table)) i
  | .webp => (← Vp8l.codeOf (listed a.size a.table).toList).read file i
  | .jpeg => (dht a.table).decode file i

inductive Step where
  | coded (table : Nat)
  | plain (size : Nat)

def Token.step (t : Token) : Step :=
  match t.code with
  | some (i, _) => .coded i
  | none => .plain t.extra.size

def read (f : Format) (tables : Array Alphabet) (file : File) (i : Nat) :
    List Step → Read (List Token × Nat)
  | [] => return ([], i)
  | step :: rest => do
    let (code, n, i) ← match step with
      | .plain n => pure (none, n, i)
      | .coded k => do
        let some a := tables[k]? | throw (.damaged "the table is present")
        let (s, j) ← a.read file i
        pure (some (k, s), a.more s, j)
    let x ← if f = .jpeg then highBits file i n else lowBits file i n
    let (tokens, stop) ← read f tables file (i + n) rest
    return (⟨code, ⟨n, x⟩⟩ :: tokens, stop)

/-- Check the last bit position too. Otherwise an extra zero for each use
    of a single WebP symbol could go unnoticed, even for a whole picture. -/
def recovers (f : Format) (tables : Array Alphabet) (tokens : List Token)
    (front bits back : List Bool) : Bool :=
  let file := pack f (front ++ bits ++ back)
  let got := (unpack f file).bind fun data => read f tables data front.length (tokens.map Token.step)
  got.toOption = some (tokens, front.length + bits.length)

/-- Any number of tokens, at any position, whatever precedes and follows
    them. A missing code on output also fails this claim. -/
def Tokens : Prop :=
  ∀ f (tables : Array Alphabet) (tokens : List Token) front back,
    tables.all (fun a => a.kind.format = f && valid a.kind a.size a.table) →
    tokens.all (·.fits tables) →
    (write f tables tokens).any (fun bits => recovers f tables tokens front bits back)

end Kotsubu.Spec.Writer
