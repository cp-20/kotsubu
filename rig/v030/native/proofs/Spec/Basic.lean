import Std

/-! # What the definitions of all file formats share

The files in this folder say which files are valid, which picture is in them,
and which results are right. They follow the published specifications of the
formats, and not our C code. All of them can be executed. So tests compare them
with other decoders, and judge real conversions with them.

They are written for readers: short functions without tricks, in the order and
with the names of the specification, and with the numbers of its sections. Speed
only matters so far that a test with a small picture takes seconds. -/

namespace Kotsubu.Spec

/-- Why a file has no picture for us -/
inductive Fault where
  /-- It breaks this rule of its format. -/
  | damaged (rule : String)
  /-- It may be valid, but Kotsubu doesn't read this kind. docs/api.md lists
      them. -/
  | unsupported (kind : String)
  /-- It may be valid, but these definitions leave out this kind. A library
      reads it, and only tests show that this works. -/
  | undefined (kind : String)
  deriving Repr, DecidableEq, Inhabited

/-- What reading gives: a value, or what is wrong with the file -/
abbrev Read := Except Fault

/-- Go on if this is true. Otherwise the file breaks the rule. -/
def rule (name : String) (holds : Bool) : Read Unit :=
  if holds then .ok () else .error (.damaged name)

/-- Go on if this is true. Otherwise the file is of a kind that we don't read. -/
def supported (kind : String) (holds : Bool) : Read Unit :=
  if holds then .ok () else .error (.unsupported kind)

/- ---- Bytes ---- -/

abbrev File := ByteArray

/-- The byte at this place -/
def byte (f : File) (i : Nat) : Read Nat :=
  if h : i < f.size then .ok f[i].toNat else .error (.damaged "nothing is missing at the end")

/-- A number of n bytes, whose first byte counts the most -/
def big (f : File) (i : Nat) : (n : Nat) → Read Nat
  | 0 => .ok 0
  | n + 1 => do return (← big f i n) * 256 + (← byte f (i + n))

/-- A number of n bytes, whose first byte counts the least -/
def little (f : File) (i : Nat) : (n : Nat) → Read Nat
  | 0 => .ok 0
  | n + 1 => do return (← byte f i) + 256 * (← little f (i + 1) n)

/-- n bytes from this place on -/
def part (f : File) (i n : Nat) : Read File := do
  rule "nothing is missing at the end" (i + n ≤ f.size)
  return f.extract i (i + n)

/-- Does the file have these bytes at this place? -/
def hasAt (f : File) (i : Nat) (bytes : List Nat) : Bool :=
  i + bytes.length ≤ f.size && bytes.zipIdx.all fun (b, k) => (f.get! (i + k)).toNat == b

/-- The bytes of a text -/
def ascii (text : String) : List Nat := text.toList.map Char.toNat

/- ---- Bits ---- -/

/-- Bit number i if the lowest bit of each byte comes first -/
def lowBit (f : File) (i : Nat) : Read Nat := do return (← byte f (i / 8)) / 2 ^ (i % 8) % 2

/-- Bit number i if the highest bit of each byte comes first -/
def highBit (f : File) (i : Nat) : Read Nat := do return (← byte f (i / 8)) / 2 ^ (7 - i % 8) % 2

/-- A number of n bits. Lower bits come first, in bytes and in the number. -/
def lowBits (f : File) (i : Nat) : (n : Nat) → Read Nat
  | 0 => .ok 0
  | n + 1 => do return (← lowBit f i) + 2 * (← lowBits f (i + 1) n)

/-- A number of n bits. Higher bits come first, in bytes and in the number. -/
def highBits (f : File) (i : Nat) : (n : Nat) → Read Nat
  | 0 => .ok 0
  | n + 1 => do return 2 * (← highBits f i n) + (← highBit f (i + n))

/- ---- Grids ---- -/

/-- Values in rows from top to bottom, and in each row from left to right -/
structure Grid (α : Type) where
  w : Nat
  h : Nat
  values : Array α
  size : values.size = w * h

/-- The grid with this value in column x of row y -/
def Grid.make (w h : Nat) (value : Nat → Nat → α) : Grid α where
  w := w
  h := h
  values := Array.ofFn fun i : Fin (w * h) => value (i % w) (i / w)
  size := Array.size_ofFn

/-- The value in column x of row y, or none behind the edges -/
def Grid.get? (g : Grid α) (x y : Nat) : Option α :=
  if x < g.w ∧ y < g.h then g.values[y * g.w + x]? else none

/-- The value in column x of row y. Behind the edges there is the default. -/
def Grid.at [Inhabited α] (g : Grid α) (x y : Nat) : α := (g.get? x y).getD default

/-- The value there. Behind the edges, their values go on. -/
def Grid.nearest [Inhabited α] (g : Grid α) (x y : Nat) : α := g.at (min x (g.w - 1)) (min y (g.h - 1))

def Grid.map (f : α → β) (g : Grid α) : Grid β where
  w := g.w
  h := g.h
  values := g.values.map f
  size := by simp [g.size]

/-- Do two grids have the same size, and does this hold for all their values? -/
def Grid.both (test : α → β → Bool) (g : Grid α) (k : Grid β) : Bool :=
  g.w == k.w && g.h == k.h && (g.values.zip k.values).all fun (a, b) => test a b

/-- Does this hold for every column and row? -/
def everywhere (w h : Nat) (test : Nat → Nat → Bool) : Bool :=
  (List.range h).all fun y => (List.range w).all fun x => test x y

/-- A part of a canvas -/
structure Rect where
  x : Nat
  y : Nat
  w : Nat
  h : Nat
  deriving Repr, DecidableEq, Inhabited

def Rect.has (r : Rect) (x y : Nat) : Bool := r.x ≤ x && x < r.x + r.w && r.y ≤ y && y < r.y + r.h

/- ---- Colors ---- -/

/-- A pixel with eight bits for each number, as in a file. The colors are not
    multiplied with alpha, which is 0 for transparent, and 255 for opaque. -/
structure Color where
  r : UInt8
  g : UInt8
  b : UInt8
  a : UInt8
  deriving Repr, DecidableEq, Inhabited

abbrev Picture := Grid Color

/-- Nobody sees the color of a transparent pixel. -/
def Color.same (p q : Color) : Bool := p == q || (p.a == 0 && q.a == 0)

end Kotsubu.Spec
