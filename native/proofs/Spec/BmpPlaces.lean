import Spec.Bmp

/-! # A bitmap, one place at a time

`read` gives the dimensions and one pixel. The rows in bmp.c write every pixel
at once. For runs it suffices to follow the cursor and the last write to this
one place. Kotsubu defines both unpainted places and indices past the palette
as opaque black. These are our choices, even if entry zero isn't black.

`Statement` asks for success as well as the color, for every file that readBmp
accepts within the limits of the reader. Colors behind zero alpha don't count. -/

namespace Kotsubu.Spec.Bmp.Places

/-- Low byte first. Only the numbers that are there matter on a valid file. -/
def word (f : File) (i n : Nat) : Nat := (little f i n).toOption.getD 0

def layout (f : File) : Header :=
  let size := word f 14 4
  let old := size = 12
  let height := if old then word f 20 2 else word f 22 4
  let down := 2 ^ 31 ≤ height
  { start := word f 10 4, size, down
    w := if old then word f 18 2 else word f 18 4
    h := if down then 2 ^ 32 - height else height
    bits := word f (if old then 24 else 28) 2
    compression := if old then 0 else word f 30 4
    colors := if old then 0 else word f 46 4 }

/-- The entry size and number of colors, accounting for short tables. -/
def entry (h : Header) : Nat := if h.size = 12 then 3 else 4

def entries (h : Header) : Nat :=
  let all := 2 ^ h.bits
  let room := (h.start - (14 + h.size)) / entry h
  min (if h.colors = 0 then all else min h.colors all) room

def blackPixel : Color := ⟨0, 0, 0, 255⟩

def palette (f : File) (h : Header) (i : Nat) : Color :=
  if i < entries h then
    let atByte := 14 + h.size + i * entry h
    ⟨f.get! (atByte + 2), f.get! (atByte + 1), f.get! atByte, 255⟩
  else blackPixel

def maskBits (f : File) (h : Header) (k : Nat) : List Nat :=
  let mask := word f (54 + 4 * k) 4 % 2 ^ h.bits
  (List.range 32).filter mask.testBit

def alphaMask (h : Header) : Bool := h.compression = 6 || 56 ≤ h.size

/-- The bits of a field, from a mask or from the default layout. -/
def field (f : File) (h : Header) (k : Nat) : Channel :=
  if h.compression = 0 then
    let n := if h.bits = 16 then 5 else 8
    if k = 3 then ⟨0, 0⟩ else ⟨(2 - k) * n, n⟩
  else if k = 3 ∧ !alphaMask h then ⟨0, 0⟩
  else
    let ones := maskBits f h k
    ⟨ones.headD 0, ones.length⟩

def contiguous (f : File) (h : Header) (k : Nat) : Bool :=
  let ones := maskBits f h k
  ones = List.range' (ones.headD 0) ones.length

def colorsFit (f : File) (h : Header) : Bool :=
  if h.bits ≤ 8 then 0 < entries h && 14 + h.size + entries h * entry h ≤ f.size
  else if h.compression = 0 then true
  else
    54 + 4 * (if alphaMask h then 4 else 3) ≤ f.size &&
    [0, 1, 2].all (fun k => contiguous f h k && 0 < (field f h k).bits) &&
    (!alphaMask h || contiguous f h 3)

/-- Enough for read_bitmap to succeed. There is no condition on the contents
    of a damaged file, or on whether the reader refuses it. -/
def accepts (f : File) (h : Header) : Bool :=
  26 ≤ f.size && [12, 40, 52, 56, 108, 124].contains h.size && 14 + h.size ≤ f.size &&
  0 < h.w && 0 < h.h && h.w ≤ 8192 && h.h ≤ 8192 && h.w * h.h ≤ 4194304 &&
  h.depths.contains h.bits && (!h.down || h.compression ≠ 1 && h.compression ≠ 2) &&
  colorsFit f h

/-- An absent alpha field is opaque. For every other field, round to the
    nearest of 256 levels. The denominator before rounding is odd. -/
def level (c : Channel) (v : Nat) : UInt8 :=
  if c.bits = 0 then 255
  else
    let most := 2 ^ c.bits - 1
    let value := v / 2 ^ c.low % 2 ^ c.bits
    ((value * 255 + most / 2) / most).toUInt8

def color (f : File) (h : Header) (v : Nat) : Color :=
  if h.bits ≤ 8 then palette f h v
  else
    let get (k : Nat) := level (field f h k) v
    ⟨get 0, get 1, get 2, get 3⟩

/-- An index, or a pixel of up to four bytes. -/
def value (f : File) (i bits x : Nat) : Nat :=
  if bits ≤ 8 then
    let bit := x * bits
    (f.get! (i + bit / 8)).toNat / 2 ^ (8 - bits - bit % 8) % 2 ^ bits
  else
    let size := bits / 8
    word f (i + x * size) size

def row (f : File) (h : Header) (x y : Nat) : Option Color :=
  let size := (h.w * h.bits + 7) / 8
  let stride := (size + 3) / 4 * 4
  let i := h.start + (if h.down then y else h.h - 1 - y) * stride
  if i + size ≤ f.size then some (color f h (value f i h.bits x)) else none

/- ---- Runs ---- -/

structure Cursor where
  pos : Nat
  x : Nat := 0
  /-- Rows below this one -/
  y : Nat := 0
  index : Option Nat := none

/-- A run either repeats one byte, or has indices of its own. -/
structure Run where
  count : Nat
  start : Nat
  repeated : Bool

def Run.index (r : Run) (f : File) (bits k : Nat) : Nat :=
  let four := bits = 4
  let i := if r.repeated then 0 else if four then k / 2 else k
  let v := (f.get! (r.start + i)).toNat
  if four then if k % 2 = 0 then v / 16 else v % 16 else v

/-- Follow only the write at (x, y), with y counted from the bottom. -/
def paint (f : File) (h : Header) (x y : Nat) (s : Cursor) (r : Run) (next : Nat) : Cursor :=
  let stop := min h.w (s.x + r.count)
  { pos := next, x := stop, y := s.y
    index := if y = s.y ∧ s.x ≤ x ∧ x < stop then some (r.index f h.bits (x - s.x)) else s.index }

/-- An unpainted pixel and an error are different results. -/
def runs (f : File) (h : Header) (x y : Nat) : Nat → Cursor → Option (Option Nat)
  | 0, _ => none
  | fuel + 1, s =>
    let i := s.pos
    if h.h ≤ s.y then some s.index
    else if f.size < i + 2 then
      if s.y + 1 = h.h ∧ s.x = h.w then some s.index else none
    else
      let n := (f.get! i).toNat
      let v := (f.get! (i + 1)).toNat
      let go := runs f h x y fuel
      if n ≠ 0 then go (paint f h x y s ⟨n, i + 1, true⟩ (i + 2))
      else if v = 0 then go { s with pos := i + 2, x := 0, y := s.y + 1 }
      else if v = 1 then some s.index
      else if v = 2 then
        if f.size < i + 4 then none
        else
          let right := s.x + (f.get! (i + 2)).toNat
          if h.w < right then none
          else go { s with pos := i + 4, x := right, y := min h.h (s.y + (f.get! (i + 3)).toNat) }
      else
        let bytes := if h.bits = 4 then (v + 1) / 2 else v
        if f.size < i + 2 + bytes then none
        else go (paint f h x y s ⟨v, i + 2, false⟩ (i + 2 + bytes + bytes % 2))

def pixel (f : File) (h : Header) (x y : Nat) : Option Color :=
  if h.compression = 1 || h.compression = 2 then
    (runs f h x (h.h - 1 - y) f.size { pos := h.start }).map fun i => (i.map (palette f h)).getD blackPixel
  else row f h x y

abbrev Answer := Nat × Nat × Color

def read (f : File) (x y : Nat) : Option Answer :=
  let h := layout f
  if accepts f h then (pixel f h x y).map fun c => (h.w, h.h, c) else none

/-- A successful answer of the right size and with the right visible color. -/
def right (m : Movie) (x y : Nat) (answer : Option Answer) : Bool :=
  match m.steps, answer with
  | [{ image := .pixels g, .. }], some (w, h, c) =>
    w = m.w && h = m.h && c.same (g.at x y).color
  | _, _ => false

def Statement : Prop :=
  ∀ (f : File) (m : Movie), readBmp f = .ok m →
    f.size ≤ 8388608 → m.w ≤ 8192 → m.h ≤ 8192 → m.w * m.h ≤ 4194304 →
    ∀ (x y : Nat), x < m.w → y < m.h → right m x y (read f x y)

end Kotsubu.Spec.Bmp.Places
