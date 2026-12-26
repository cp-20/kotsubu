import Spec.Between
import Spec.Gif
import Spec.LzwPlaces

/-! # A GIF file as places

Our GIF reader never takes a file apart into lists, as `readGif` does. It goes from block to
block, notes where the parts of an image are, and changes a canvas. Here are three small programs
that do the same, one step after the other:

- `Walk.step` goes over a block or a sub-block, and knows what the file says about the image
  that it's at.
- `Join.step` goes over a sub-block with codes. It knows where each byte of the joined data is.
- `Pixel.draw` is what an image does to a single pixel of the screen.

The proofs for the C code have them too, line by line: native/proofs/memory/gif.h.
native/test/readers/gif.mjs compares both. They say that the reader has the numbers of these programs
for every file. `FromFile`, `ToScreen` and `FewIndices` say that they give the size, the times and the
pixels which `readGif` and `screens` define. The strings of the LZW codes between them are in LzwPlaces.lean. The
proofs are in GifPlacesProof.lean. -/

namespace Kotsubu.Spec.GifPlaces

open Gif (Control)
open Places (at0)

/-- A number with two bytes -/
def two (f : File) (i : Nat) : Nat := at0 f i + 256 * at0 f (i + 1)

/- ---- From block to block ---- -/

/-- An image, and what the control extension in front of it says -/
structure Found where
  control : Control := {}
  place : Rect := ⟨0, 0, 0, 0⟩
  interlaced : Bool := false
  /-- Where its colors are, and how many. Place 0 stands for our own two. -/
  table : Nat := 0
  colors : Nat := 2
  /-- Of the LZW codes -/
  bits : Nat := 0
  /-- The place of its first sub-block -/
  data : Nat := 0

inductive Status where
  /-- A block comes next. -/
  | block
  /-- The next sub-block of an extension -/
  | extension
  /-- The next sub-block of the image -/
  | image
  /-- The trailer was there. -/
  | ended
  /-- The file isn't valid. -/
  | damaged
  deriving Repr, DecidableEq

structure Walk where
  status : Status := .block
  /-- The place of the next block or sub-block -/
  «at» : Nat
  /-- The global colors -/
  table : Nat
  colors : Nat
  /-- For the next image -/
  control : Control := {}
  /-- The last one -/
  image : Found := {}
  /-- So many images are complete. -/
  images : Nat := 0
  /-- How often the animation plays, or 0 for ever -/
  plays : Nat := 1

/-- The number of colors in a table, according to the packed fields -/
def tableSize (packed : Nat) : Nat := 2 ^ (packed % 8 + 1)

/-- The width and height are at places 6 and 8. -/
def Walk.start (f : File) : Walk :=
  let packed := at0 f 10
  let s : Walk :=
    if packed < 128 then { «at» := 13, table := 0, colors := 2 }
    else { «at» := 13 + 3 * tableSize packed, table := 13, colors := tableSize packed }
  if f.size < s.at then { s with status := .damaged } else s

/-- Does the extension with its label at place i say how often to play? -/
def saysPlays (f : File) (i : Nat) : Bool :=
  at0 f i = 0xff && at0 f (i + 1) = 11 && (hasAt f (i + 2) (ascii "NETSCAPE2.0") || hasAt f (i + 2) (ascii "ANIMEXTS1.0")) &&
  at0 f (i + 13) = 3 && at0 f (i + 14) = 1

def Walk.step (f : File) (s : Walk) : Walk :=
  let i := s.at
  if s.status = .ended ∨ s.status = .damaged then s
  else if f.size ≤ i then { s with status := .damaged }
  else if s.status ≠ .block then
    -- A sub-block. The one without bytes is the last.
    if at0 f i ≠ 0 then { s with «at» := i + 1 + at0 f i }
    else { s with status := .block, «at» := i + 1, images := if s.status = .image then s.images + 1 else s.images }
  else if at0 f i = 0x3b then { s with status := .ended }
  else if at0 f i = 0x21 then
    let label := at0 f (i + 1)
    { s with
      status := .extension
      «at» := i + 2
      control :=
        if label = 0xf9 then
          let packed := at0 f (i + 3)
          { transparent := if packed % 2 = 1 then some (at0 f (i + 6)) else none
            after := Gif.disposal (packed / 4 % 8)
            delay := two f (i + 4) }
        else if label < 0x80 then {}
        else s.control
      plays :=
        if saysPlays f (i + 1) then (if two f (i + 16) = 0 then 0 else two f (i + 16) + 1)
        else s.plays }
  else if at0 f i = 0x2c then
    let packed := at0 f (i + 9)
    let own := 128 ≤ packed
    let behind := i + 10 + if own then 3 * tableSize packed else 0
    { s with
      status := .image
      «at» := behind + 1
      control := {}
      image := {
        control := s.control
        place := ⟨two f (i + 1), two f (i + 3), two f (i + 5), two f (i + 7)⟩
        interlaced := packed / 64 % 2 = 1
        table := if own then i + 10 else s.table
        colors := if own then tableSize packed else s.colors
        bits := at0 f behind
        data := behind + 1 } }
  else { s with status := .damaged }

/-- After so many steps -/
def walk (f : File) : Nat → Walk
  | 0 => .start f
  | n + 1 => (walk f n).step f

/- ---- The joined sub-blocks of an image ---- -/

structure Join where
  /-- The place of the next sub-block -/
  «at» : Nat
  /-- So many bytes were in those before. -/
  size : Nat := 0
  ended : Bool := false
  /-- Where each byte of the data is in the file -/
  source : Nat → Nat := fun _ => 0

/-- If the file ends too early, its last sub-block is shorter. -/
def Join.step (f : File) (s : Join) : Join :=
  if s.ended then s
  else if at0 f s.at = 0 then { s with ended := true }
  else
    let n := min (at0 f s.at) (f.size - (s.at + 1))
    { s with
      «at» := s.at + 1 + n
      size := s.size + n
      source := fun k => if s.size ≤ k ∧ k < s.size + n then s.at + 1 + (k - s.size) else s.source k }

def join (f : File) (i : Nat) : Nat → Join
  | 0 => { «at» := i }
  | n + 1 => (join f i n).step f

/-- The data that begins with the sub-block at place i -/
def Joined (f : File) (i : Nat) (data : File) : Prop :=
  ∃ n, let s := join f i n; s.ended ∧ data.size = s.size ∧ ∀ k, k < s.size → at0 data k = at0 f (s.source k)

/- ---- A pixel of the screen ---- -/

/-- The row of the data that belongs to row y of an image -/
def dataRow (y h : Nat) (interlaced : Bool) : Nat :=
  if !interlaced then y
  else if y % 8 = 0 then y / 8
  else if y % 8 = 4 then (h + 7) / 8 + y / 8
  else if y % 4 = 2 then (h + 7) / 8 + (h + 3) / 8 + y / 4
  else (h + 7) / 8 + (h + 3) / 8 + (h + 1) / 4 + y / 2

/-- A color as a number: blue, green, red and 255 for an opaque pixel, or 0 for a transparent one -/
def Found.color (f : File) (image : Found) (index : Nat) : Nat :=
  if image.control.transparent = some index ∨ image.colors ≤ index then 0
  else if image.table = 0 then (if index = 0 then 0xff000000 else 0xffffffff)
  else
    let i := image.table + 3 * index
    0xff000000 + 65536 * at0 f i + 256 * at0 f (i + 1) + at0 f (i + 2)

structure Pixel where
  /-- What somebody sees -/
  shown : Nat := 0
  /-- What the next image is drawn on -/
  below : Nat := 0

/-- Draw an image. `output` has its indices as in LzwPlaces.lean, and the pixel is in column x of row y. -/
def Pixel.draw (f : File) (image : Found) (output : Nat → Nat) (x y : Nat) (s : Pixel) : Pixel :=
  let r := image.place
  let inside := r.has x y
  let color := if inside then image.color f (output (Places.front + dataRow (y - r.y) r.h image.interlaced * r.w + (x - r.x))) else 0
  let shown := if color = 0 then s.below else color
  { shown
    below := match image.control.after with
      | .keep => shown
      | .clear => if inside then 0 else shown
      | .restore => s.below }

/-- The pixel after n steps of the walk. The indices of each image are there when its data ends. -/
def pixel (f : File) (output : Nat → Nat → Nat) (x y : Nat) : Nat → Pixel
  | 0 => {}
  | n + 1 =>
    let s := walk f n
    if s.images < (walk f (n + 1)).images then (pixel f output x y n).draw f s.image (output s.images) x y
    else pixel f output x y n

/- ---- What they have to do with the definition ---- -/

/-- The colors of an image as in the definition -/
def Found.lights (f : File) (image : Found) : Array Light :=
  if image.table = 0 then #[.solid 0 0 0, .solid 255 255 255] ++ .replicate 254 default
  else .ofFn fun c : Fin image.colors =>
    let i := image.table + 3 * c.val
    .solid (at0 f i) (at0 f (i + 1)) (at0 f (i + 2))

/-- An image as in the definition, with this data -/
def Found.frame (image : Found) (data : File) : Gif.Frame :=
  { place := image.place, interlaced := image.interlaced, colors := none, bits := image.bits, data }

/-- 1. From the file to the data of each image. The walk through a valid file comes to its trailer, and then it
    knows the number of images and how often they play. At each image, it knows what the
    definition takes for this step: the place, the colors, the time and so on. The data are the
    joined sub-blocks.

    A reader can refuse a file if there isn't enough for another image, or if the next block is another
    one. Up to the last image, this never happens. -/
def FromFile : Prop :=
  ∀ (f : File) (m : Movie), readGif f = .ok m →
    m.w = two f 6 ∧ m.h = two f 8 ∧ (∃ n, (walk f n).status = .ended) ∧
    ∀ n, let s := walk f n
      s.status ≠ .damaged ∧
      (s.status = .block → s.images < m.steps.length → s.at + 12 ≤ f.size ∧ (at0 f s.at = 0x21 ∨ at0 f s.at = 0x2c)) ∧
      (s.status = .ended → s.images = m.steps.length ∧ m.plays = if s.plays = 0 then none else some s.plays) ∧
      (s.status = .image → s.image.data < f.size ∧ ∀ data, Joined f s.image.data data →
        1 ≤ s.image.bits ∧ s.image.bits ≤ 8 ∧ s.image.place.x + s.image.place.w ≤ m.w ∧ s.image.place.y + s.image.place.h ≤ m.h ∧
        ∃ step, m.steps[s.images]? = some step ∧
          (s.image.frame data).step m.w m.h (s.image.lights f) s.image.control = .ok step ∧
          step.time = 10 * s.image.control.delay)

/-- What LzwPlaces.lean says about the indices of an image: a reader has gone on until the last code,
    and each pixel is a copy of its source. -/
def Decoded (f : File) (image : Found) (output : Nat → Nat) : Prop :=
  let count := image.place.w * image.place.h
  0 < count → ∃ data m, Joined f image.data data ∧
    let s := Places.after image.bits data count m
    s.status ≠ .running ∧ (∀ c, c < 256 → output c = c) ∧
    ∀ p, Places.front ≤ p → p < s.to → p < Places.front + count → output p = output (s.source p)

/-- A color as a number, like those of `Found.color` -/
def number (c : Color) : Nat := 2 ^ 24 * c.a.toNat + 65536 * c.r.toNat + 256 * c.g.toNat + c.b.toNat

/-- The pixels of a step -/
def picture (s : Step) : Picture :=
  match s.image with
  | .pixels p => p.map Light.color
  | _ => .make 0 0 fun _ _ => default

/-- What the definition shows after each step -/
def shown (m : Movie) : List Picture :=
  screens m.steps (m.steps.map picture) (.make m.w m.h fun _ _ => default)

/-- 2. From the indices to the screen. In a valid file, each pixel has the color of the definition after
    each image. -/
def ToScreen : Prop :=
  ∀ (f : File) (m : Movie) (output : Nat → Nat → Nat), readGif f = .ok m →
    (∀ n, (walk f n).status = .image → Decoded f (walk f n).image (output (walk f n).images)) →
    ∀ n k x y, (walk f n).images = k + 1 → x < m.w → y < m.h →
      ∃ screen, (shown m)[k]? = some screen ∧ number (screen.at x y) = (pixel f output x y n).shown

/-- The codes of an image only have indices with so many bits as it says. A reader can rely on that if its table has
    a color for each of them. -/
def FewIndices : Prop :=
  ∀ (f : File) (m : Movie) (output : Nat → Nat), readGif f = .ok m →
    ∀ n, let image := (walk f n).image
      (walk f n).status = .image → Decoded f image output →
      ∀ i, i < image.place.w * image.place.h → output (Places.front + i) < 2 ^ image.bits

end Kotsubu.Spec.GifPlaces
