import Spec.ExifSame
import Spec.Limits
import Spec.PngRowSame
import Spec.PngSame

/-! # What happens when read_png() reads a file

`next` has everything that the reader in C can do at some moment, and `Reads` says what has to come of it: for
each valid file, whatever the reader chooses, it gets to an end, and there are the right pixels.

The numbers and the bytes come from the programs in C that the proofs with CBMC follow (native/proofs/memory/): png-says.h
for the rows, png-row.h for the bytes of a row, png-info.h for the chunks behind the start of the image data, and exif-says.h.
The pixels are those that the reader stores, and the rows are those that it hands over. A `Fault` is a mistake in one of
these steps. The examples show that `Reads` is wrong for each of them.

## Each step in C, and the one here

CBMC proves what the second column names. Nothing proves that this table is right: it has to be read. It goes from C to `next`,
because a step that only C has is the danger. `next` may have more of them, such as other orders. Names without a file are from
png-reader.c, png-reader.h and memory/png-rows.h. Text in quotes is that of an assertion.

| C | What CBMC proves about it | Here |
| --- | --- | --- |
| `read_info()`, a chunk | `INFO_STATUS`, "refuse what the chunk says", "advance only past complete chunks", `PNG_KNOWN` | `front`, with `begin_same` and `chunk_same` |
| `read_info()`, the first IDAT chunk | `png_info_ends()`: "begin with image data only if the chunks allow it" | `front` |
| `png_read_profile()` | "no profile is skipped", `PROFILE_TOLD` | `Info.power`, with `profile_kept` |
| `plan_image()`, the orientation | `PNG_TURN`, `png_info_look()` and `TURN_ENDS_AS` in png-chunks.c, `exif_says_…()` and `EXIF_ENDS_AS` in exif.c | `turnOf`, with `turn_said` |
| `plan_image()`, `describe_rows()` | `PNG_TOO_LARGE`, `PNG_ROW`, `PNG_READY`, `r->ring == (r->resizing \|\| r->interlaced)`, and when `r->resizing` is true | `planOf` |
| `start_rows()` | `png_says_start()` with `PNG_SAYS`, "begin with an empty ring and the first nonempty pass", "the window has all rows, or one of them or the history, and room for more" | `planOf` |
| `own_levels()` | It is for this gamma and this depth. That the table is right is taken as given. | `Setup.right` |
| `correct_table()` | `PNG_CORRECTED`, "each color of the table gets its levels once" | `stored` |
| `complete_rows()`: it returns 0 | `PNG_AWAIT` | `Now.awaits` |
| `decode_rows()` | `png_says_may_decode()`, `png_says_decode()`. The bytes: "the samples come from the file, and from those to their left and above", `PNG_CHECK_ROW`, `PNG_CHECK_BELOW`. The colors: "a color comes from its sample, or from the palette", `hide_colors()`, `hide_samples()` | `decode` 1 or 2 |
| `decode_four()` | The same as two pairs: `PNG_FOUR`, "the next four slots" | `decode` 2, twice |
| `repeats()` | `png_says_may_copy()`, `png_says_same()`: "this row is the same" | `copy` |
| `complete_rows()`: `RING_FULL` | `PNG_NEEDS_DRAIN`: some row is in the ring | `take` |
| `keep_history()` | "only slide a full window", `png_says_slide()`, `PNG_RETAINED` | `call`, at its start |
| `zlib_read()` | "offer precisely the unread part", `ZLIB_DUTY`, `FOLLOWED` and `FOLLOWED_TO` in zlib-reader.c, `png_says_may_receive()` | `call` |
| `zlib_read()`: how far it goes | `*done <= stop + ZLIB_OVER` | `call`: `stop + 305` |
| `zlib_read()`: `ZLIB_FULL` | `*done >= stop` | `call` without `back` |
| `zlib_read()`: `ZLIB_MORE` | `ENDS_LIKE`: `said.waits`. This can also happen when there is enough, if a block has just ended. Or `follows`, then it can wait anywhere. | `call` with `back` |
| `follows` | `PNG_DATA`: "only wait for the data of a next chunk that has some" | `more` |
| `zlib_read()`: `ZLIB_END` | `ENDS_LIKE`, `ENDS_AMISS` | `call`, if the stream is complete |
| `zlib_read()`: `ZLIB_ERROR` | `ENDS_LIKE`: the stream is wrong. The bounds in `distance_total` and `litlen_total` cover the second tables. Each `_charge` accounts for one more prefix. | `call`, if the stream is wrong |
| `read_pixels()`: `r->fed` | "advance only on MORE" | `call` |
| `read_pixels()`: earlier pixels | `PNG_SHOWN` | `slots` only change in `decode` |
| `read_image_data()`, the next chunk | `PNG_DATA_STATUS`, `png_info_answer()`: "the next chunk follows", "finish this prefix or all the rows before asking for another" | `behind` |
| `take_rows()`, no passes | `png_says_take()`, "deliver the pending slots in order", "deliver all copies from the newest slot" | `take` |
| `take_rows()`, to the canvas | "the next pending row goes to the canvas", "the next pass pixel goes to its column", "the other pixels of the canvas stay" | `take` |
| `take_rows()`, the last pass | "one even row and then one odd row" | `take` |
| `take_rows()`, the last even row | "only the unpaired final even row". C gives it to the resizer before it looks at the chunks behind the image data. | `Now.rest` |
| `next_pass()` | `png_says_may_next()`, `png_says_next()`, "advance after delivery of the whole pass" | `next` |
| `read_rows()`: 0 | "all rows are where they belong", "the answer at the last chunk" | `behind`, `outcome` |
| `finish_canvas()`, `start_filter()` | `PNG_HANDOFF`: "hand off the full image with its original orientation" and whether there is alpha: "only pictures without a transparent pixel are opaque". `w` and `h` here are those in front of the turn, `r->full_w` and `r->full_h`. `img->source_w` and `img->source_h` are those behind it. | `outcome` |
| `read_png()`: what it returns | `PNG_ENDS_AS`: the answer of `start()`, or of `read_rows()` behind it | `Now.over` |
| Any request for memory: 413 | `heap_can_fail` | Not here |
| `dimensions_limit()`: 413 for a result that is too large | `SIZE_TOO_LARGE` in codec.h | Not here |
| `save_profile()`, the resizer, turning | Other proofs and tests | Not here | -/

namespace Kotsubu.Spec.Png.Runs

open Places Followed RowFollowed
open Streams (steps step)

/- ---- What is known before the first row ---- -/

/-- What doesn't depend on the file: whether the result has another size than the picture, and the table that the
    reader calculates for a gamma. The gamma is 100000 times the one of the file, and a sample has 8 or 16 bits. -/
structure Setup where
  resized : Bool
  table : (gamma depth value : Nat) → UInt8

/-- It is taken as given that such a table has the nearest level for each sample. -/
def Setup.right (setup : Setup) : Prop :=
  ∀ gamma depth value : Nat, gamma ≠ 0 → usefulGamma gamma = gamma → let largest := if depth = 16 then 65535 else 255
    value ≤ largest → setup.table gamma depth value = nearest (255 * power ((value : Rat) / largest) (100000 / (gamma * 2.2)))

/-- plan_image() and start_rows() -/
structure Plan where
  info : Info
  /-- The table for the gamma, if there is one that counts -/
  levels : Option (Nat → UInt8)
  /-- These rows are restored in the place of their pixels. -/
  direct : Bool
  /-- The rows go to the resizer. Otherwise the picture is complete first. -/
  resizing : Bool
  turn : Nat
  /-- The size of the window -/
  size : Nat

namespace Plan

variable (p : Plan)

def samples : Nat := (colorTypes.lookup p.info.type).elim 0 (·.1.samples)
def bits : Nat := p.samples * p.info.depth
def stepBytes : Nat := (p.bits + 7) / 8
/-- There is a ring of eight rows. Otherwise each row has its own place. -/
def ring : Bool := p.resizing || p.info.interlaced

end Plan

/-- The first eXIf chunk of the whole file counts. -/
def turnOf (f : File) : Nat := max 1 (turnSaid default default default default f f.size 8)

def planOf (setup : Setup) (f : File) (i : Info) : Plan × PngSteps :=
  let header : Header := ⟨i.w, i.h, i.depth, (colorTypes.lookup i.type).elim .gray (·.1), i.interlaced⟩
  let levels := (i.power header).map fun _ => setup.table i.gamma i.depth
  let turn := turnOf f
  let p : Plan := { info := i, levels, turn, size := 0
                    direct := i.depth = 8 && (i.type = 2 || i.type = 6) && levels.isNone
                    resizing := (i.w > 512 || i.h > 512) && (setup.resized || turn ≠ 1) }
  let rows := pngSaysStart default default i.w i.h i.depth p.stepBytes i.interlaced.toNat
  let most := max (pngSaysStride default default i.depth p.stepBytes i.w) 32768 + 65536
  ({ p with size := if rows.left < most ∧ ¬i.interlaced then rows.left else most }, rows)

/- ---- The state of the reader ---- -/

/-- What the caller gets. A row is there with its number, and pixels that nothing has stored are none. -/
structure Outcome where
  status : Nat
  w : Nat := 0
  h : Nat := 0
  turn : Nat := 1
  /-- Can a pixel be transparent? If not, the caller never looks at alpha. -/
  alpha : Bool := true
  handed : List (Nat × List (Option Color)) := []

inductive Stage where
  /-- In front of the image data. The first chunk says what the picture is. -/
  | front (info : Option Info)
  | rows (plan : Plan)
  | over (outcome : Outcome)

structure Now where
  stage : Stage := .front none
  /-- The place of the chunk -/
  at' : Nat := 8
  /-- So many bytes of its data are done. -/
  fed : Nat := 0
  /-- All bytes that the decompressor has, whether it waits for others, and where it is -/
  got : File := .empty
  waits : Bool := true
  stream : Streams.State := {}
  /-- The decompressed bytes that are still there -/
  window : List UInt8 := []
  numbers : PngSteps := default
  /-- The samples of the last row -/
  above : File := .empty
  /-- The pixels of each place for a row, and the picture of the passes -/
  slots : Nat → List Color := fun _ => []
  canvas : (y x : Nat) → Option Color := fun _ _ => none
  /-- What the resizer has -/
  handed : List (Nat × List (Option Color)) := []

/- ---- Rows and pixels ---- -/

/-- The samples of a row, one byte after the other, as png_row_restored() says -/
def restoredRow (filter step : Nat) (raw above : File) : File :=
  (List.range raw.size).foldl (init := .empty) fun row k =>
    let left (bytes : File) : Nat := if k < step then 0 else (bytes.get! (k - step)).toNat
    row.push (pngRowRestored default default filter (raw.get! k).toNat (left row) (above.get! k).toNat (left above)).toUInt8

/-- The color that the kernels store for a pixel of this row -/
def stored (p : Plan) (row : File) (x : Nat) : Color :=
  let i := p.info
  let byte (k : Nat) := (row.get! k).toNat
  if i.entries ≠ 0 then
    let c := i.table (pngRowIndex default default i.depth (byte (pngRowPlace default default i.depth x)) x)
    let level (v : UInt8) := (p.levels.map (· v.toNat)).getD v
    ⟨level c.r, level c.g, level c.b, c.a⟩
  else
    let sample (k : Nat) := if i.depth = 16 then 256 * byte (2 * (p.samples * x + k)) + byte (2 * (p.samples * x + k) + 1) else byte (p.samples * x + k)
    let plain (v : Nat) := (pngRowLevel default default i.depth v).toUInt8
    let of (channel : Nat) := (p.levels.getD plain) (sample (pngRowWhich default default i.type channel))
    let alpha := if i.type = 4 ∨ i.type = 6 then plain (sample (pngRowWhich default default i.type 3))
      else if i.key = some ((List.range p.samples).map sample) then 0 else 255
    ⟨of 2, of 1, of 0, alpha⟩

/-- How many columns the rows of this pass have -/
def columns (p : Plan) (pass : Nat) : Nat :=
  if p.info.interlaced then let shape := pngSaysPass default default pass; pngSaysCount default default p.info.w shape.column shape.right else p.info.w

/- ---- Mistakes ---- -/

/-- What a wrong reader does -/
inductive Fault where
  | black | refuses | twice | missing | untold | onePass | stands | wantsEnd | loses | skips
  | carries | clears | rounds | hides | corrects | solid | swaps | expects
  deriving DecidableEq, Repr

/- ---- The steps ---- -/

inductive Choice where
  /-- Look at the chunk, and go on to the next one. -/
  | chunk
  /-- zlib_read() goes on for so many steps, and then there are enough bytes or it's over. Or it waits for the next part. It
      can do that in front of `back` steps that need no more bytes, but give none. If the next chunk has more data, it can wait anywhere. -/
  | call (goes : Nat) (back : Option Nat)
  | decode (rows : Nat)
  | copy | take | next

/-- The status is there. If it's 0, the caller gets the picture. -/
def Now.over (n : Now) (status : Nat) (outcome : Outcome := { status }) : Now := { n with stage := .over { outcome with status } }

/-- read_info(), start(): a chunk in front of the image data -/
def front (setup : Setup) (f : File) (n : Now) (info : Option Info) : Now :=
  let size := lengthAt f n.at'
  if f.size < n.at' + 12 ∨ 8 * 2 ^ 20 < size ∨ typeAt f n.at' "IHDR" ≠ info.isNone then n.over 422
  else if typeAt f n.at' "IDAT" then
    match info with
    | none => n.over 422
    | some i =>
      if i.type = 3 ∧ i.entries = 0 then n.over 422
      else if i.moving ∧ ¬i.framed then n.over 416
      else if i.w * i.h > 12000000 then n.over 413
      else let (p, numbers) := planOf setup f i; { n with stage := .rows p, numbers }
  else if f.size < n.at' + 12 + size then n.over 422
  else
    let data := f.extract (n.at' + 8) (n.at' + 8 + size)
    let step := match info with
      | none => Info.begin data
      | some i => i.chunk ⟨String.ofList ((f.extract (n.at' + 4) (n.at' + 8)).toList.map fun b : UInt8 => Char.ofNat b.toNat), data⟩
    match step with
    | .error status => n.over status
    | .ok i => { n with stage := .front (some i), at' := n.at' + 12 + size }

/-- PNG_AWAIT: no row can come from the bytes in the window, or it waits for others that go together with it: for one, or for
    three if there is room for them. -/
def Now.awaits (n : Now) (p : Plan) : Bool :=
  let there := n.numbers.out - n.numbers.row
  let group (rows : Nat) := p.direct && 3 ≤ (n.window.getD n.numbers.row 0).toNat && rows * n.numbers.stride ≤ n.numbers.left && there < rows * n.numbers.stride
  there < n.numbers.stride || group 2 || group 4 && (n.numbers.out < p.size || 4 * n.numbers.stride ≤ 32768)

def Now.done (n : Now) (p : Plan) (x : Option Fault) : Bool :=
  if x = some .onePass then n.numbers.left < n.numbers.stride && n.numbers.waiting = 0
  else pngSaysDone default default n.numbers p.ring.toNat p.info.interlaced.toNat ≠ 0

/-- What is handed over at the end: all of the picture, or the last even row of an interlaced one, which has no odd one -/
def Now.rest (n : Now) (p : Plan) : List (Nat × List (Option Color)) :=
  let { w, h, interlaced, .. } := p.info
  let onCanvas (y : Nat) := (y, (List.range w).map (n.canvas y))
  if p.resizing then if interlaced ∧ h % 2 = 1 then [onCanvas (h - 1)] else []
  else (List.range h).map fun y => if interlaced then onCanvas y else (y, (n.slots y).map some)

def outcome (p : Plan) (x : Option Fault) (handed : List (Nat × List (Option Color))) : Outcome :=
  let handed := match x with
    | some .black => handed.map fun (y, row) => (y, row.map fun c => if c = some ⟨255, 255, 255, 255⟩ then some ⟨0, 0, 0, 255⟩ else c)
    | some .twice => handed.take 1 ++ handed
    | some .missing => handed.drop 1
    | _ => handed
  -- Without a resizer, the reader looks at all pixels.
  let full := !p.resizing && handed.all fun (_, row) => row.all fun c => c.all (·.a = 255)
  { status := if x = some .refuses then 422 else 0, w := p.info.w, h := p.info.h, turn := if x = some .untold then 1 else p.turn
    alpha := x ≠ some .solid && p.info.alpha && !full, handed }

/-- read_image_data(): the chunk is done, or it only matters whether the file is complete. -/
def behind (f : File) (x : Option Fault) (n : Now) (p : Plan) : Option Now :=
  let done := n.done p x
  let size := min (lengthAt f n.at') (f.size - (n.at' + 8))
  if ¬(done ∨ (n.numbers.stride ≤ n.numbers.left ∧ n.awaits p ∧ (typeAt f n.at' "IDAT" → n.fed = size))) then none
  else if x = some .stands ∧ typeAt f n.at' "IDAT" ∧ size = 0 then some n
  else if x = some .wantsEnd ∧ typeAt f n.at' "IEND" ∧ n.stream.status ≠ .complete then some (n.over 422)
  else
    let status := InfoFollowed.pngInfoAnswer default default (bytesAt f n.at') (f.size - n.at') done.toNat 0
    if status = -1 then some { n with at' := n.at' + 12 + lengthAt f n.at', fed := 0 }
    else if status = 0 then let o := outcome p x (n.handed ++ n.rest p); some (n.over o.status o)
    else some (n.over status.toNat)

/-- The next chunk has more of the image data, and at least one byte of it is there. -/
def more (f : File) (x : Option Fault) (n : Now) : Bool :=
  let next := n.at' + 12 + lengthAt f n.at'
  typeAt f next "IDAT" && next + 8 < f.size && (0 < lengthAt f next || x = some .expects)

/-- read_pixels(): the next bytes from the decompressor -/
def call (f : File) (x : Option Fault) (n : Now) (p : Plan) (goes : Nat) (back : Option Nat) : Option Now :=
  let size := min (lengthAt f n.at') (f.size - (n.at' + 8))
  if ¬(n.numbers.stride ≤ n.numbers.left ∧ n.awaits p ∧ typeAt f n.at' "IDAT" ∧ n.fed < size) then none
  else
    -- keep_history(), if the window is full
    let numbers := if p.size ≤ n.numbers.out then pngSaysSlide default default n.numbers else n.numbers
    let window := n.window.drop (numbers.gone - n.numbers.gone)
    -- The part is new, or the same one again.
    let got := if n.waits then n.got ++ f.extract (n.at' + 8 + n.fed) (n.at' + 8 + size) else n.got
    let s := steps got goes n.stream
    let last := numbers.row + numbers.left
    let stop := min last p.size
    -- This sum has no limit here, but the numbers in C have 32 bits. A file can have any number of bytes behind the last row.
    if s.status = .short ∨ stop + 305 < numbers.out + (s.to - n.stream.to) then none
    else
    let window := (List.range' n.stream.to (s.to - n.stream.to)).foldl (init := window) fun window place =>
      window ++ [match s.source place with | .byte value => value.toUInt8 | .copy from' => window.getD (from' - numbers.gone) 0]
    let numbers := pngSaysReceive default default numbers (s.to - n.stream.to)
    let n' := { n with got, window, numbers, stream := s, waits := false }
    if s.status = .wrong then some (n.over 422)
    else if s.status = .complete then some (if numbers.out < last then n.over 422 else n')
    else match back with
      | none => if numbers.out < stop then none else some (if x = some .skips then { n' with fed := size } else n')
      | some back =>
        -- It wants the next part, and looks at the last symbols again then.
        let t := steps got back s
        if ¬more f x n ∧ (t.to ≠ s.to ∨ t.status ≠ .running ∨ (step got t).status ≠ .short) then none
        else some { n' with waits := true, fed := size, stream := if x = some .loses then { s with bit := t.bit } else s }

/-- decode_rows(): one row, or two -/
def decode (x : Option Fault) (n : Now) (p : Plan) (rows : Nat) : Option Now :=
  if pngSaysMayDecode default default n.numbers rows p.direct.toNat p.ring.toNat = 0 then none
  else
    let size := n.numbers.stride - 1
    let slot := pngSaysSlot default default n.numbers p.direct.toNat
    let zeros : File := ⟨.replicate size 0⟩
    let (above, slots) := (List.range rows).foldl (init := (if n.numbers.y = 0 ∧ x ≠ some .carries then zeros else n.above, n.slots)) fun (above, slots) k =>
      let bytes := n.window.drop (n.numbers.row + k * n.numbers.stride)
      let row := restoredRow (bytes.headD 0).toNat p.stepBytes ⟨((bytes.drop 1).take size).toArray⟩ above
      let pixel (c : Nat) : Color :=
        let right := stored p row c
        match x with
        | some .rounds => if p.info.depth = 16 ∧ (p.info.key.map (·.map (plainLevel 16))) = some ((List.range p.samples).map fun k => plainLevel 16 (sample row 16 (p.samples * c + k))) then { right with a := 0 } else right
        | some .hides => if right.a = 1 then { right with a := 0 } else right
        | some .corrects => if p.info.known then { right with r := nearest (255 * power (right.r.toNat / 255) (1 / 2.2)) } else right
        | _ => right
      let kept := if x = some .clears then row.set! (size - 1) (row.get! (size - 1) &&& (0xff00 >>> (columns p n.numbers.pass * p.bits % 8)).toUInt8) else row
      let to := if x = some .swaps ∧ rows = 2 ∧ n.window.getD n.numbers.row 0 ≠ n.window.getD (n.numbers.row + n.numbers.stride) 0 then 1 - k else k
      (kept, fun place => if place = slot + to then (List.range (columns p n.numbers.pass)).map pixel else slots place)
    some { n with above, slots, numbers := pngSaysDecode default default n.numbers rows p.direct.toNat }

/-- repeats(): the next row is the same as the last one, for each byte. -/
def copy (n : Now) (p : Plan) : Option Now :=
  let window (k : Nat) := (n.window.getD k 0).toNat
  if pngSaysMayCopy default default n.numbers p.ring.toNat = 0 then none
  else if (List.range n.numbers.stride).all fun k => pngSaysSame ⟨0, k⟩ default n.numbers window ≠ 0 then
    some { n with numbers := pngSaysCopy default default n.numbers }
  else none

/-- take_rows(): the rows in the ring go to the resizer, or to the picture of the passes. -/
def take (n : Now) (p : Plan) : Option Now :=
  let m := n.numbers
  if ¬p.ring ∨ m.waiting + m.again = 0 then none
  else
    let rows := (List.range (m.waiting + m.again)).map fun k => (m.y - (m.waiting + m.again) + k, n.slots (if k < m.waiting then m.newest + 1 - m.waiting + k else m.newest))
    let n := { n with numbers := pngSaysTake default default m }
    some <|
      if ¬p.info.interlaced then { n with handed := n.handed ++ rows.map fun (j, row) => (j, row.map some) }
      else if m.pass = 6 ∧ p.resizing then
        { n with handed := n.handed ++ rows.flatMap fun (j, row) => [(2 * j, (List.range p.info.w).map (n.canvas (2 * j))), (2 * j + 1, row.map some)] }
      else
        let shape := pngSaysPass default default m.pass
        { n with canvas := fun y x => match rows.find? fun (j, _) => shape.row + j * shape.down = y with
          | some (_, row) => if shape.column ≤ x ∧ (x - shape.column) % shape.right = 0 then row[(x - shape.column) / shape.right]? else n.canvas y x
          | none => n.canvas y x }

/-- next_pass() -/
def advance (n : Now) (p : Plan) : Option Now :=
  if pngSaysMayNext default default n.numbers p.info.interlaced.toNat = 0 then none
  else some { n with numbers := pngSaysNext default default n.numbers p.info.w p.info.h p.info.depth p.stepBytes }

/-- What comes next, or none if the reader can't do that now -/
def next (setup : Setup) (f : File) (x : Option Fault) (n : Now) (c : Choice) : Option Now :=
  match n.stage, c with
  | .front info, .chunk => some (front setup f n info)
  | .rows p, .chunk => behind f x n p
  | .rows p, .call goes back => call f x n p goes back
  | .rows p, .decode rows => decode x n p rows
  | .rows p, .copy => copy n p
  | .rows p, .take => take n p
  | .rows p, .next => advance n p
  | _, _ => none

/- ---- The statement ---- -/

/-- The reader can get here from the start of the file. -/
inductive Reaches (setup : Setup) (f : File) (x : Option Fault) : Now → Prop where
  | start : Reaches setup f x {}
  | go {n m} (before : Reaches setup f x n) (c : Choice) (goes : next setup f x n c = some m) : Reaches setup f x m

/-- The size and the orientation are those of the file, and each row is there once, in its order. Each of its pixels is there, and
    is the nearest one. The color of a transparent pixel doesn't matter. If the reader says that there is no alpha, all are opaque. -/
def Outcome.right (o : Outcome) (movie : Movie) (picture : Grid Light) : Bool :=
  o.status = 0 && o.w = movie.w && o.h = movie.h && o.turn = movie.orientation && o.handed.map (·.1) = List.range movie.h &&
    o.handed.all fun (y, row) => row.length = movie.w && row.zipIdx.all fun (c, x) => c.any fun c => c.same (picture.at x y).color && (o.alpha || c.a = 255)

/-- For every file with one picture that the definition accepts, within the limits that every program keeps (`Movie.sure`):

    - Until it is over, the reader can always do something.
    - It can't go on for ever, whatever it chooses.
    - When it is over, the status is 0, and the outcome is right.

    So there are runs, each of them ends, and all of them end with the right pixels. This is about the picture of the file, before it is
    turned and gets another size. No request for memory fails here, the size of the result is one that the caller can get, and it is
    taken as given that the table for a gamma is right. A file with an animation of one frame counts if this frame is the picture of the
    image data. Every other animation has a reader of its own. -/
def Reads (x : Option Fault) : Prop :=
  ∀ (setup : Setup) (f : File) (movie : Movie) (picture : Grid Light),
    setup.right → readPng f = .ok movie → movie.steps.map (·.image) = [.pixels picture] → movie.cover = false →
    f.size ≤ 8 * 2 ^ 20 → movie.w ≤ 8192 → movie.h ≤ 8192 → movie.w * movie.h ≤ movie.sure →
      (∀ n, Reaches setup f x n → (∃ o, n.stage = .over o) ∨ ∃ c m, next setup f x n c = some m) ∧
      (¬∃ run : Nat → Now, run 0 = {} ∧ ∀ k, ∃ c, next setup f x (run k) c = some (run (k + 1))) ∧
      ∀ n o, Reaches setup f x n → n.stage = .over o → o.right movie picture

def Statement : Prop := Reads none

/- ---- Runs for the examples ---- -/

/-- How far a call of the decompressor goes: until there is enough, or until it needs more bytes. In the middle of the lengths for a
    block, it starts again at the block, as in C. Behind a block, it always looks at the start of the next one. -/
def far (got : File) (enough : Nat) (s : Streams.State) : (steps' goes start : Nat) → Nat × Option Nat
  | 0, goes, _ => (goes, none)
  | steps' + 1, goes, start =>
    let start := match s.next with | .lengths .. => start | _ => goes
    let inside : Bool := match s.next with | .symbols .. | .stored _ => true | _ => false
    if s.status ≠ .running ∨ enough ≤ s.to ∧ inside then (goes, none)
    else if (step got s).status = .short then (start, some (goes - start))
    else far got enough (step got s) steps' (goes + 1) start

/-- What the reader in C does. `alone`: it decodes one row at a time, and never uses that rows are the same. -/
def choose (f : File) (alone : Bool) (x : Option Fault) (n : Now) : Choice :=
  match n.stage with
  | .rows p =>
    let m := n.numbers
    let rows := if ¬alone ∧ p.direct ∧ 3 ≤ (n.window.getD m.row 0).toNat ∧ 2 * m.stride ≤ m.left ∧ n.window.getD (m.row + m.stride) 0 = n.window.getD m.row 0 then 2 else 1
    let size := min (lengthAt f n.at') (f.size - (n.at' + 8))
    if n.done p x then .chunk
    else if ¬n.awaits p ∧ m.stride ≤ m.left then
      if ¬alone ∧ (copy n p).isSome then .copy else if (decode x n p rows).isSome then .decode rows else .take
    else if m.left < m.stride then if (take n p).isSome then .take else .next
    else if typeAt f n.at' "IDAT" ∧ n.fed < size then
      let got := if n.waits then n.got ++ f.extract (n.at' + 8 + n.fed) (n.at' + 8 + size) else n.got
      let gone := if p.size ≤ m.out then (pngSaysSlide default default m).gone else m.gone
      let (goes, back) := far got (gone + (min (m.gone + m.row + m.left - gone) p.size)) n.stream (8 * got.size + 1) 0 0
      .call goes back
    else .chunk
  | _ => .chunk

/-- How a run ends -/
inductive Ended where
  | outcome (o : Outcome)
  /-- It can't go on, or a chunk leaves it where it was, so that it goes on for ever. -/
  | stuck
  /-- The example has too few steps to say. -/
  | tired

/-- It does these steps, and then goes on like `choose`. An example that wants a step which isn't possible says nothing. -/
def follow (setup : Setup) (f : File) (alone : Bool) (x : Option Fault) : (fuel : Nat) → (first : List Choice) → Now → Ended
  | 0, _, _ => .tired
  | fuel + 1, first, n =>
    match n.stage with
    | .over o => .outcome o
    | _ =>
      match next setup f x n (first.headD (choose f alone x n)) with
      | none => if first.isEmpty then .stuck else .tired
      | some m => match first.headD (choose f alone x n), m.stage with
        | .chunk, .over o => .outcome o
        | .chunk, _ => if m.at' = n.at' ∧ n.numbers.stride ≠ 0 then .stuck else follow setup f alone x fuel first.tail m
        | _, _ => follow setup f alone x fuel first.tail m

/-- The gamma is calculated as the definition does it. -/
def exact (resized : Bool) : Setup where
  resized
  table gamma depth value := nearest (255 * power ((value : Rat) / (if depth = 16 then 65535 else 255)) (100000 / (gamma * 2.2)))

/-- The only picture of a file -/
def pictureOf (movie : Movie) : Option (Grid Light) :=
  match movie.steps with
  | [{ image := .pixels picture, .. }] => some picture
  | _ => none

/-- Is the outcome right, for a result with another size and with the same one, and with and without the short cuts? Or
    none, if the definition refuses the file, or if this takes too many steps. -/
def reads (f : File) (x : Option Fault) (first : List Choice := []) : Option Bool := do
  let movie ← (readPng f).toOption
  let picture ← pictureOf movie
  let all ← [true, false].mapM fun resized => [true, false].mapM fun alone =>
    match follow (exact resized) f alone x (4 * f.size + 100) first {} with
    | .outcome o => some (o.right movie picture)
    | .stuck => some false
    | .tired => none
  return all.flatten.all id

/- ---- Files ---- -/

private def chunkOf (type : String) (data : List UInt8) : List UInt8 :=
  let named := type.toUTF8.toList ++ data
  let four (n : Nat) := [(n / 2 ^ 24).toUInt8, (n / 2 ^ 16).toUInt8, (n / 2 ^ 8).toUInt8, n.toUInt8]
  four data.length ++ named ++ four (crc ⟨named.toArray⟩)

/-- A file with these parts of the image data. The sides are below 65,536. -/
private def fileOf (w h depth type lace : Nat) (more : List UInt8) (parts : List (List UInt8)) (after : List UInt8 := []) : File :=
  let two (n : Nat) := [(n / 256).toUInt8, n.toUInt8]
  ⟨(([0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a] : List UInt8) ++ chunkOf "IHDR" ([0, 0] ++ two w ++ [0, 0] ++ two h ++ [depth.toUInt8, type.toUInt8, 0, 0, lace.toUInt8]) ++
    more ++ parts.flatMap (chunkOf "IDAT") ++ after ++ chunkOf "IEND" []).toArray⟩

/-- These bytes in blocks without compression, one for each list -/
private def zlib (blocks : List (List UInt8)) : List UInt8 :=
  let sum := Deflate.adler32 ⟨blocks.flatten.toArray⟩
  [0x78, 1] ++ (blocks.zipIdx.flatMap fun (b, k) => [if k + 1 = blocks.length then 1 else 0, b.length.toUInt8, (b.length / 256).toUInt8, 255 - b.length.toUInt8, 255 - (b.length / 256).toUInt8] ++ b) ++
    [(sum / 2 ^ 24).toUInt8, (sum / 2 ^ 16).toUInt8, (sum / 256).toUInt8, sum.toUInt8]

/-- One white pixel. In the second file, the first of two chunks has the bytes of the row, but not the end of the block. In the third
    one, a chunk is empty. -/
private def white := fileOf 1 1 1 0 0 [] [zlib [[0, 128]]]
private def halves := fileOf 1 1 1 0 0 [] [[0x78, 1, 0x63, 0x68, 0], [0, 0, 0x82, 0, 0x81]]
private def empty := fileOf 1 1 1 0 0 [] [(zlib [[0, 128]]).take 5, [], (zlib [[0, 128]]).drop 5]
/-- Two rows with one pixel, which are transparent -/
private def clear := fileOf 1 2 8 0 0 (chunkOf "tRNS" [0, 9]) [zlib [[0, 9, 2, 0]]]
/-- Two pixels, and an orientation behind them -/
private def turned := fileOf 2 1 8 0 0 [] [zlib [[0, 1, 2]]]
  (chunkOf "eXIf" [0x4d, 0x4d, 0, 42, 0, 0, 0, 8, 0, 1, 1, 18, 0, 3, 0, 0, 0, 1, 0, 6, 0, 0, 0, 0, 0, 0])
/-- Three passes with one row each, and one with all seven of them -/
private def laced := fileOf 2 2 8 0 1 [] [zlib [[0, 1, 0, 2, 0, 3, 4]]]
/-- The first pass is complete when the first block and the first chunk end. -/
private def ended := fileOf 2 2 8 0 1 [] [(zlib [[0, 1], [0, 2, 0, 3, 4]]).take 9, (zlib [[0, 1], [0, 2, 0, 3, 4]]).drop 9]
private def seven := fileOf 5 5 8 0 1 [] [zlib [[2, 1, 2, 5, 2, 21, 25, 2, 3, 2, 20, 2, 11, 13, 15, 2, 2, 4, 2, 10, 10, 2, 10, 10, 2, 6, 7, 8, 9, 10, 2, 10, 10, 10, 10, 10]]]
/-- A block with codes of its own. The first chunk ends in the middle of their lengths. -/
private def lengths := fileOf 1 1 8 0 0 [] [[0x78, 1, 5, 0xc0, 0x81, 8, 0, 0, 0, 0, 0xa0], [0xfd, 0xa9, 0x8f, 0, 2, 0, 1]]
/-- The second pass has the filter Paeth, and the row above is only zeros. -/
private def above := fileOf 2 1 1 0 1 [] [zlib [[0, 128, 4, 0]]]
/-- The bits behind the only pixel count for the row below. -/
private def padding := fileOf 1 2 1 0 0 [] [zlib [[0, 0x7f, 2, 1]]]
/-- The transparent color has another lower byte than the pixel. -/
private def near := fileOf 1 1 16 2 0 (chunkOf "tRNS" [0, 1, 0, 2, 0, 4]) [zlib [[0, 0, 1, 0, 2, 0, 3]]]
/-- 129 of 65,535 is a little more than half a level. -/
private def faint := fileOf 1 1 16 4 0 [] [zlib [[0, 0xff, 0xff, 0, 129]]]
/-- An sRGB chunk, and a gamma that doesn't count -/
private def standard' := fileOf 1 1 8 2 0 (chunkOf "gAMA" [0, 1, 0x86, 0xa0] ++ chunkOf "sRGB" [0]) [zlib [[0, 128, 128, 128]]]
/-- Rows of a type with four samples, two of which go together, and a gamma -/
private def pairs := fileOf 2 5 8 6 0 [] [zlib [[1, 1, 2, 3, 4, 5, 6, 7, 8, 4, 1, 1, 1, 1, 9, 9, 9, 9, 4, 3, 1, 4, 1, 5, 9, 2, 6], [3, 1, 1, 1, 1, 9, 9, 9, 9, 2, 0, 0, 0, 0, 0, 0, 0, 0]]]
/-- Two rows with other filters, which only go together if somebody wants that -/
private def unlike := fileOf 1 2 8 2 0 [] [zlib [[0, 1, 2, 3, 2, 1, 1, 1]]]
/-- The last chunk is empty. -/
private def trailing := fileOf 1 1 1 0 0 [] [zlib [[0, 128]], []]
private def waiting : List Choice := [.chunk, .chunk, .call 1 (some 0)]
private def together : List Choice := [.chunk, .chunk, .call 10 none, .decode 2]
/-- 4095 blocks without anything are in front of the only row, or 2000 chunks. -/
private def blocks := fileOf 1 1 1 0 0 [] [zlib (List.replicate 4095 [] ++ [[0, 128]])]
private def chunks' := fileOf 1 1 1 0 0 [] (List.replicate 2000 [] ++ [zlib [[0, 128]]])
private def bright := fileOf 2 1 8 2 0 (chunkOf "gAMA" [0, 1, 0x86, 0xa0]) [zlib [[0, 10, 128, 200, 1, 2, 3]]]
private def few := fileOf 3 1 2 3 0 (chunkOf "PLTE" [1, 2, 3, 4, 5, 6, 7, 8, 9] ++ chunkOf "tRNS" [255, 0]) [zlib [[0, 0x18]]]
/-- So many rows that they go to the resizer: one pixel each, some of which are the same -/
private def tall (lace : Nat) := fileOf 1 513 8 0 lace [] [zlib (if lace = 0 then [(List.range 513).flatMap fun y => [if y % 5 = 1 then 2 else 0, if y % 5 = 1 then 0 else (y / 3).toUInt8]]
  else [(List.range 513).flatMap fun y => [1, (y * 7).toUInt8]])]

/- The right reader is right about all of them. -/
#guard [white, halves, empty, trailing, clear, turned, laced, ended, seven, lengths, above, padding, near, faint, standard', pairs, unlike, bright, few].all (reads · none == some true)
#guard [tall 0, tall 1, blocks, chunks'].all (reads · none == some true)
#guard reads unlike none together == some true && reads halves none waiting == some true && reads trailing none waiting == none

/- Every wrong one is wrong about one of them. -/
#guard reads white (some .black) == some false
#guard reads white (some .refuses) == some false
#guard reads clear (some .twice) == some false
#guard reads clear (some .missing) == some false
#guard reads turned (some .untold) == some false
#guard reads laced (some .onePass) == some false
#guard reads empty (some .stands) == some false
#guard reads halves (some .wantsEnd) == some false
#guard reads lengths (some .loses) == some false
#guard reads laced (some .skips) == some false
#guard reads above (some .carries) == some false
#guard reads padding (some .clears) == some false
#guard reads near (some .rounds) == some false
#guard reads faint (some .hides) == some false
#guard reads standard' (some .corrects) == some false
#guard reads clear (some .solid) == some false
-- `choose` never sees these.
#guard reads trailing (some .expects) == some true && reads trailing (some .expects) waiting == some false
#guard reads unlike (some .swaps) == some true && reads unlike (some .swaps) together == some false

end Kotsubu.Spec.Png.Runs
