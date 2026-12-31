import Spec.Loop
import Spec.Pointers

/-! # What native/vp8l.c, native/vp8l-writer.c and native/vp8l-any.c does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Writer.Followed

def lengthOrder : Array Nat := #[17, 18, 0, 1, 2, 3, 4, 5, 16, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]

def lengthExtra : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

def channelShift : Array Nat := #[8, 16, 0, 24]

structure Bits where
  out : Pointer
  bits : Nat
  used : Nat
  deriving Inhabited

structure Runs where
  symbol : (Nat → Nat)
  extra : (Nat → Nat)
  n : Int
  deriving Inhabited

structure Plain where
  size : Nat
  alpha : Int
  codes : (Nat → (Nat → Nat))
  head : (Nat → Nat)
  start : Nat
  bits : Nat
  used : Nat
  deriving Inhabited

structure Output where
  size : Nat
  behind : Nat
  deriving Inhabited

structure Tile where
  energy : Nat
  flat : Nat
  mode : Nat
  group : Nat
  greenRed : Int
  greenBlue : Int
  redBlue : Int
  deriving Inhabited

structure Top where
  out : Pointer
  bits : Nat
  used : Nat
  deriving Inhabited

/-- What output_write() changes and returns -/
structure OutputWriteGave where
  o : Output
  memory : Memory
  result : Int
  deriving Inhabited

/-- What output_space() changes and returns -/
structure OutputSpaceGave where
  o : Output
  room : Nat → Nat
  memory : Memory
  result : Pointer
  deriving Inhabited

/-- What output_used() changes and returns -/
structure OutputUsedGave where
  o : Output
  memory : Memory
  deriving Inhabited

/-- The functions that are only here with their types -/
structure Given where
  outputWrite : (calls : Nat) → Memory → (Output) → (Nat → Nat) → (Nat) → OutputWriteGave
  outputSpace : (calls : Nat) → Memory → (Output) → (Nat) → (Nat → Nat) → OutputSpaceGave
  outputUsed : (calls : Nat) → Memory → (Output) → (Nat) → OutputUsedGave

/-- size_of() -/
def sizeOf (uses : Nat) : Nat :=
  let zeros : Int := (31 - Nat.log2 (uses ||| 1) : Int)
  ((((31 - zeros) * 2 ^ 4) % 2 ^ 32).toNat ||| ((((uses <<< zeros.toNat) % 2 ^ 32) >>> 27) &&& 15))

/-- token_at() -/
def tokenAt (token : Nat → Nat) (tokens : Nat → Nat) (n : Nat) : Nat :=
  (token 0)

/-- code_at() -/
def codeAt (codes : Nat → Nat) (symbol : Nat) (size : Nat) (most : Nat) : Nat :=
  (codes symbol)

/-- put() -/
def put (b : Bits) (x : Nat) (n : Nat) : Bits :=
  let b := { b with bits := (b.bits ||| ((x <<< b.used) % 2 ^ 64)) }
  let b := { b with used := ((b.used + n) % 2 ^ 32) }
  b

/-- spill() -/
def spill (memory : Memory) (b : Bits) : Memory × Bits :=
  let memory := b.out.store memory 8 b.bits
  let b := { b with out := (b.out.move (((b.used / 8) : Nat) : Int)) }
  let b := { b with bits := (b.bits >>> (b.used &&& 56)) }
  let b := { b with used := (b.used &&& 7) }
  (memory, b)

/-- ordered() -/
def ordered (x : Nat) (length : Nat) : Nat :=
  let x := ((x <<< ((16 + (2 ^ 32 - length)) % 2 ^ 32)) % 2 ^ 32)
  let x := ((((x &&& 21845) <<< 1) % 2 ^ 32) ||| ((x >>> 1) &&& 21845))
  let x := ((((x &&& 13107) <<< 2) % 2 ^ 32) ||| ((x >>> 2) &&& 13107))
  let x := ((((x &&& 3855) <<< 4) % 2 ^ 32) ||| ((x >>> 4) &&& 3855))
  let x := ((((x &&& 255) <<< 8) % 2 ^ 32) ||| (x >>> 8))
  (x ||| ((length <<< 16) % 2 ^ 32))

/-- length_at() -/
def lengthAt (lengths : Nat → Nat) (i : Int) (n : Int) : Nat :=
  (lengths i.toNat)

/-- extra_at() -/
def extraAt (r : Runs) (i : Int) : Nat :=
  (r.extra i.toNat)

/-- entry() -/
def entry (code : Nat) : Nat :=
  let length : Nat := ((code >>> 16) &&& 15)
  ((if (length != 0) then ((((code &&& 65535) <<< ((64 + (2 ^ 32 - length)) % 2 ^ 32)) % 2 ^ 64) ||| length) else 0) : Nat)

/-- put_zeros() -/
def putZeros (b : Bits) : Bits :=
  let b := (put b 1 4)
  let b := (put b 1 4)
  let b := (put b 1 4)
  b

/-- put_near_codes() -/
def putNearCodes (memory : Memory) (b : Bits) : Memory × Bits :=
  let b := (putZeros b)
  let b := (put b 19 12)
  let after := spill memory b
  let memory := after.1
  let b := after.2
  (memory, b)

/-- subtract() -/
def subtract (a : Nat) (b : Nat) : Nat :=
  let high : Nat := (((a ||| 16711935) + (2 ^ 32 - (b &&& 4278255360))) % 2 ^ 32)
  let low : Nat := (((a ||| 4278255360) + (2 ^ 32 - (b &&& 16711935))) % 2 ^ 32)
  ((high &&& 4278255360) ||| (low &&& 16711935))

/-- less_green() -/
def lessGreen (pixel : Nat) : Nat :=
  (subtract pixel ((((pixel >>> 8) &&& 255) * 65537) % 2 ^ 32))

/-- less_near() -/
def lessNear (p : View) (stride : Int) (x : Int) (y : Int) : Nat :=
  let left : Nat := ((if (x != 0) then (lessGreen (p.get (-1))) else 0) : Nat)
  let above : Nat := ((if (y != 0) then (lessGreen (p.get (-stride))) else 0) : Nat)
  let near : Nat := ((if ((!(x != 0)) && (!(y != 0))) then 4278190080 else ((if (!(y != 0)) then left else ((if (!(x != 0)) then above else (((((left ^^^ above) >>> 1) &&& 2139062143) + (left &&& above)) % 2 ^ 32)) : Nat)) : Nat)) : Nat)
  (subtract (lessGreen (p.get 0)) near)

/-- at_offset() -/
def atOffset (table : Nat → Nat) (offset : Nat) : Nat :=
  (atByte 8 table offset)

/-- down() -/
def down (x : Nat) (n : Nat) : Nat :=
  (x >>> (n &&& 63))

/-! count_items() -/

namespace CountItems

structure State where
  items : Nat → Nat
  n : Nat
  uses : Nat → Nat
  i : Nat
  k : Nat
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (((s.i + 4) % 2 ^ 32) ≤ s.n))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with k := unknown "count_items.k" }
  let s := { s with k := partsOf 16 4 (fun «array index» => s.items (s.i + «array index»)) }
  let s := { s with uses := fun «array index» => if «array index» = (Int.bmod ((((s.k >>> 3) &&& 4095) : Nat) : Int) (2 ^ 64)).toNat then (((s.uses (Int.bmod ((((s.k >>> 3) &&& 4095) : Nat) : Int) (2 ^ 64)).toNat) + 1) % 2 ^ 32) else s.uses «array index» }
  let s := { s with uses := fun «array index» => if «array index» = (Int.bmod ((((s.k >>> 19) &&& 4095) : Nat) : Int) (2 ^ 64)).toNat then (((s.uses (Int.bmod ((((s.k >>> 19) &&& 4095) : Nat) : Int) (2 ^ 64)).toNat) + 1) % 2 ^ 32) else s.uses «array index» }
  let s := { s with uses := fun «array index» => if «array index» = (Int.bmod ((((s.k >>> 35) &&& 4095) : Nat) : Int) (2 ^ 64)).toNat then (((s.uses (Int.bmod ((((s.k >>> 35) &&& 4095) : Nat) : Int) (2 ^ 64)).toNat) + 1) % 2 ^ 32) else s.uses «array index» }
  let s := { s with uses := fun «array index» => if «array index» = (Int.bmod ((((s.k >>> 51) &&& 4095) : Nat) : Int) (2 ^ 64)).toNat then (((s.uses (Int.bmod ((((s.k >>> 51) &&& 4095) : Nat) : Int) (2 ^ 64)).toNat) + 1) % 2 ^ 32) else s.uses «array index» }
  let s := { s with i := ((s.i + 4) % 2 ^ 32) }
  s

def more2 (s : State) : Bool :=
  (decide (s.i < s.n))

def step2 (fuel : Nat) (s : State) : State :=
  let s := { s with uses := fun «array index» => if «array index» = (Int.bmod ((((((((s.items s.i) : Nat) : Int) >>> 3) % 2 ^ 32).toNat &&& 4095) : Nat) : Int) (2 ^ 32)).toNat then (((s.uses (Int.bmod ((((((((s.items s.i) : Nat) : Int) >>> 3) % 2 ^ 32).toNat &&& 4095) : Nat) : Int) (2 ^ 32)).toNat) + 1) % 2 ^ 32) else s.uses «array index» }
  let s := { s with i := ((s.i + 1) % 2 ^ 32) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with i := 0 }
  let s := loop fuel more1 (step1 fuel) s
  let s := loop fuel more2 (step2 fuel) s
  s

end CountItems

/-! sort_uses() -/

namespace SortUses

structure State where
  uses : Nat → Nat
  n : Int
  order : Nat → Nat
  room : Int
  i : Int
  now : Nat
  k : Int
  place : (Nat → Nat)
  most : Nat
  size : Nat
  next : Nat
  here : Nat
  deriving Inhabited

def more2 (s : State) : Bool :=
  ((decide (s.k > 0)) && (decide ((s.uses (Int.bmod (((((((s.order (s.k - 1).toNat) : Nat) : Int) % 2 ^ 32).toNat &&& ((s.room - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)).toNat) > s.now)))

def step2 (fuel : Nat) (s : State) : State :=
  let s := { s with order := fun «array index» => if «array index» = s.k.toNat then (s.order (s.k - 1).toNat) else s.order «array index» }
  let s := { s with k := (s.k - 1) }
  s

def more1 (s : State) : Bool :=
  (decide (s.i < s.n))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with now := (s.uses s.i.toNat) }
  let s := { s with k := s.i }
  let s := loop fuel more2 (step2 fuel) s
  let s := { s with order := fun «array index» => if «array index» = s.k.toNat then (s.i % 2 ^ 16).toNat else s.order «array index» }
  let s := { s with i := (s.i + 1) }
  s

def more3 (s : State) : Bool :=
  (decide (s.i < s.n))

def step3 (fuel : Nat) (s : State) : State :=
  let s := { s with size := (sizeOf (s.uses s.i.toNat)) }
  let s := { s with place := fun «array index» => if «array index» = s.size then (((s.place s.size) + 1) % 2 ^ 16) else s.place «array index» }
  let s := { s with most := ((if (decide (s.size > s.most)) then s.size else s.most) : Nat) }
  let s := { s with i := (s.i + 1) }
  s

def more4 (s : State) : Bool :=
  (decide (s.size ≤ s.most))

def step4 (fuel : Nat) (s : State) : State :=
  let s := { s with here := (s.place s.size) }
  let s := { s with place := fun «array index» => if «array index» = s.size then (s.next % 2 ^ 16) else s.place «array index» }
  let s := { s with next := ((s.next + s.here) % 2 ^ 32) }
  let s := { s with size := ((s.size + 1) % 2 ^ 32) }
  s

def more5 (s : State) : Bool :=
  (decide (s.i < s.n))

def step5 (fuel : Nat) (s : State) : State :=
  let before := (s.place (sizeOf (s.uses s.i.toNat)))
  let s := { s with place := fun «array index» => if «array index» = (sizeOf (s.uses s.i.toNat)) then (((s.place (sizeOf (s.uses s.i.toNat))) + 1) % 2 ^ 16) else s.place «array index» }
  let s := { s with order := fun «array index» => if «array index» = (Int.bmod ((((((before : Nat) : Int) % 2 ^ 32).toNat &&& ((s.room - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)).toNat then (s.i % 2 ^ 16).toNat else s.order «array index» }
  let s := { s with i := (s.i + 1) }
  s

def run (fuel : Nat) (s : State) : State :=
  if (decide (s.n ≤ 24)) then
    let s := { s with i := 0 }
    let s := loop fuel more1 (step1 fuel) s
    s
  else
    let s := { s with place := fun _ => 0 }
    let s := { s with most := 0 }
    let s := { s with i := 0 }
    let s := loop fuel more3 (step3 fuel) s
    let s := { s with size := 0 }
    let s := { s with next := 0 }
    let s := loop fuel more4 (step4 fuel) s
    let s := { s with i := 0 }
    let s := loop fuel more5 (step5 fuel) s
    s

end SortUses

/-! set_codes() -/

namespace SetCodes

structure State where
  counts : Nat → Nat
  length : Int
  n : Nat
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with counts := fun «array index» => if «array index» = s.length.toNat then s.n else s.counts «array index» }
  s

end SetCodes

/-! add_codes() -/

namespace AddCodes

structure State where
  counts : Nat → Nat
  length : Int
  n : Int
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with counts := fun «array index» => if «array index» = s.length.toNat then (((s.counts s.length.toNat) + (s.n % 2 ^ 32).toNat) % 2 ^ 32) else s.counts «array index» }
  s

end AddCodes

/-! count_leaves() -/

namespace CountLeaves

structure State where
  inner : Nat → Nat
  n : Int
  limit : Int
  counts : Nat → Nat
  left : Nat
  i : Int
  here : Nat
  setCodes : SetCodes.State
  space : Nat
  addCodes : AddCodes.State
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.i < s.limit))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with here := ((((2 * (s.inner (s.i - 1).toNat)) % 2 ^ 32) + (2 ^ 32 - (s.inner s.i.toNat))) % 2 ^ 32) }
  let s := { s with setCodes := SetCodes.run fuel { s.setCodes with counts := s.counts, length := s.i, n := s.here } }
  let s := { s with counts := s.setCodes.counts }
  let s := { s with left := ((s.left + (2 ^ 32 - s.here)) % 2 ^ 32) }
  let s := { s with i := (s.i + 1) }
  s

def more2 (s : State) : Bool :=
  (decide (s.i ≤ s.limit))

def step2 (fuel : Nat) (s : State) : State :=
  let s := { s with space := ((s.space + (((s.counts s.i.toNat) <<< (s.limit - s.i).toNat) % 2 ^ 32)) % 2 ^ 32) }
  let s := { s with i := (s.i + 1) }
  s

def more4 (s : State) : Bool :=
  ((decide (s.i > 1)) && (!((s.counts s.i.toNat) != 0)))

def step4 (fuel : Nat) (s : State) : State :=
  let s := { s with i := (s.i - 1) }
  s

def more3 (s : State) : Bool :=
  (decide (s.space > ((1 <<< s.limit.toNat) % 2 ^ 32)))

def step3 (fuel : Nat) (s : State) : State :=
  let s := { s with i := (s.limit - 1) }
  let s := loop fuel more4 (step4 fuel) s
  let s := { s with addCodes := AddCodes.run fuel { s.addCodes with counts := s.counts, length := s.limit, n := (-1) } }
  let s := { s with counts := s.addCodes.counts }
  let s := { s with addCodes := AddCodes.run fuel { s.addCodes with counts := s.counts, length := s.i, n := (-1) } }
  let s := { s with counts := s.addCodes.counts }
  let s := { s with addCodes := AddCodes.run fuel { s.addCodes with counts := s.counts, length := (s.i + 1), n := 2 } }
  let s := { s with counts := s.addCodes.counts }
  let s := { s with space := ((s.space + (2 ^ 32 - 1)) % 2 ^ 32) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with left := (s.n % 2 ^ 32).toNat }
  let s := { s with counts := fun «array index» => if «array index» = 0 then 0 else s.counts «array index» }
  let s := { s with i := 1 }
  let s := loop fuel more1 (step1 fuel) s
  let s := { s with setCodes := SetCodes.run fuel { s.setCodes with counts := s.counts, length := s.limit, n := s.left } }
  let s := { s with counts := s.setCodes.counts }
  let s := { s with space := 0 }
  let s := { s with i := 1 }
  let s := loop fuel more2 (step2 fuel) s
  let s := loop fuel more3 (step3 fuel) s
  s

end CountLeaves

/-! count_lengths() -/

namespace CountLengths

structure State where
  order : Nat → Nat
  n : Int
  uses : Nat → Nat
  room : Int
  limit : Int
  counts : Nat → Nat
  leaves : (Nat → Nat)
  nodes : (Nat → Nat)
  parent : (Nat → Nat)
  depth : (Nat → Nat)
  inner : (Nat → Nat)
  root : Int
  i : Int
  next : Int
  leaf : Int
  node : Int
  sum : Nat
  a : Nat
  b : Nat
  isNode : Int
  d : Int
  countLeaves : CountLeaves.State
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.i < s.n))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with leaves := fun «array index» => if «array index» = s.i.toNat then (s.uses (Int.bmod (((((((s.order s.i.toNat) : Nat) : Int) % 2 ^ 32).toNat &&& ((s.room - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)).toNat) else s.leaves «array index» }
  let s := { s with i := (s.i + 1) }
  s

def more3 (s : State) : Bool :=
  (decide (s.i < 2))

def step3 (fuel : Nat) (s : State) : State :=
  let s := { s with a := (s.leaves s.leaf.toNat) }
  let s := { s with b := (s.nodes s.node.toNat) }
  let s := { s with isNode := ((decide (s.b < s.a)).toNat : Int) }
  let s := { s with sum := ((s.sum + ((if (s.isNode != 0) then s.b else s.a) : Nat)) % 2 ^ 32) }
  let s := { s with parent := fun «array index» => if «array index» = s.node.toNat then (s.next % 2 ^ 16).toNat else s.parent «array index» }
  let s := { s with node := (s.node + s.isNode) }
  let s := { s with leaf := (s.leaf + ((!(s.isNode != 0)).toNat : Int)) }
  let s := { s with i := (s.i + 1) }
  s

def more2 (s : State) : Bool :=
  (decide (s.next ≤ s.root))

def step2 (fuel : Nat) (s : State) : State :=
  let s := { s with sum := 0 }
  let s := { s with i := 0 }
  let s := loop fuel more3 (step3 fuel) s
  let s := { s with nodes := fun «array index» => if «array index» = s.next.toNat then s.sum else s.nodes «array index» }
  let s := { s with nodes := fun «array index» => if «array index» = (s.next + 1).toNat then 4294967295 else s.nodes «array index» }
  let s := { s with next := (s.next + 1) }
  s

def more4 (s : State) : Bool :=
  (decide (s.i ≥ 0))

def step4 (fuel : Nat) (s : State) : State :=
  let s := { s with d := ((((s.depth (Int.tmod (((s.parent s.i.toNat) : Nat) : Int) 2048).toNat) : Nat) : Int) + 1) }
  let s := { s with depth := fun «array index» => if «array index» = s.i.toNat then (((if (decide (s.d < s.limit)) then s.d else s.limit) : Int) % 2 ^ 8).toNat else s.depth «array index» }
  let s := { s with inner := fun «array index» => if «array index» = (s.depth s.i.toNat) then (((s.inner (s.depth s.i.toNat)) + 1) % 2 ^ 32) else s.inner «array index» }
  let s := { s with i := (s.i - 1) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with leaves := unknown "count_lengths.leaves" }
  let s := { s with nodes := unknown "count_lengths.nodes" }
  let s := { s with parent := unknown "count_lengths.parent" }
  let s := { s with depth := unknown "count_lengths.depth" }
  let s := { s with inner := fun _ => 0 }
  let s := { s with root := (s.n - 2) }
  let s := { s with i := 0 }
  let s := loop fuel more1 (step1 fuel) s
  let s := { s with nodes := fun «array index» => if «array index» = 0 then 4294967295 else s.nodes «array index» }
  let s := { s with leaves := fun «array index» => if «array index» = s.n.toNat then (s.nodes 0) else s.leaves «array index» }
  let s := { s with next := 0 }
  let s := { s with leaf := 0 }
  let s := { s with node := 0 }
  let s := loop fuel more2 (step2 fuel) s
  let s := { s with depth := fun «array index» => if «array index» = s.root.toNat then 0 else s.depth «array index» }
  let s := { s with inner := fun «array index» => if «array index» = 0 then 1 else s.inner «array index» }
  let s := { s with i := (s.root - 1) }
  let s := loop fuel more4 (step4 fuel) s
  let s := { s with countLeaves := CountLeaves.run fuel { s.countLeaves with inner := s.inner, n := s.n, limit := s.limit, counts := s.counts } }
  let s := { s with counts := s.countLeaves.counts }
  s

end CountLengths

/-! make_lengths() -/

namespace MakeLengths

structure State where
  uses : Nat → Nat
  n : Int
  room : Int
  limit : Int
  lengths : Nat → Nat
  counts : Nat → Nat
  order : (Nat → Nat)
  bits : Nat
  sortUses : SortUses.State
  countLengths : CountLengths.State
  i : Nat
  length : Int
  «end» : Nat
  k : Nat
  result : Nat
  deriving Inhabited

def more2 (s : State) : Bool :=
  (decide (s.i < s.«end»))

def step2 (fuel : Nat) (s : State) : State :=
  let s := { s with k := ((Int.bmod (((((((s.order s.i) : Nat) : Int) % 2 ^ 32).toNat &&& ((s.room - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)) % 2 ^ 32).toNat }
  let s := { s with lengths := fun «array index» => if «array index» = s.k then (s.length % 2 ^ 8).toNat else s.lengths «array index» }
  let s := { s with bits := ((s.bits + (((s.uses s.k) * (s.length % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32) }
  let s := { s with i := ((s.i + 1) % 2 ^ 32) }
  s

def more1 (s : State) : Bool :=
  (decide (s.length > 0))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with «end» := ((if (decide ((s.counts s.length.toNat) < (((s.n % 2 ^ 32).toNat + (2 ^ 32 - s.i)) % 2 ^ 32))) then ((s.i + (s.counts s.length.toNat)) % 2 ^ 32) else (s.n % 2 ^ 32).toNat) : Nat) }
  let s := loop fuel more2 (step2 fuel) s
  let s := { s with length := (s.length - 1) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with order := unknown "make_lengths.order" }
  let s := { s with bits := 0 }
  let s := { s with sortUses := SortUses.run fuel { s.sortUses with uses := s.uses, n := s.n, order := s.order, room := s.room } }
  let s := { s with order := s.sortUses.order }
  let s := { s with countLengths := CountLengths.run fuel { s.countLengths with order := s.order, n := s.n, uses := s.uses, room := s.room, limit := s.limit, counts := s.counts } }
  let s := { s with counts := s.countLengths.counts }
  let s := { s with i := 0 }
  let s := { s with length := s.limit }
  let s := loop fuel more1 (step1 fuel) s
  { s with result := s.bits }

end MakeLengths

/-! write_tokens() -/

namespace WriteTokens

structure State where
  b : Bits
  tokens : Nat → Nat
  n : Nat
  codes : Nat → Nat
  out : Pointer
  bits : Nat
  used : Nat
  i : Nat
  token : Nat
  code : Nat
  x : Nat
  memory : Memory
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.i < s.n))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with token := (tokenAt (fun «array index» => s.tokens (s.i + «array index»)) s.tokens s.n) }
  let s := { s with code := (codeAt s.codes (s.token &&& 511) 512 15) }
  let s := { s with x := ((s.code &&& 65535) ||| (((s.token >>> 13) <<< (s.code >>> 16)) % 2 ^ 32)) }
  let s := { s with bits := (s.bits ||| ((s.x <<< s.used) % 2 ^ 64)) }
  let s := { s with used := ((s.used + (((s.code >>> 16) + ((s.token >>> 9) &&& 15)) % 2 ^ 32)) % 2 ^ 32) }
  let s := { s with memory := s.out.store s.memory 8 s.bits }
  let s := { s with out := (s.out.move (((s.used / 8) : Nat) : Int)) }
  let s := { s with bits := (s.bits >>> (s.used &&& 56)) }
  let s := { s with used := (s.used &&& 7) }
  let s := { s with i := ((s.i + 1) % 2 ^ 32) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with out := s.b.out }
  let s := { s with bits := s.b.bits }
  let s := { s with used := s.b.used }
  let s := { s with i := 0 }
  let s := loop fuel more1 (step1 fuel) s
  let s := { s with b := ({ out := s.out, bits := s.bits, used := s.used } : Bits) }
  s

end WriteTokens

/-! find_symbols() -/

namespace FindSymbols

structure State where
  uses : Nat → Nat
  size : Int
  symbols : Nat → Nat
  some : Nat → Nat
  n : Int
  i : Int
  zero : Four
  hits : Nat
  symbol : Int
  result : Int
  deriving Inhabited

def more2 (s : State) : Bool :=
  (s.hits != 0)

def step2 (fuel : Nat) (s : State) : State :=
  let s := { s with symbol := (s.i + (trailingZeros 32 s.hits : Int)) }
  let s := { s with symbols := fun «array index» => if «array index» = s.n.toNat then (s.symbol % 2 ^ 16).toNat else s.symbols «array index» }
  let before := s.n
  let s := { s with n := (s.n + 1) }
  let s := { s with some := fun «array index» => if «array index» = before.toNat then (s.uses s.symbol.toNat) else s.some «array index» }
  let s := { s with hits := (s.hits &&& ((s.hits + (2 ^ 32 - 1)) % 2 ^ 32)) }
  s

def more1 (s : State) : Bool :=
  (decide (s.i < s.size))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with zero := (fun _ => 0) }
  let s := { s with hits := (Four.mask (Four.differ (fun «array index» => s.uses (s.i.toNat + «array index»)) s.zero)) }
  let s := loop fuel more2 (step2 fuel) s
  let s := { s with i := (s.i + 4) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with n := 0 }
  let s := { s with i := 0 }
  let s := loop fuel more1 (step1 fuel) s
  { s with result := s.n }

end FindSymbols

/-! number_codes() -/

namespace NumberCodes

structure State where
  symbols : Nat → Nat
  n : Int
  lengths : Nat → Nat
  limit : Int
  counts : Nat → Nat
  codes : Nat → Nat
  size : Int
  next : (Nat → Nat)
  i : Int
  length : Nat
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.i ≤ s.limit))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with next := fun «array index» => if «array index» = s.i.toNat then (((((s.next (s.i - 1).toNat) + (s.counts (s.i - 1).toNat)) % 2 ^ 32) <<< 1) % 2 ^ 32) else s.next «array index» }
  let s := { s with i := (s.i + 1) }
  s

def more2 (s : State) : Bool :=
  (decide (s.i < s.n))

def step2 (fuel : Nat) (s : State) : State :=
  let s := { s with length := ((Int.bmod (((((((s.lengths s.i.toNat) : Nat) : Int) % 2 ^ 32).toNat &&& (s.limit % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)) % 2 ^ 32).toNat }
  let before := (s.next s.length)
  let s := { s with next := fun «array index» => if «array index» = s.length then (((s.next s.length) + 1) % 2 ^ 32) else s.next «array index» }
  let s := { s with codes := fun «array index» => if «array index» = (Int.bmod (((((((s.symbols s.i.toNat) : Nat) : Int) % 2 ^ 32).toNat &&& ((s.size - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)).toNat then (ordered before s.length) else s.codes «array index» }
  let s := { s with i := (s.i + 1) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with next := fun _ => 0 }
  let s := { s with i := 2 }
  let s := loop fuel more1 (step1 fuel) s
  let s := { s with i := 0 }
  let s := loop fuel more2 (step2 fuel) s
  s

end NumberCodes

/-! make_byte_codes() -/

namespace MakeByteCodes

structure State where
  symbols : Nat → Nat
  n : Int
  lengths : Nat → Nat
  counts : Nat → Nat
  codes : Nat → Nat
  numberCodes : NumberCodes.State
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with numberCodes := NumberCodes.run fuel { s.numberCodes with symbols := s.symbols, n := s.n, lengths := s.lengths, limit := 15, counts := s.counts, codes := s.codes, size := 256 } }
  let s := { s with codes := s.numberCodes.codes }
  s

end MakeByteCodes

/-! make_token_codes() -/

namespace MakeTokenCodes

structure State where
  symbols : Nat → Nat
  n : Int
  lengths : Nat → Nat
  counts : Nat → Nat
  codes : Nat → Nat
  numberCodes : NumberCodes.State
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with numberCodes := NumberCodes.run fuel { s.numberCodes with symbols := s.symbols, n := s.n, lengths := s.lengths, limit := 15, counts := s.counts, codes := s.codes, size := 512 } }
  let s := { s with codes := s.numberCodes.codes }
  s

end MakeTokenCodes

/-! make_wide_codes() -/

namespace MakeWideCodes

structure State where
  symbols : Nat → Nat
  n : Int
  lengths : Nat → Nat
  counts : Nat → Nat
  codes : Nat → Nat
  numberCodes : NumberCodes.State
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with numberCodes := NumberCodes.run fuel { s.numberCodes with symbols := s.symbols, n := s.n, lengths := s.lengths, limit := 15, counts := s.counts, codes := s.codes, size := 2048 } }
  let s := { s with codes := s.numberCodes.codes }
  s

end MakeWideCodes

/-! add_run() -/

namespace AddRun

structure State where
  r : Runs
  symbol : Int
  extra : Int
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with r := { s.r with symbol := fun «array index» => if «array index» = s.r.n.toNat then (s.symbol % 2 ^ 8).toNat else s.r.symbol «array index» } }
  let before := s.r.n
  let s := { s with r := { s.r with n := (s.r.n + 1) } }
  let s := { s with r := { s.r with extra := fun «array index» => if «array index» = before.toNat then (s.extra % 2 ^ 8).toNat else s.r.extra «array index» } }
  s

end AddRun

/-! add_length() -/

namespace AddLength

structure State where
  r : Runs
  length : Int
  times : Int
  addRun : AddRun.State
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := if (decide (s.times > 0)) then
      let s := { s with addRun := AddRun.run fuel { s.addRun with r := s.r, symbol := s.length, extra := 0 } }
      let s := { s with r := s.addRun.r }
      s
    else
      s
  let s := if (decide (s.times > 1)) then
      let s := { s with addRun := AddRun.run fuel { s.addRun with r := s.r, symbol := s.length, extra := 0 } }
      let s := { s with r := s.addRun.r }
      s
    else
      s
  s

end AddLength

/-! add_zeros() -/

namespace AddZeros

structure State where
  r : Runs
  n : Int
  part : Int
  addRun : AddRun.State
  addLength : AddLength.State
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.n > 10))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with part := ((if (decide (s.n > 138)) then 138 else s.n) : Int) }
  let s := { s with addRun := AddRun.run fuel { s.addRun with r := s.r, symbol := 18, extra := (s.part - 11) } }
  let s := { s with r := s.addRun.r }
  let s := { s with n := (s.n - s.part) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := loop fuel more1 (step1 fuel) s
  let s := if (decide (s.n > 2)) then
      let s := { s with addRun := AddRun.run fuel { s.addRun with r := s.r, symbol := 17, extra := (s.n - 3) } }
      let s := { s with r := s.addRun.r }
      s
    else
      let s := { s with addLength := AddLength.run fuel { s.addLength with r := s.r, length := 0, times := s.n } }
      let s := { s with r := s.addLength.r }
      s
  s

end AddZeros

/-! add_lengths() -/

namespace AddLengths

structure State where
  r : Runs
  symbols : Nat → Nat
  n : Int
  lengths : Nat → Nat
  size : Int
  «end» : Int
  last : Int
  i : Int
  broken1 : Bool
  first : Int
  length : Int
  run : Int
  addZeros : AddZeros.State
  addRun : AddRun.State
  part : Int
  addLength : AddLength.State
  deriving Inhabited

def more2 (s : State) : Bool :=
  ((((decide ((s.i + s.run) < s.n)) && ((((s.symbols (s.i + s.run).toNat) : Nat) : Int) == (s.first + s.run))) && (decide ((s.first + s.run) < s.size))) && ((((s.lengths (s.i + s.run).toNat) : Nat) : Int) == s.length))

def step2 (fuel : Nat) (s : State) : State :=
  let s := { s with run := (s.run + 1) }
  s

def more3 (s : State) : Bool :=
  (decide (s.run > 2))

def step3 (fuel : Nat) (s : State) : State :=
  let s := { s with part := ((if (decide (s.run > 6)) then 6 else s.run) : Int) }
  let s := { s with addRun := AddRun.run fuel { s.addRun with r := s.r, symbol := 16, extra := (s.part - 3) } }
  let s := { s with r := s.addRun.r }
  let s := { s with run := (s.run - s.part) }
  s

def more1 (s : State) : Bool :=
  ((!s.broken1) && (decide (s.i < s.n)))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with first := (((s.symbols s.i.toNat) : Nat) : Int) }
  if ((decide (s.first < s.«end»)) || (decide (s.first ≥ s.size))) then
    { s with broken1 := true }
  else
    let s := { s with length := (((s.lengths s.i.toNat) : Nat) : Int) }
    let s := { s with run := 1 }
    let s := loop fuel more2 (step2 fuel) s
    let s := { s with addZeros := AddZeros.run fuel { s.addZeros with r := s.r, n := (s.first - s.«end») } }
    let s := { s with r := s.addZeros.r }
    let s := { s with «end» := (s.first + s.run) }
    let s := { s with i := (s.i + s.run) }
    let s := if (s.length != s.last) then
        let s := { s with addRun := AddRun.run fuel { s.addRun with r := s.r, symbol := s.length, extra := 0 } }
        let s := { s with r := s.addRun.r }
        let s := { s with run := (s.run - 1) }
        s
      else
        s
    let s := { s with last := s.length }
    let s := loop fuel more3 (step3 fuel) s
    let s := { s with addLength := AddLength.run fuel { s.addLength with r := s.r, length := s.length, times := s.run } }
    let s := { s with r := s.addLength.r }
    s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with «end» := 0 }
  let s := { s with last := 8 }
  let s := { s with i := 0 }
  let s := { s with broken1 := false }
  let s := loop fuel more1 (step1 fuel) s
  s

end AddLengths

/-! make_length_codes() -/

namespace MakeLengthCodes

structure State where
  symbols : Nat → Nat
  n : Int
  lengths : Nat → Nat
  counts : Nat → Nat
  codes : Nat → Nat
  numberCodes : NumberCodes.State
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with numberCodes := NumberCodes.run fuel { s.numberCodes with symbols := s.symbols, n := s.n, lengths := s.lengths, limit := 7, counts := s.counts, codes := s.codes, size := 32 } }
  let s := { s with codes := s.numberCodes.codes }
  s

end MakeLengthCodes

/-! write_lengths() -/

namespace WriteLengths

structure State where
  b : Bits
  symbols : Nat → Nat
  n : Int
  lengths : Nat → Nat
  size : Int
  r : Runs
  addLengths : AddLengths.State
  uses : (Nat → Nat)
  codes : (Nat → Nat)
  some : (Nat → Nat)
  counts : (Nat → Nat)
  used : (Nat → Nat)
  bits : (Nat → Nat)
  few : (Nat → Nat)
  m : Int
  listed : Int
  i : Int
  makeLengths : MakeLengths.State
  makeLengthCodes : MakeLengthCodes.State
  t : Bits
  more : Nat
  wide : Nat
  symbol : Int
  code : Nat
  memory : Memory
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.i < s.r.n))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with uses := fun «array index» => if «array index» = (Int.bmod (((((((s.r.symbol s.i.toNat) : Nat) : Int) % 2 ^ 32).toNat &&& 31) : Nat) : Int) (2 ^ 32)).toNat then (((s.uses (Int.bmod (((((((s.r.symbol s.i.toNat) : Nat) : Int) % 2 ^ 32).toNat &&& 31) : Nat) : Int) (2 ^ 32)).toNat) + 1) % 2 ^ 32) else s.uses «array index» }
  let s := { s with i := (s.i + 1) }
  s

def more2 (s : State) : Bool :=
  (decide (s.i < 19))

def step2 (fuel : Nat) (s : State) : State :=
  let s := if ((s.uses s.i.toNat) != 0) then
      let s := { s with used := fun «array index» => if «array index» = s.m.toNat then (s.i % 2 ^ 16).toNat else s.used «array index» }
      let before := s.m
      let s := { s with m := (s.m + 1) }
      let s := { s with some := fun «array index» => if «array index» = before.toNat then (s.uses s.i.toNat) else s.some «array index» }
      s
    else
      s
  let s := { s with i := (s.i + 1) }
  s

def more3 (s : State) : Bool :=
  (decide (s.i < s.m))

def step3 (fuel : Nat) (s : State) : State :=
  let s := { s with bits := fun «array index» => if «array index» = (Int.tmod (((s.used s.i.toNat) : Nat) : Int) 32).toNat then ((lengthAt s.few s.i s.m) % 2 ^ 8) else s.bits «array index» }
  let s := { s with i := (s.i + 1) }
  s

def more4 (s : State) : Bool :=
  ((decide (s.listed > 4)) && (!((s.bits lengthOrder[(s.listed - 1).toNat]!) != 0)))

def step4 (fuel : Nat) (s : State) : State :=
  let s := { s with listed := (s.listed - 1) }
  s

def more5 (s : State) : Bool :=
  (decide (s.i < s.listed))

def step5 (fuel : Nat) (s : State) : State :=
  let s := { s with t := (put s.t (lengthAt s.bits ((lengthOrder[s.i.toNat]! : Nat) : Int) 32) 3) }
  let after := spill s.memory s.t
  let s := { s with memory := after.1 }
  let s := { s with t := after.2 }
  let s := { s with i := (s.i + 1) }
  s

def more6 (s : State) : Bool :=
  (decide (s.i < s.r.n))

def step6 (fuel : Nat) (s : State) : State :=
  let s := { s with symbol := (Int.bmod (((((((s.r.symbol s.i.toNat) : Nat) : Int) % 2 ^ 32).toNat &&& 31) : Nat) : Int) (2 ^ 32)) }
  let after := spill s.memory s.t
  let s := { s with memory := after.1 }
  let s := { s with t := after.2 }
  let s := { s with code := (codeAt s.codes (s.symbol % 2 ^ 32).toNat 32 7) }
  let s := { s with t := (put s.t (s.code &&& 65535) (s.code >>> 16)) }
  let s := { s with t := (put s.t (extraAt s.r s.i) lengthExtra[s.symbol.toNat]!) }
  let s := { s with i := (s.i + 1) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with r := unknown "write_lengths.r" }
  let s := { s with r := { s.r with n := 0 } }
  let s := { s with addLengths := AddLengths.run fuel { s.addLengths with r := s.r, symbols := s.symbols, n := s.n, lengths := s.lengths, size := s.size } }
  let s := { s with r := s.addLengths.r }
  let s := { s with uses := fun _ => 0 }
  let s := { s with codes := fun _ => 0 }
  let s := { s with some := unknown "write_lengths.some" }
  let s := { s with counts := unknown "write_lengths.counts" }
  let s := { s with used := unknown "write_lengths.used" }
  let s := { s with bits := fun _ => 0 }
  let s := { s with few := unknown "write_lengths.few" }
  let s := { s with m := 0 }
  let s := { s with listed := 19 }
  let s := { s with i := 0 }
  let s := loop fuel more1 (step1 fuel) s
  let s := { s with i := 0 }
  let s := loop fuel more2 (step2 fuel) s
  let s := if (decide (s.m > 1)) then
      let s := { s with makeLengths := MakeLengths.run fuel { s.makeLengths with uses := s.some, n := s.m, room := 32, limit := 7, lengths := s.few, counts := s.counts } }
      let s := { s with few := s.makeLengths.lengths }
      let s := { s with counts := s.makeLengths.counts }
      let s := { s with makeLengthCodes := MakeLengthCodes.run fuel { s.makeLengthCodes with symbols := s.used, n := s.m, lengths := s.few, counts := s.counts, codes := s.codes } }
      let s := { s with codes := s.makeLengthCodes.codes }
      let s := { s with i := 0 }
      let s := loop fuel more3 (step3 fuel) s
      s
    else
      let s := { s with bits := fun «array index» => if «array index» = (Int.tmod (((s.used 0) : Nat) : Int) 32).toNat then 1 else s.bits «array index» }
      s
  let s := loop fuel more4 (step4 fuel) s
  let s := { s with t := s.b }
  let s := { s with t := (put s.t (((s.listed - 4) * 2 ^ 1) % 2 ^ 64).toNat 5) }
  let s := { s with i := 0 }
  let s := loop fuel more5 (step5 fuel) s
  let s := { s with more := (((if (decide (s.r.n > 2)) then (s.r.n - 2) else 0) : Int) % 2 ^ 32).toNat }
  let s := { s with wide := (((31 - (31 - Nat.log2 (s.more ||| 1) : Int)).tdiv 2) % 2 ^ 32).toNat }
  let s := { s with t := (put s.t (1 ||| ((s.wide <<< 1) % 2 ^ 32)) 4) }
  let s := { s with t := (put s.t s.more ((2 + ((2 * s.wide) % 2 ^ 32)) % 2 ^ 32)) }
  let s := { s with i := 0 }
  let s := loop fuel more6 (step6 fuel) s
  let after := spill s.memory s.t
  let s := { s with memory := after.1 }
  let s := { s with t := after.2 }
  let s := { s with b := s.t }
  s

end WriteLengths

/-! write_any_code() -/

namespace WriteAnyCode

structure State where
  b : Bits
  uses : Nat → Nat
  size : Int
  codes : Nat → Nat
  entries : Int
  symbols : (Nat → Nat)
  some : (Nat → Nat)
  counts : (Nat → Nat)
  lengths : (Nat → Nat)
  n : Int
  findSymbols : FindSymbols.State
  result : Nat
  first : Nat
  wide : Nat
  bits : Nat
  makeLengths : MakeLengths.State
  makeByteCodes : MakeByteCodes.State
  makeTokenCodes : MakeTokenCodes.State
  makeWideCodes : MakeWideCodes.State
  writeLengths : WriteLengths.State
  memory : Memory
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with symbols := unknown "write_any_code.symbols" }
  let s := { s with some := unknown "write_any_code.some" }
  let s := { s with counts := unknown "write_any_code.counts" }
  let s := { s with lengths := unknown "write_any_code.lengths" }
  let s := { s with findSymbols := FindSymbols.run fuel { s.findSymbols with uses := s.uses, size := s.size, symbols := s.symbols, some := s.some } }
  let s := { s with symbols := s.findSymbols.symbols }
  let s := { s with some := s.findSymbols.some }
  let s := { s with n := s.findSymbols.result }
  if (!(s.n != 0)) then
    let s := { s with b := (put s.b 1 4) }
    let after := spill s.memory s.b
    let s := { s with memory := after.1 }
    let s := { s with b := after.2 }
    { s with result := 0 }
  else
    if (((s.n == 1) || (s.n == 2)) && (decide ((((s.symbols (s.n - 1).toNat) : Nat) : Int) < 256))) then
      let s := { s with first := (s.symbols 0) }
      let s := { s with wide := (decide (s.first > 1)).toNat }
      let s := { s with b := (put s.b (((Int.bmod (((1 ||| (((s.n - 1) * 2 ^ 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)) % 2 ^ 32).toNat ||| ((s.wide <<< 2) % 2 ^ 32)) 3) }
      let s := { s with b := (put s.b s.first (((if (s.wide != 0) then 8 else 1) : Int) % 2 ^ 32).toNat) }
      let s := { s with codes := fun «array index» => if «array index» = (s.first &&& ((s.entries - 1) % 2 ^ 32).toNat) then (((s.n - 1) * 2 ^ 16) % 2 ^ 32).toNat else s.codes «array index» }
      let s := if (s.n == 2) then
          let s := { s with b := (put s.b (s.symbols 1) 8) }
          let s := { s with codes := fun «array index» => if «array index» = (Int.bmod (((((((s.symbols 1) : Nat) : Int) % 2 ^ 32).toNat &&& ((s.entries - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)).toNat then 65537 else s.codes «array index» }
          s
        else
          s
      let after := spill s.memory s.b
      let s := { s with memory := after.1 }
      let s := { s with b := after.2 }
      { s with result := ((if (s.n == 2) then (((s.some 0) + (s.some 1)) % 2 ^ 32) else 0) : Nat) }
    else
      let s := if (s.n == 1) then
          let s := { s with symbols := fun «array index» => if «array index» = 1 then (s.symbols 0) else s.symbols «array index» }
          let s := { s with some := fun «array index» => if «array index» = 1 then (s.some 0) else s.some «array index» }
          let s := { s with symbols := fun «array index» => if «array index» = 0 then 0 else s.symbols «array index» }
          let s := { s with some := fun «array index» => if «array index» = 0 then 0 else s.some «array index» }
          let s := { s with n := 2 }
          s
        else
          s
      let s := { s with makeLengths := MakeLengths.run fuel { s.makeLengths with uses := s.some, n := s.n, room := 2048, limit := 15, lengths := s.lengths, counts := s.counts } }
      let s := { s with lengths := s.makeLengths.lengths }
      let s := { s with counts := s.makeLengths.counts }
      let s := { s with bits := s.makeLengths.result }
      let s := if (s.entries == 256) then
          let s := { s with makeByteCodes := MakeByteCodes.run fuel { s.makeByteCodes with symbols := s.symbols, n := s.n, lengths := s.lengths, counts := s.counts, codes := s.codes } }
          let s := { s with codes := s.makeByteCodes.codes }
          s
        else
          let s := if (s.entries == 512) then
              let s := { s with makeTokenCodes := MakeTokenCodes.run fuel { s.makeTokenCodes with symbols := s.symbols, n := s.n, lengths := s.lengths, counts := s.counts, codes := s.codes } }
              let s := { s with codes := s.makeTokenCodes.codes }
              s
            else
              let s := { s with makeWideCodes := MakeWideCodes.run fuel { s.makeWideCodes with symbols := s.symbols, n := s.n, lengths := s.lengths, counts := s.counts, codes := s.codes } }
              let s := { s with codes := s.makeWideCodes.codes }
              s
          s
      let s := { s with writeLengths := WriteLengths.run fuel { s.writeLengths with b := s.b, symbols := s.symbols, n := s.n, lengths := s.lengths, size := s.size, memory := s.memory } }
      let s := { s with memory := s.writeLengths.memory }
      let s := { s with b := s.writeLengths.b }
      { s with result := s.bits }

end WriteAnyCode

/-! write_wide_code() -/

namespace WriteWideCode

structure State where
  b : Bits
  uses : Nat → Nat
  size : Int
  codes : Nat → Nat
  result : Nat
  writeAnyCode : WriteAnyCode.State
  memory : Memory
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with writeAnyCode := WriteAnyCode.run fuel { s.writeAnyCode with b := s.b, uses := s.uses, size := s.size, codes := s.codes, entries := 2048, memory := s.memory } }
  let s := { s with memory := s.writeAnyCode.memory }
  let s := { s with b := s.writeAnyCode.b }
  let s := { s with codes := s.writeAnyCode.codes }
  { s with result := s.writeAnyCode.result }

end WriteWideCode

/-! fill_entries() -/

namespace FillEntries

structure State where
  codes : Nat → Nat
  n : Int
  entries : Nat → Nat
  i : Int
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.i < s.n))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with entries := fun «array index» => if «array index» = s.i.toNat then (entry (s.codes s.i.toNat)) else s.entries «array index» }
  let s := { s with i := (s.i + 1) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with i := 0 }
  let s := loop fuel more1 (step1 fuel) s
  s

end FillEntries

/-! write_wide_entries() -/

namespace WriteWideEntries

structure State where
  b : Bits
  uses : Nat → Nat
  size : Int
  entries : Nat → Nat
  codes : (Nat → Nat)
  bits : Nat
  writeWideCode : WriteWideCode.State
  fillEntries : FillEntries.State
  result : Nat
  memory : Memory
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with codes := fun _ => 0 }
  let s := { s with writeWideCode := WriteWideCode.run fuel { s.writeWideCode with b := s.b, uses := s.uses, size := s.size, codes := s.codes, memory := s.memory } }
  let s := { s with memory := s.writeWideCode.memory }
  let s := { s with b := s.writeWideCode.b }
  let s := { s with codes := s.writeWideCode.codes }
  let s := { s with bits := s.writeWideCode.result }
  let s := { s with fillEntries := FillEntries.run fuel { s.fillEntries with codes := s.codes, n := 1304, entries := s.entries } }
  let s := { s with entries := s.fillEntries.entries }
  { s with result := s.bits }

end WriteWideEntries

/-! write_byte_code() -/

namespace WriteByteCode

structure State where
  b : Bits
  uses : Nat → Nat
  codes : Nat → Nat
  result : Nat
  writeAnyCode : WriteAnyCode.State
  memory : Memory
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with writeAnyCode := WriteAnyCode.run fuel { s.writeAnyCode with b := s.b, uses := s.uses, size := 256, codes := s.codes, entries := 256, memory := s.memory } }
  let s := { s with memory := s.writeAnyCode.memory }
  let s := { s with b := s.writeAnyCode.b }
  let s := { s with codes := s.writeAnyCode.codes }
  { s with result := s.writeAnyCode.result }

end WriteByteCode

/-! write_token_code() -/

namespace WriteTokenCode

structure State where
  b : Bits
  uses : Nat → Nat
  size : Int
  codes : Nat → Nat
  result : Nat
  writeAnyCode : WriteAnyCode.State
  memory : Memory
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with writeAnyCode := WriteAnyCode.run fuel { s.writeAnyCode with b := s.b, uses := s.uses, size := s.size, codes := s.codes, entries := 512, memory := s.memory } }
  let s := { s with memory := s.writeAnyCode.memory }
  let s := { s with b := s.writeAnyCode.b }
  let s := { s with codes := s.writeAnyCode.codes }
  { s with result := s.writeAnyCode.result }

end WriteTokenCode

/-! write_any_values() -/

namespace WriteAnyValues

structure State where
  b : Bits
  uses : Nat → Nat
  size : Int
  entries : Nat → Nat
  codes : (Nat → Nat)
  bits : Nat
  writeByteCode : WriteByteCode.State
  writeTokenCode : WriteTokenCode.State
  fillEntries : FillEntries.State
  result : Nat
  memory : Memory
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with codes := fun _ => 0 }
  let s := { s with bits := unknown "write_any_values.bits" }
  let s := if (s.size == 256) then
      let s := { s with writeByteCode := WriteByteCode.run fuel { s.writeByteCode with b := s.b, uses := s.uses, codes := s.codes, memory := s.memory } }
      let s := { s with memory := s.writeByteCode.memory }
      let s := { s with b := s.writeByteCode.b }
      let s := { s with codes := s.writeByteCode.codes }
      let s := { s with bits := s.writeByteCode.result }
      s
    else
      let s := { s with writeTokenCode := WriteTokenCode.run fuel { s.writeTokenCode with b := s.b, uses := s.uses, size := s.size, codes := s.codes, memory := s.memory } }
      let s := { s with memory := s.writeTokenCode.memory }
      let s := { s with b := s.writeTokenCode.b }
      let s := { s with codes := s.writeTokenCode.codes }
      let s := { s with bits := s.writeTokenCode.result }
      s
  let s := { s with fillEntries := FillEntries.run fuel { s.fillEntries with codes := s.codes, n := 256, entries := s.entries } }
  let s := { s with entries := s.fillEntries.entries }
  { s with result := s.bits }

end WriteAnyValues

/-! write_values() -/

namespace WriteValues

structure State where
  b : Bits
  uses : Nat → Nat
  entries : Nat → Nat
  result : Nat
  writeAnyValues : WriteAnyValues.State
  memory : Memory
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with writeAnyValues := WriteAnyValues.run fuel { s.writeAnyValues with b := s.b, uses := s.uses, size := 256, entries := s.entries, memory := s.memory } }
  let s := { s with memory := s.writeAnyValues.memory }
  let s := { s with b := s.writeAnyValues.b }
  let s := { s with uses := s.writeAnyValues.uses }
  let s := { s with entries := s.writeAnyValues.entries }
  { s with result := s.writeAnyValues.result }

end WriteValues

/-! write_distances() -/

namespace WriteDistances

structure State where
  b : Bits
  uses : Nat → Nat
  entries : Nat → Nat
  codes : (Nat → Nat)
  bits : Nat
  writeTokenCode : WriteTokenCode.State
  fillEntries : FillEntries.State
  result : Nat
  memory : Memory
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with codes := fun _ => 0 }
  let s := { s with writeTokenCode := WriteTokenCode.run fuel { s.writeTokenCode with b := s.b, uses := s.uses, size := 40, codes := s.codes, memory := s.memory } }
  let s := { s with memory := s.writeTokenCode.memory }
  let s := { s with b := s.writeTokenCode.b }
  let s := { s with codes := s.writeTokenCode.codes }
  let s := { s with bits := s.writeTokenCode.result }
  let s := { s with fillEntries := FillEntries.run fuel { s.fillEntries with codes := s.codes, n := 40, entries := s.entries } }
  let s := { s with entries := s.fillEntries.entries }
  { s with result := s.bits }

end WriteDistances

/-! fill_raw() -/

namespace FillRaw

structure State where
  uses : Nat → Nat
  table : Nat → Nat
  bits : Nat
  x : Nat
  n : Nat
  result : Nat
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.x < 128))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with n := ((31 - (31 - Nat.log2 s.x : Int)) % 2 ^ 32).toNat }
  let s := { s with table := fun «array index» => if «array index» = ((2112 + s.x) % 2 ^ 32) then (entry (((s.n <<< 16) % 2 ^ 32) ||| ((s.x + (2 ^ 32 - ((1 <<< s.n) % 2 ^ 32))) % 2 ^ 32))) else s.table «array index» }
  let s := { s with bits := ((s.bits + (((s.uses ((2112 + s.x) % 2 ^ 32)) * s.n) % 2 ^ 32)) % 2 ^ 32) }
  let s := { s with x := ((s.x + 1) % 2 ^ 32) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with bits := 0 }
  let s := { s with x := 1 }
  let s := loop fuel more1 (step1 fuel) s
  { s with result := s.bits }

end FillRaw

/-! write_item_codes() -/

namespace WriteItemCodes

structure State where
  b : Bits
  uses : Nat → Nat
  cacheBits : Int
  table : Nat → Nat
  bits : Nat
  writeWideEntries : WriteWideEntries.State
  writeValues : WriteValues.State
  writeDistances : WriteDistances.State
  result : Nat
  fillRaw : FillRaw.State
  memory : Memory
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with writeWideEntries := WriteWideEntries.run fuel { s.writeWideEntries with b := s.b, uses := s.uses, size := (280 + ((1 : Int) * 2 ^ s.cacheBits.toNat)), entries := s.table, memory := s.memory } }
  let s := { s with memory := s.writeWideEntries.memory }
  let s := { s with b := s.writeWideEntries.b }
  let s := { s with table := s.writeWideEntries.entries }
  let s := { s with bits := s.writeWideEntries.result }
  let s := { s with writeValues := WriteValues.run fuel { s.writeValues with b := s.b, uses := (fun «array index» => s.uses (1304 + «array index»)), entries := (fun «array index» => s.table (1304 + «array index»)), memory := s.memory } }
  let s := { s with memory := s.writeValues.memory }
  let s := { s with b := s.writeValues.b }
  let s := { s with uses := fun «array index» => if 1304 ≤ «array index» then s.writeValues.uses («array index» - 1304) else s.uses «array index» }
  let s := { s with table := fun «array index» => if 1304 ≤ «array index» then s.writeValues.entries («array index» - 1304) else s.table «array index» }
  let s := { s with bits := ((s.bits + s.writeValues.result) % 2 ^ 32) }
  let s := { s with writeValues := WriteValues.run fuel { s.writeValues with b := s.b, uses := (fun «array index» => s.uses (1560 + «array index»)), entries := (fun «array index» => s.table (1560 + «array index»)), memory := s.memory } }
  let s := { s with memory := s.writeValues.memory }
  let s := { s with b := s.writeValues.b }
  let s := { s with uses := fun «array index» => if 1560 ≤ «array index» then s.writeValues.uses («array index» - 1560) else s.uses «array index» }
  let s := { s with table := fun «array index» => if 1560 ≤ «array index» then s.writeValues.entries («array index» - 1560) else s.table «array index» }
  let s := { s with bits := ((s.bits + s.writeValues.result) % 2 ^ 32) }
  let s := { s with writeValues := WriteValues.run fuel { s.writeValues with b := s.b, uses := (fun «array index» => s.uses (1816 + «array index»)), entries := (fun «array index» => s.table (1816 + «array index»)), memory := s.memory } }
  let s := { s with memory := s.writeValues.memory }
  let s := { s with b := s.writeValues.b }
  let s := { s with uses := fun «array index» => if 1816 ≤ «array index» then s.writeValues.uses («array index» - 1816) else s.uses «array index» }
  let s := { s with table := fun «array index» => if 1816 ≤ «array index» then s.writeValues.entries («array index» - 1816) else s.table «array index» }
  let s := { s with bits := ((s.bits + s.writeValues.result) % 2 ^ 32) }
  let s := { s with writeDistances := WriteDistances.run fuel { s.writeDistances with b := s.b, uses := (fun «array index» => s.uses (2072 + «array index»)), entries := (fun «array index» => s.table (2072 + «array index»)), memory := s.memory } }
  let s := { s with memory := s.writeDistances.memory }
  let s := { s with b := s.writeDistances.b }
  let s := { s with table := fun «array index» => if 2072 ≤ «array index» then s.writeDistances.entries («array index» - 2072) else s.table «array index» }
  let s := { s with bits := ((s.bits + s.writeDistances.result) % 2 ^ 32) }
  let s := { s with fillRaw := FillRaw.run fuel { s.fillRaw with uses := s.uses, table := s.table } }
  let s := { s with table := s.fillRaw.table }
  { s with result := ((s.bits + s.fillRaw.result) % 2 ^ 32) }

end WriteItemCodes

/-! write_color_codes() -/

namespace WriteColorCodes

structure State where
  b : Bits
  colors : Nat → Nat
  n : Int
  codes : Nat → (Nat → Nat)
  uses : (Nat → (Nat → Nat))
  c : Int
  last : Nat
  i : Int
  x : Nat
  writeByteCode : WriteByteCode.State
  memory : Memory
  deriving Inhabited

def more2 (s : State) : Bool :=
  (decide (s.i < s.n))

def step2 (fuel : Nat) (s : State) : State :=
  let s := { s with x := ((s.colors s.i.toNat) >>> ((channelShift[s.c.toNat]! : Nat) : Int).toNat) }
  let s := { s with uses := fun «array index» => if «array index» = s.c.toNat then fun «array index» => if «array index» = (((s.x + (2 ^ 32 - s.last)) % 2 ^ 32) &&& 255) then ((((s.uses s.c.toNat) (((s.x + (2 ^ 32 - s.last)) % 2 ^ 32) &&& 255)) + 1) % 2 ^ 32) else (s.uses s.c.toNat) «array index» else s.uses «array index» }
  let s := { s with last := s.x }
  let s := { s with i := (s.i + 1) }
  s

def more1 (s : State) : Bool :=
  (decide (s.c < 4))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with last := 0 }
  let s := { s with i := 0 }
  let s := loop fuel more2 (step2 fuel) s
  let s := { s with writeByteCode := WriteByteCode.run fuel { s.writeByteCode with b := s.b, uses := (s.uses s.c.toNat), codes := (s.codes s.c.toNat), memory := s.memory } }
  let s := { s with memory := s.writeByteCode.memory }
  let s := { s with b := s.writeByteCode.b }
  let s := { s with codes := fun «array index» => if «array index» = s.c.toNat then s.writeByteCode.codes else s.codes «array index» }
  let s := { s with c := (s.c + 1) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with uses := fun _ => fun _ => 0 }
  let s := { s with codes := fun «array index» => if 0 ≤ «array index» ∧ «array index» < 0 + 4 then (fun _ => 0) else s.codes «array index» }
  let s := { s with c := 0 }
  let s := loop fuel more1 (step1 fuel) s
  s

end WriteColorCodes

/-! write_colors() -/

namespace WriteColors

structure State where
  b : Bits
  colors : Nat → Nat
  n : Int
  codes : (Nat → (Nat → Nat))
  writeColorCodes : WriteColorCodes.State
  t : Bits
  last : Nat
  i : Int
  c : Int
  code : Nat
  memory : Memory
  deriving Inhabited

def more2 (s : State) : Bool :=
  (decide (s.c < 4))

def step2 (fuel : Nat) (s : State) : State :=
  let s := { s with code := (codeAt (s.codes s.c.toNat) (((((s.colors s.i.toNat) >>> ((channelShift[s.c.toNat]! : Nat) : Int).toNat) + (2 ^ 32 - (s.last >>> ((channelShift[s.c.toNat]! : Nat) : Int).toNat))) % 2 ^ 32) &&& 255) 256 15) }
  let after := spill s.memory s.t
  let s := { s with memory := after.1 }
  let s := { s with t := after.2 }
  let s := { s with t := (put s.t (s.code &&& 65535) ((s.code >>> 16) &&& 15)) }
  let s := { s with c := (s.c + 1) }
  s

def more1 (s : State) : Bool :=
  (decide (s.i < s.n))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with c := 0 }
  let s := loop fuel more2 (step2 fuel) s
  let s := { s with last := (s.colors s.i.toNat) }
  let s := { s with i := (s.i + 1) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with codes := unknown "write_colors.codes" }
  let s := { s with writeColorCodes := WriteColorCodes.run fuel { s.writeColorCodes with b := s.b, colors := s.colors, n := s.n, codes := s.codes, memory := s.memory } }
  let s := { s with memory := s.writeColorCodes.memory }
  let s := { s with b := s.writeColorCodes.b }
  let s := { s with codes := s.writeColorCodes.codes }
  let s := { s with b := (put s.b 1 4) }
  let s := { s with t := s.b }
  let s := { s with last := 0 }
  let s := { s with i := 0 }
  let s := loop fuel more1 (step1 fuel) s
  let after := spill s.memory s.t
  let s := { s with memory := after.1 }
  let s := { s with t := after.2 }
  let s := { s with b := s.t }
  s

end WriteColors

/-! write_table_head() -/

namespace WriteTableHead

structure State where
  b : Bits
  w : Int
  h : Int
  «opaque» : Int
  colors : Nat → Nat
  count : Int
  writeColors : WriteColors.State
  memory : Memory
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with b := (put s.b 47 8) }
  let s := { s with b := (put s.b ((s.w - 1) % 2 ^ 64).toNat 14) }
  let s := { s with b := (put s.b ((s.h - 1) % 2 ^ 64).toNat 14) }
  let s := { s with b := (put s.b (!(s.«opaque» != 0)).toNat 4) }
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := { s with b := (put s.b (7 ||| (((((s.count % 2 ^ 32).toNat + (2 ^ 32 - 1)) % 2 ^ 32) <<< 3) % 2 ^ 32)) 12) }
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := { s with writeColors := WriteColors.run fuel { s.writeColors with b := s.b, colors := s.colors, n := s.count, memory := s.memory } }
  let s := { s with memory := s.writeColors.memory }
  let s := { s with b := s.writeColors.b }
  s

end WriteTableHead

/-! sorted_symbol() -/

namespace SortedSymbol

structure State where
  symbol : Nat
  ranks : Nat → Nat
  bits : Int
  result : Nat
  x : Nat
  i : Int
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.i < 8))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with x := (s.x ||| (((((s.ranks ((s.symbol >>> s.i.toNat) &&& ((((1 : Int) * 2 ^ s.bits.toNat) - 1) % 2 ^ 32).toNat)) : Nat) : Int) * 2 ^ s.i.toNat) % 2 ^ 32).toNat) }
  let s := { s with i := (s.i + s.bits) }
  s

def run (fuel : Nat) (s : State) : State :=
  if (decide (s.symbol ≥ 256)) then
    { s with result := s.symbol }
  else
    let s := { s with x := 0 }
    let s := { s with i := 0 }
    let s := loop fuel more1 (step1 fuel) s
    { s with result := (s.x % 256) }

end SortedSymbol

/-! write_index_head() -/

namespace WriteIndexHead

structure State where
  b : Bits
  w : Int
  h : Int
  «opaque» : Int
  colors : Nat → Nat
  count : Int
  ranks : Nat → Nat
  bits : Int
  symbols : Nat → Nat
  writeTableHead : WriteTableHead.State
  i : Int
  sortedSymbol : SortedSymbol.State
  memory : Memory
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.i < 256))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with sortedSymbol := SortedSymbol.run fuel { s.sortedSymbol with symbol := (s.i % 2 ^ 32).toNat, ranks := s.ranks, bits := s.bits } }
  let s := { s with symbols := fun «array index» => if «array index» = s.i.toNat then (s.sortedSymbol.result % 2 ^ 8) else s.symbols «array index» }
  let s := { s with i := (s.i + 1) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with writeTableHead := WriteTableHead.run fuel { s.writeTableHead with b := s.b, w := s.w, h := s.h, «opaque» := s.«opaque», colors := s.colors, count := s.count, memory := s.memory } }
  let s := { s with memory := s.writeTableHead.memory }
  let s := { s with b := s.writeTableHead.b }
  let s := { s with i := 0 }
  let s := loop fuel more1 (step1 fuel) s
  let s := { s with b := (put s.b 0 2) }
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  s

end WriteIndexHead

/-! write_token_head() -/

namespace WriteTokenHead

structure State where
  b : Bits
  w : Int
  h : Int
  «opaque» : Int
  colors : Nat → Nat
  count : Int
  ranks : Nat → Nat
  bits : Int
  uses : Nat → Nat
  codes : Nat → Nat
  sortedUses : (Nat → Nat)
  sortedCodes : (Nat → Nat)
  i : Int
  sortedSymbol : SortedSymbol.State
  writeTableHead : WriteTableHead.State
  size : Nat
  writeTokenCode : WriteTokenCode.State
  result : Nat
  memory : Memory
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.i < 280))

def step1 (fuel : Nat) (s : State) : State :=
  let s := if ((s.uses s.i.toNat) != 0) then
      let s := { s with sortedSymbol := SortedSymbol.run fuel { s.sortedSymbol with symbol := (s.i % 2 ^ 32).toNat, ranks := s.ranks, bits := s.bits } }
      let s := { s with sortedUses := fun «array index» => if «array index» = s.sortedSymbol.result then (s.uses s.i.toNat) else s.sortedUses «array index» }
      s
    else
      s
  let s := { s with i := (s.i + 1) }
  s

def more2 (s : State) : Bool :=
  (decide (s.i < 280))

def step2 (fuel : Nat) (s : State) : State :=
  let s := if ((s.uses s.i.toNat) != 0) then
      let s := { s with sortedSymbol := SortedSymbol.run fuel { s.sortedSymbol with symbol := (s.i % 2 ^ 32).toNat, ranks := s.ranks, bits := s.bits } }
      let s := { s with codes := fun «array index» => if «array index» = s.i.toNat then (codeAt s.sortedCodes s.sortedSymbol.result 512 15) else s.codes «array index» }
      s
    else
      s
  let s := { s with i := (s.i + 1) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with sortedUses := fun _ => 0 }
  let s := { s with sortedCodes := fun _ => 0 }
  let s := { s with i := 0 }
  let s := loop fuel more1 (step1 fuel) s
  let s := { s with writeTableHead := WriteTableHead.run fuel { s.writeTableHead with b := s.b, w := s.w, h := s.h, «opaque» := s.«opaque», colors := s.colors, count := s.count, memory := s.memory } }
  let s := { s with memory := s.writeTableHead.memory }
  let s := { s with b := s.writeTableHead.b }
  let s := { s with b := (put s.b 0 3) }
  let s := { s with writeTokenCode := WriteTokenCode.run fuel { s.writeTokenCode with b := s.b, uses := s.sortedUses, size := 280, codes := s.sortedCodes, memory := s.memory } }
  let s := { s with memory := s.writeTokenCode.memory }
  let s := { s with b := s.writeTokenCode.b }
  let s := { s with sortedCodes := s.writeTokenCode.codes }
  let s := { s with size := s.writeTokenCode.result }
  let after := putNearCodes s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := { s with i := 0 }
  let s := loop fuel more2 (step2 fuel) s
  { s with result := s.size }

end WriteTokenHead

/-! count_row() -/

namespace CountRow

structure State where
  pixels : Nat → Nat
  «at» : Nat
  stride : Int
  w : Int
  uses : Nat → (Nat → Nat)
  «opaque» : Nat → Nat
  row : View
  x : Int
  rest : Nat
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.x < s.w))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with rest := (lessNear (s.row.move s.x) s.stride s.x ((decide (s.«at» > 0)).toNat : Int)) }
  let s := { s with «opaque» := fun «array index» => if «array index» = 0 then ((s.«opaque» 0) &&& ((s.row.get s.x) >>> 24)) else s.«opaque» «array index» }
  let s := { s with uses := fun «array index» => if «array index» = 0 then fun «array index» => if «array index» = ((s.rest >>> ((channelShift[0]! : Nat) : Int).toNat) &&& 255) then ((((s.uses 0) ((s.rest >>> ((channelShift[0]! : Nat) : Int).toNat) &&& 255)) + 1) % 2 ^ 32) else (s.uses 0) «array index» else s.uses «array index» }
  let s := { s with uses := fun «array index» => if «array index» = 1 then fun «array index» => if «array index» = ((s.rest >>> ((channelShift[1]! : Nat) : Int).toNat) &&& 255) then ((((s.uses 1) ((s.rest >>> ((channelShift[1]! : Nat) : Int).toNat) &&& 255)) + 1) % 2 ^ 32) else (s.uses 1) «array index» else s.uses «array index» }
  let s := { s with uses := fun «array index» => if «array index» = 2 then fun «array index» => if «array index» = ((s.rest >>> ((channelShift[2]! : Nat) : Int).toNat) &&& 255) then ((((s.uses 2) ((s.rest >>> ((channelShift[2]! : Nat) : Int).toNat) &&& 255)) + 1) % 2 ^ 32) else (s.uses 2) «array index» else s.uses «array index» }
  let s := { s with uses := fun «array index» => if «array index» = 3 then fun «array index» => if «array index» = ((s.rest >>> ((channelShift[3]! : Nat) : Int).toNat) &&& 255) then ((((s.uses 3) ((s.rest >>> ((channelShift[3]! : Nat) : Int).toNat) &&& 255)) + 1) % 2 ^ 32) else (s.uses 3) «array index» else s.uses «array index» }
  let s := { s with x := (s.x + 1) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with row := ((⟨s.pixels, 0⟩ : View).move ((s.«at» : Nat) : Int)) }
  let s := { s with x := 0 }
  let s := loop fuel more1 (step1 fuel) s
  s

end CountRow

/-! count_rows() -/

namespace CountRows

structure State where
  pixels : Nat → Nat
  reach : Nat
  stride : Int
  w : Int
  uses : Nat → (Nat → Nat)
  «opaque» : Nat
  «at» : Nat
  countRow : CountRow.State
  result : Nat
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.«at» ≤ ((s.reach + (2 ^ 32 - (s.w % 2 ^ 32).toNat)) % 2 ^ 32)))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with countRow := CountRow.run fuel { s.countRow with pixels := s.pixels, «at» := s.«at», stride := s.stride, w := s.w, uses := s.uses, «opaque» := (fun _ => s.«opaque») } }
  let s := { s with uses := s.countRow.uses }
  let s := { s with «opaque» := (s.countRow.«opaque» 0) }
  let s := { s with «at» := ((s.«at» + (s.stride % 2 ^ 32).toNat) % 2 ^ 32) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with «opaque» := 255 }
  let s := { s with «at» := 0 }
  let s := loop fuel more1 (step1 fuel) s
  { s with result := s.«opaque» }

end CountRows

/-! end_head() -/

namespace EndHead

structure State where
  p : Plain
  head : Pointer
  b : Bits
  pixels : Nat
  memory : Memory
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with b := (put s.b 1 4) }
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := { s with p := { s.p with start := ((s.b.out.place - s.head.place) % 2 ^ 32).toNat } }
  let s := { s with p := { s.p with bits := s.b.bits } }
  let s := { s with p := { s.p with used := s.b.used } }
  let s := { s with p := { s.p with size := ((s.p.start + (((((s.b.used + s.pixels) % 2 ^ 32) + 7) % 2 ^ 32) / 8)) % 2 ^ 32) } }
  s

end EndHead

/-! write_flat_code() -/

namespace WriteFlatCode

structure State where
  b : Bits
  green : Int
  codes : Nat → Nat
  i : Int
  memory : Memory
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.i < 256))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with codes := fun «array index» => if «array index» = s.i.toNat then (ordered (s.i % 2 ^ 32).toNat 8) else s.codes «array index» }
  let s := { s with i := (s.i + 1) }
  s

def run (fuel : Nat) (s : State) : State :=
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := { s with b := (put s.b 16 5) }
  let s := { s with b := (put s.b 8589934592 36) }
  let s := { s with b := (put s.b (((if (s.green != 0) then 4071 else 0) : Int) % 2 ^ 64).toNat (((if (s.green != 0) then 12 else 1) : Int) % 2 ^ 32).toNat) }
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := { s with i := 0 }
  let s := loop fuel more1 (step1 fuel) s
  s

end WriteFlatCode

/-! vp8l_plan_plain() -/

namespace Vp8lPlanPlain

structure State where
  p : Plain
  pixels : Nat → Nat
  stride : Int
  w : Int
  h : Int
  uses : (Nat → (Nat → Nat))
  «opaque» : Nat
  countRows : CountRows.State
  b : Bits
  beforeCodes : Bits
  raw : Nat
  bits : Nat
  c : Int
  writeByteCode : WriteByteCode.State
  endHead : EndHead.State
  writeFlatCode : WriteFlatCode.State
  memory : Memory
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.c < 4))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with writeByteCode := WriteByteCode.run fuel { s.writeByteCode with b := s.b, uses := (s.uses s.c.toNat), codes := (s.p.codes s.c.toNat), memory := s.memory } }
  let s := { s with memory := s.writeByteCode.memory }
  let s := { s with b := s.writeByteCode.b }
  let s := { s with p := { s.p with codes := fun «array index» => if «array index» = s.c.toNat then s.writeByteCode.codes else s.p.codes «array index» } }
  let s := { s with bits := ((s.bits + s.writeByteCode.result) % 2 ^ 32) }
  let s := { s with c := (s.c + 1) }
  s

def more2 (s : State) : Bool :=
  (decide (s.c < 4))

def step2 (fuel : Nat) (s : State) : State :=
  let s := { s with writeFlatCode := WriteFlatCode.run fuel { s.writeFlatCode with b := s.b, green := ((!(s.c != 0)).toNat : Int), codes := (s.p.codes s.c.toNat), memory := s.memory } }
  let s := { s with memory := s.writeFlatCode.memory }
  let s := { s with b := s.writeFlatCode.b }
  let s := { s with p := { s.p with codes := fun «array index» => if «array index» = s.c.toNat then s.writeFlatCode.codes else s.p.codes «array index» } }
  let s := { s with c := (s.c + 1) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with uses := fun _ => fun _ => 0 }
  let s := { s with countRows := CountRows.run fuel { s.countRows with pixels := s.pixels, reach := ((if (s.stride == s.w) then (((s.w % 2 ^ 32).toNat * (s.h % 2 ^ 32).toNat) % 2 ^ 32) else (((((((s.h % 2 ^ 32).toNat + (2 ^ 32 - 1)) % 2 ^ 32) * (s.stride % 2 ^ 32).toNat) % 2 ^ 32) + (s.w % 2 ^ 32).toNat) % 2 ^ 32)) : Nat), stride := s.stride, w := s.w, uses := s.uses } }
  let s := { s with uses := s.countRows.uses }
  let s := { s with «opaque» := s.countRows.result }
  let s := { s with memory := s.memory.clear 1 }
  let s := { s with b := ({ out := (⟨1, 0, false⟩ : Pointer), bits := 0, used := 0 } : Bits) }
  let s := { s with b := (put s.b 47 8) }
  let s := { s with b := (put s.b ((s.w - 1) % 2 ^ 64).toNat 14) }
  let s := { s with b := (put s.b ((s.h - 1) % 2 ^ 64).toNat 14) }
  let s := { s with b := (put s.b (s.«opaque» != 255).toNat 4) }
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := { s with b := (put s.b 5 3) }
  let s := { s with b := (put s.b 57 6) }
  let s := { s with b := (put s.b 0 1) }
  let s := { s with b := (put s.b 61 11) }
  let s := { s with b := (putZeros s.b) }
  let s := { s with b := (put s.b 1 4) }
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := { s with b := (put s.b 0 3) }
  let s := { s with beforeCodes := s.b }
  let s := { s with raw := ((4 * (((s.w % 2 ^ 32).toNat * (s.h % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32) }
  let s := { s with bits := 0 }
  let s := { s with p := { s.p with codes := fun _ => fun _ => 0 } }
  let s := { s with c := 0 }
  let s := loop fuel more1 (step1 fuel) s
  let s := { s with endHead := EndHead.run fuel { s.endHead with p := s.p, head := (⟨1, 0, false⟩ : Pointer), b := s.b, pixels := s.bits, memory := s.memory } }
  let s := { s with memory := s.endHead.memory }
  let s := { s with p := s.endHead.p }
  let s := if (decide (s.p.size > ((s.raw + 33) % 2 ^ 32))) then
      let s := { s with b := s.beforeCodes }
      let s := { s with c := 0 }
      let s := loop fuel more2 (step2 fuel) s
      let s := { s with endHead := EndHead.run fuel { s.endHead with p := s.p, head := (⟨1, 0, false⟩ : Pointer), b := s.b, pixels := ((8 * s.raw) % 2 ^ 32), memory := s.memory } }
      let s := { s with memory := s.endHead.memory }
      let s := { s with p := s.endHead.p }
      s
    else
      s
  let s := { s with p := { s.p with alpha := ((s.«opaque» != 255).toNat : Int) } }
  let s := { s with p := { s.p with head := (fun «array index» => s.memory 1 («array index» : Nat)) } }
  s

end Vp8lPlanPlain

/-! write_pixels() -/

namespace WritePixels

structure State where
  b : Bits
  p : Plain
  pixels : Nat → Nat
  «at» : Nat
  stride : Int
  x : Int
  «end» : Int
  row : View
  start : Pointer
  rest : Nat
  green : Nat
  red : Nat
  blue : Nat
  alpha : Nat
  result : Nat
  memory : Memory
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.x < s.«end»))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with rest := (lessNear (s.row.move s.x) s.stride s.x ((decide (s.«at» > 0)).toNat : Int)) }
  let s := { s with green := (codeAt (s.p.codes 0) ((s.rest >>> ((channelShift[0]! : Nat) : Int).toNat) &&& 255) 256 15) }
  let s := { s with red := (codeAt (s.p.codes 1) ((s.rest >>> ((channelShift[1]! : Nat) : Int).toNat) &&& 255) 256 15) }
  let s := { s with blue := (codeAt (s.p.codes 2) ((s.rest >>> ((channelShift[2]! : Nat) : Int).toNat) &&& 255) 256 15) }
  let s := { s with alpha := (codeAt (s.p.codes 3) ((s.rest >>> ((channelShift[3]! : Nat) : Int).toNat) &&& 255) 256 15) }
  let s := { s with b := (put s.b (s.green &&& 65535) (s.green >>> 16)) }
  let s := { s with b := (put s.b (s.red &&& 65535) (s.red >>> 16)) }
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := { s with b := (put s.b (s.blue &&& 65535) (s.blue >>> 16)) }
  let s := { s with b := (put s.b (s.alpha &&& 65535) (s.alpha >>> 16)) }
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := { s with x := (s.x + 1) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with row := ((⟨s.pixels, 0⟩ : View).move ((s.«at» : Nat) : Int)) }
  let s := { s with start := s.b.out }
  let s := loop fuel more1 (step1 fuel) s
  { s with result := ((s.b.out.place - s.start.place) % 2 ^ 32).toNat }

end WritePixels

/-! write_row() -/

namespace WriteRow

structure State where
  out : Output
  b : Bits
  p : Plain
  pixels : Nat → Nat
  «at» : Nat
  stride : Int
  w : Int
  x : Int
  room : Nat
  outputSpace : OutputSpaceGave
  result : Int
  «end» : Int
  start : Pointer
  n : Nat
  writePixels : WritePixels.State
  outputUsed : OutputUsedGave
  returned : Bool
  memory : Memory
  calls : Nat
  deriving Inhabited

def more1 (s : State) : Bool :=
  ((!s.returned) && (decide (s.x < s.w)))

def step1 (others : Given) (fuel : Nat) (s : State) : State :=
  let s := { s with room := unknown "write_row.room" }
  let s := { s with outputSpace := others.outputSpace s.calls s.memory s.out 1032 (fun _ => s.room), calls := s.calls + 1 }
  let s := { s with memory := s.outputSpace.memory }
  let s := { s with out := s.outputSpace.o }
  let s := { s with room := (s.outputSpace.room 0) }
  let s := { s with b := { s.b with out := s.outputSpace.result } }
  if (!(!s.b.out.null)) then
    { s with result := 0, returned := true }
  else
    let s := { s with «end» := ((if (decide ((s.w - s.x) < 128)) then s.w else (s.x + 128)) : Int) }
    let s := { s with start := s.b.out }
    let s := { s with writePixels := WritePixels.run fuel { s.writePixels with b := s.b, p := s.p, pixels := s.pixels, «at» := s.«at», stride := s.stride, x := s.x, «end» := s.«end», memory := s.memory } }
    let s := { s with memory := s.writePixels.memory }
    let s := { s with b := s.writePixels.b }
    let s := { s with n := s.writePixels.result }
    let s := { s with outputUsed := others.outputUsed s.calls s.memory s.out s.n, calls := s.calls + 1 }
    let s := { s with memory := s.outputUsed.memory }
    let s := { s with out := s.outputUsed.o }
    let s := { s with x := s.«end» }
    s

def run (others : Given) (fuel : Nat) (s : State) : State :=
  let s := { s with returned := false }
  let s := { s with x := 0 }
  let s := loop fuel more1 (step1 others fuel) s
  if s.returned then
    s
  else
    { s with result := 1 }

end WriteRow

/-! write_rows() -/

namespace WriteRows

structure State where
  out : Output
  b : Bits
  p : Plain
  pixels : Nat → Nat
  reach : Nat
  stride : Int
  w : Int
  «at» : Nat
  writeRow : WriteRow.State
  result : Int
  returned : Bool
  memory : Memory
  calls : Nat
  deriving Inhabited

def more1 (s : State) : Bool :=
  ((!s.returned) && (decide (s.«at» ≤ ((s.reach + (2 ^ 32 - (s.w % 2 ^ 32).toNat)) % 2 ^ 32))))

def step1 (others : Given) (fuel : Nat) (s : State) : State :=
  let s := { s with writeRow := WriteRow.run others fuel { s.writeRow with out := s.out, b := s.b, p := s.p, pixels := s.pixels, «at» := s.«at», stride := s.stride, w := s.w, memory := s.memory, calls := s.calls } }
  let s := { s with memory := s.writeRow.memory }
  let s := { s with calls := s.writeRow.calls }
  let s := { s with out := s.writeRow.out }
  let s := { s with b := s.writeRow.b }
  if (!(s.writeRow.result != 0)) then
    { s with result := 0, returned := true }
  else
    let s := { s with «at» := ((s.«at» + (s.stride % 2 ^ 32).toNat) % 2 ^ 32) }
    s

def run (others : Given) (fuel : Nat) (s : State) : State :=
  let s := { s with returned := false }
  let s := { s with «at» := 0 }
  let s := loop fuel more1 (step1 others fuel) s
  if s.returned then
    s
  else
    { s with result := 1 }

end WriteRows

/-! vp8l_write_plain() -/

namespace Vp8lWritePlain

structure State where
  p : Plain
  pixels : Nat → Nat
  stride : Int
  w : Int
  h : Int
  out : Output
  b : Bits
  start : Nat
  outputWrite : OutputWriteGave
  result : Int
  writeRows : WriteRows.State
  rest : Nat
  memory : Memory
  calls : Nat
  deriving Inhabited

def run (others : Given) (fuel : Nat) (s : State) : State :=
  let s := { s with b := ({ out := Pointer.nowhere, bits := s.p.bits, used := s.p.used } : Bits) }
  let s := { s with start := s.out.size }
  let s := { s with outputWrite := others.outputWrite s.calls s.memory s.out s.p.head s.p.start, calls := s.calls + 1 }
  let s := { s with memory := s.outputWrite.memory }
  let s := { s with out := s.outputWrite.o }
  if (!(s.outputWrite.result != 0)) then
    { s with result := 0 }
  else
    let s := { s with writeRows := WriteRows.run others fuel { s.writeRows with out := s.out, b := s.b, p := s.p, pixels := s.pixels, reach := ((if (s.stride == s.w) then (((s.w % 2 ^ 32).toNat * (s.h % 2 ^ 32).toNat) % 2 ^ 32) else (((((((s.h % 2 ^ 32).toNat + (2 ^ 32 - 1)) % 2 ^ 32) * (s.stride % 2 ^ 32).toNat) % 2 ^ 32) + (s.w % 2 ^ 32).toNat) % 2 ^ 32)) : Nat), stride := s.stride, w := s.w, memory := s.memory, calls := s.calls } }
    let s := { s with memory := s.writeRows.memory }
    let s := { s with calls := s.writeRows.calls }
    let s := { s with out := s.writeRows.out }
    let s := { s with b := s.writeRows.b }
    if (!(s.writeRows.result != 0)) then
      { s with result := 0 }
    else
      let s := { s with rest := (s.b.bits % 2 ^ 8) }
      let s := { s with outputWrite := others.outputWrite s.calls s.memory s.out (fun _ => s.rest) (decide (s.b.used > 0)).toNat, calls := s.calls + 1 }
      let s := { s with memory := s.outputWrite.memory }
      let s := { s with out := s.outputWrite.o }
      if (s.outputWrite.result != 0) then
        if (((s.out.size + (2 ^ 32 - s.start)) % 2 ^ 32) == s.p.size) then
          { s with result := 1 }
        else
          { s with result := 0 }
      else
        { s with result := 0 }

end Vp8lWritePlain

/-! same_groups() -/

namespace SameGroups

structure State where
  tiles : Nat → Tile
  i : Int
  n : Int
  distance : Int
  «end» : Nat → Int
  result : Int
  deriving Inhabited

def more1 (s : State) : Bool :=
  ((decide ((s.«end» 0) < s.n)) && ((s.tiles (s.«end» 0).toNat).group == (s.tiles ((s.«end» 0) - s.distance).toNat).group))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with «end» := fun «array index» => if «array index» = 0 then ((s.«end» 0) + 1) else s.«end» «array index» }
  s

def run (fuel : Nat) (s : State) : State :=
  if (decide (s.i < s.distance)) then
    { s with result := 0 }
  else
    let s := if (decide ((s.«end» 0) < s.i)) then
        let s := { s with «end» := fun «array index» => if «array index» = 0 then s.i else s.«end» «array index» }
        s
      else
        s
    let s := if ((s.«end» 0) == s.i) then
        let s := loop fuel more1 (step1 fuel) s
        s
      else
        s
    { s with result := ((if (decide (((s.«end» 0) - s.i) < 4096)) then ((s.«end» 0) - s.i) else 4096) : Int) }

end SameGroups

/-! run_of_groups() -/

namespace RunOfGroups

structure State where
  tiles : Nat → Tile
  i : Int
  n : Int
  across : Int
  ends : Nat → Int
  far : Nat → Int
  above : Int
  sameGroups : SameGroups.State
  left : Int
  run : Int
  result : Int
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with sameGroups := SameGroups.run fuel { s.sameGroups with tiles := s.tiles, i := s.i, n := s.n, distance := s.across, «end» := (fun _ => (s.ends 0)) } }
  let s := { s with ends := fun «array index» => if «array index» = 0 then (s.sameGroups.«end» 0) else s.ends «array index» }
  let s := { s with above := s.sameGroups.result }
  let s := { s with sameGroups := SameGroups.run fuel { s.sameGroups with tiles := s.tiles, i := s.i, n := s.n, distance := 1, «end» := (fun _ => (s.ends 1)) } }
  let s := { s with ends := fun «array index» => if «array index» = 1 then (s.sameGroups.«end» 0) else s.ends «array index» }
  let s := { s with left := s.sameGroups.result }
  let s := { s with run := ((if (decide (s.above < s.left)) then s.left else s.above) : Int) }
  let s := { s with far := fun «array index» => if «array index» = 0 then ((decide (s.above < s.left)).toNat : Int) else s.far «array index» }
  { s with result := ((if (decide (s.run ≥ 8)) then s.run else 0) : Int) }

end RunOfGroups

/-! prefix_of() -/

namespace PrefixOf

structure State where
  x : Nat
  more : Nat → Nat
  bits : Nat
  result : Nat
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with x := ((s.x + (2 ^ 32 - 1)) % 2 ^ 32) }
  let s := { s with bits := (((if (decide (s.x < 2)) then 0 else (30 - (31 - Nat.log2 s.x : Int))) : Int) % 2 ^ 32).toNat }
  let s := { s with more := fun «array index» => if «array index» = 0 then s.bits else s.more «array index» }
  { s with result := ((if (decide (s.x < 2)) then s.x else ((((2 * s.bits) % 2 ^ 32) + (s.x >>> s.bits)) % 2 ^ 32)) : Nat) }

end PrefixOf

/-! count_group_image() -/

namespace CountGroupImage

structure State where
  tiles : Nat → Tile
  n : Int
  across : Int
  uses : Nat → Nat
  fars : Nat → Nat
  ends : (Nat → Int)
  i : Int
  far : Int
  more : Nat
  run : Int
  runOfGroups : RunOfGroups.State
  prefixOf : PrefixOf.State
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.i < s.n))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with far := 0 }
  let s := { s with more := 0 }
  let s := { s with runOfGroups := RunOfGroups.run fuel { s.runOfGroups with tiles := s.tiles, i := s.i, n := s.n, across := s.across, ends := s.ends, far := (fun _ => s.far) } }
  let s := { s with ends := s.runOfGroups.ends }
  let s := { s with far := (s.runOfGroups.far 0) }
  let s := { s with run := s.runOfGroups.result }
  let (s, «chosen value») := if (s.run != 0) then
    let s := { s with prefixOf := PrefixOf.run fuel { s.prefixOf with x := (s.run % 2 ^ 32).toNat, more := (fun _ => s.more) } }
    let s := { s with more := (s.prefixOf.more 0) }
    (s, (((256 + s.prefixOf.result) % 2 ^ 32) : Nat))
  else
    (s, ((s.tiles s.i.toNat).group : Nat))
  let s := { s with uses := fun «array index» => if «array index» = «chosen value» then (((s.uses «chosen value») + 1) % 2 ^ 32) else s.uses «array index» }
  let s := { s with fars := fun «array index» => if «array index» = s.far.toNat then (((s.fars s.far.toNat) + (decide (s.run > 0)).toNat) % 2 ^ 32) else s.fars «array index» }
  let s := { s with i := (s.i + ((if (s.run != 0) then s.run else 1) : Int)) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with ends := fun _ => 0 }
  let s := { s with i := 0 }
  let s := loop fuel more1 (step1 fuel) s
  s

end CountGroupImage

/-! write_group_image() -/

namespace WriteGroupImage

structure State where
  b : Bits
  tiles : Nat → Tile
  n : Int
  across : Int
  uses : (Nat → Nat)
  fars : (Nat → Nat)
  codes : (Nat → Nat)
  farCodes : (Nat → Nat)
  ends : (Nat → Int)
  countGroupImage : CountGroupImage.State
  writeTokenCode : WriteTokenCode.State
  t : Bits
  i : Int
  far : Int
  more : Nat
  run : Int
  runOfGroups : RunOfGroups.State
  symbol : Nat
  prefixOf : PrefixOf.State
  code : Nat
  distance : Nat
  behind : Nat
  memory : Memory
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.i < s.n))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with far := 0 }
  let s := { s with more := 0 }
  let s := { s with runOfGroups := RunOfGroups.run fuel { s.runOfGroups with tiles := s.tiles, i := s.i, n := s.n, across := s.across, ends := s.ends, far := (fun _ => s.far) } }
  let s := { s with ends := s.runOfGroups.ends }
  let s := { s with far := (s.runOfGroups.far 0) }
  let s := { s with run := s.runOfGroups.result }
  let (s, «chosen value») := if (s.run != 0) then
    let s := { s with prefixOf := PrefixOf.run fuel { s.prefixOf with x := (s.run % 2 ^ 32).toNat, more := (fun _ => s.more) } }
    let s := { s with more := (s.prefixOf.more 0) }
    (s, (((256 + s.prefixOf.result) % 2 ^ 32) : Nat))
  else
    (s, ((s.tiles s.i.toNat).group : Nat))
  let s := { s with symbol := «chosen value» }
  let s := { s with code := (codeAt s.codes s.symbol 512 15) }
  let s := { s with t := (put s.t (s.code &&& 65535) ((s.code >>> 16) &&& 15)) }
  let s := if (s.run != 0) then
      let s := { s with distance := (codeAt s.farCodes (s.far % 2 ^ 32).toNat 512 15) }
      let s := { s with behind := (((s.run - 1) % 2 ^ 32).toNat &&& ((((1 <<< s.more) % 2 ^ 32) + (2 ^ 32 - 1)) % 2 ^ 32)) }
      let s := { s with t := (put s.t s.behind s.more) }
      let s := { s with t := (put s.t (s.distance &&& 65535) ((s.distance >>> 16) &&& 15)) }
      s
    else
      s
  let after := spill s.memory s.t
  let s := { s with memory := after.1 }
  let s := { s with t := after.2 }
  let s := { s with i := (s.i + ((if (s.run != 0) then s.run else 1) : Int)) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with uses := fun _ => 0 }
  let s := { s with fars := fun _ => 0 }
  let s := { s with codes := fun _ => 0 }
  let s := { s with farCodes := fun _ => 0 }
  let s := { s with ends := fun _ => 0 }
  let s := { s with countGroupImage := CountGroupImage.run fuel { s.countGroupImage with tiles := s.tiles, n := s.n, across := s.across, uses := s.uses, fars := s.fars } }
  let s := { s with uses := s.countGroupImage.uses }
  let s := { s with fars := s.countGroupImage.fars }
  let s := { s with b := (put s.b 0 1) }
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := { s with writeTokenCode := WriteTokenCode.run fuel { s.writeTokenCode with b := s.b, uses := s.uses, size := 280, codes := s.codes, memory := s.memory } }
  let s := { s with memory := s.writeTokenCode.memory }
  let s := { s with b := s.writeTokenCode.b }
  let s := { s with codes := s.writeTokenCode.codes }
  let s := { s with b := (putZeros s.b) }
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := if ((((s.fars 0) + (s.fars 1)) % 2 ^ 32) != 0) then
      let s := { s with writeTokenCode := WriteTokenCode.run fuel { s.writeTokenCode with b := s.b, uses := s.fars, size := 40, codes := s.farCodes, memory := s.memory } }
      let s := { s with memory := s.writeTokenCode.memory }
      let s := { s with b := s.writeTokenCode.b }
      let s := { s with farCodes := s.writeTokenCode.codes }
      s
    else
      let s := { s with b := (put s.b 1 4) }
      s
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := { s with t := s.b }
  let s := { s with i := 0 }
  let s := loop fuel more1 (step1 fuel) s
  let s := { s with b := s.t }
  s

end WriteGroupImage

/-! put_eight() -/

namespace PutEight

structure State where
  out : Pointer
  x : Nat
  memory : Memory
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with memory := s.out.store s.memory 8 s.x }
  s

end PutEight

/-! write_items() -/

namespace WriteItems

structure State where
  to : Top
  room : Nat
  table : Nat → Nat
  items : Nat → Nat
  n : Nat
  out : Pointer
  last : Pointer
  bits : Nat
  used : Nat
  k : Nat
  i : Nat
  k_ : Nat
  a_ : Nat
  b_ : Nat
  c_ : Nat
  d_ : Nat
  sum_ : Nat
  putEight : PutEight.State
  done : Int
  some : Nat
  nothing : Nat
  result : Int
  memory : Memory
  deriving Inhabited

def more1 (s : State) : Bool :=
  ((decide (((s.i + 4) % 2 ^ 32) ≤ s.n)) && (decide (s.out.place ≤ s.last.place)))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with k := partsOf 16 4 (fun «array index» => s.items (s.i + «array index»)) }
  let s := { s with k_ := s.k }
  let s := { s with a_ := (atOffset s.table ((s.k_ &&& 65535) % 2 ^ 32)) }
  let s := { s with b_ := (atOffset s.table (((s.k_ >>> 16) &&& 65535) % 2 ^ 32)) }
  let s := { s with c_ := (atOffset s.table (((s.k_ >>> 32) &&& 65535) % 2 ^ 32)) }
  let s := { s with d_ := (atOffset s.table ((s.k_ >>> 48) % 2 ^ 32)) }
  let s := { s with sum_ := (((((((s.a_ + s.b_) % 2 ^ 64) + s.c_) % 2 ^ 64) + s.d_) % 2 ^ 64) &&& 255) }
  let s := if (((decide (s.sum_ ≤ 51)).toNat : Int) != 0) then
      let s := { s with bits := ((down ((down ((down ((down s.bits s.a_) ||| s.a_) s.b_) ||| s.b_) s.c_) ||| s.c_) s.d_) ||| s.d_) }
      let s := { s with used := ((s.used + s.sum_) % 2 ^ 64) }
      let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
      let s := { s with memory := s.putEight.memory }
      let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
      let s := { s with used := (s.used &&& 7) }
      s
    else
      let s := { s with bits := ((down s.bits s.a_) ||| s.a_) }
      let s := { s with used := ((s.used + (s.a_ &&& 63)) % 2 ^ 64) }
      let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
      let s := { s with memory := s.putEight.memory }
      let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
      let s := { s with used := (s.used &&& 7) }
      let s := { s with bits := ((down s.bits s.b_) ||| s.b_) }
      let s := { s with used := ((s.used + (s.b_ &&& 63)) % 2 ^ 64) }
      let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
      let s := { s with memory := s.putEight.memory }
      let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
      let s := { s with used := (s.used &&& 7) }
      let s := { s with bits := ((down s.bits s.c_) ||| s.c_) }
      let s := { s with used := ((s.used + (s.c_ &&& 63)) % 2 ^ 64) }
      let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
      let s := { s with memory := s.putEight.memory }
      let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
      let s := { s with used := (s.used &&& 7) }
      let s := { s with bits := ((down s.bits s.d_) ||| s.d_) }
      let s := { s with used := ((s.used + (s.d_ &&& 63)) % 2 ^ 64) }
      let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
      let s := { s with memory := s.putEight.memory }
      let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
      let s := { s with used := (s.used &&& 7) }
      s
  let s := { s with i := ((s.i + 4) % 2 ^ 32) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with out := s.to.out }
  let s := { s with last := (s.out.move ((((s.room + (2 ^ 32 - 40)) % 2 ^ 32) : Nat) : Int)) }
  let s := { s with bits := s.to.bits }
  let s := { s with used := s.to.used }
  let s := { s with k := unknown "write_items.k" }
  let s := { s with i := 0 }
  let s := loop fuel more1 (step1 fuel) s
  let s := { s with done := (((decide (((s.n + (2 ^ 32 - s.i)) % 2 ^ 32) < 4)) && (decide (s.out.place ≤ s.last.place))).toNat : Int) }
  let s := if ((s.done != 0) && (decide (s.i < s.n))) then
      let s := { s with some := ((((1 <<< ((16 * ((s.n + (2 ^ 32 - s.i)) % 2 ^ 32)) % 2 ^ 32)) % 2 ^ 64) + (2 ^ 64 - 1)) % 2 ^ 64) }
      let s := { s with nothing := 4758125609551938056 }
      let s := { s with k := partsOf 16 4 (fun «array index» => s.items (s.i + «array index»)) }
      let s := { s with k_ := ((s.k &&& s.some) ||| (s.nothing &&& (2 ^ 64 - 1 - s.some))) }
      let s := { s with a_ := (atOffset s.table ((s.k_ &&& 65535) % 2 ^ 32)) }
      let s := { s with b_ := (atOffset s.table (((s.k_ >>> 16) &&& 65535) % 2 ^ 32)) }
      let s := { s with c_ := (atOffset s.table (((s.k_ >>> 32) &&& 65535) % 2 ^ 32)) }
      let s := { s with d_ := (atOffset s.table ((s.k_ >>> 48) % 2 ^ 32)) }
      let s := { s with sum_ := (((((((s.a_ + s.b_) % 2 ^ 64) + s.c_) % 2 ^ 64) + s.d_) % 2 ^ 64) &&& 255) }
      let s := if (((decide (s.sum_ ≤ 51)).toNat : Int) != 0) then
          let s := { s with bits := ((down ((down ((down ((down s.bits s.a_) ||| s.a_) s.b_) ||| s.b_) s.c_) ||| s.c_) s.d_) ||| s.d_) }
          let s := { s with used := ((s.used + s.sum_) % 2 ^ 64) }
          let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
          let s := { s with memory := s.putEight.memory }
          let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
          let s := { s with used := (s.used &&& 7) }
          s
        else
          let s := { s with bits := ((down s.bits s.a_) ||| s.a_) }
          let s := { s with used := ((s.used + (s.a_ &&& 63)) % 2 ^ 64) }
          let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
          let s := { s with memory := s.putEight.memory }
          let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
          let s := { s with used := (s.used &&& 7) }
          let s := { s with bits := ((down s.bits s.b_) ||| s.b_) }
          let s := { s with used := ((s.used + (s.b_ &&& 63)) % 2 ^ 64) }
          let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
          let s := { s with memory := s.putEight.memory }
          let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
          let s := { s with used := (s.used &&& 7) }
          let s := { s with bits := ((down s.bits s.c_) ||| s.c_) }
          let s := { s with used := ((s.used + (s.c_ &&& 63)) % 2 ^ 64) }
          let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
          let s := { s with memory := s.putEight.memory }
          let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
          let s := { s with used := (s.used &&& 7) }
          let s := { s with bits := ((down s.bits s.d_) ||| s.d_) }
          let s := { s with used := ((s.used + (s.d_ &&& 63)) % 2 ^ 64) }
          let s := { s with putEight := PutEight.run fuel { s.putEight with out := s.out, x := (rolled 64 s.bits s.used), memory := s.memory } }
          let s := { s with memory := s.putEight.memory }
          let s := { s with out := (s.out.move (Int.bmod (((s.used >>> 3) : Nat) : Int) (2 ^ 64))) }
          let s := { s with used := (s.used &&& 7) }
          s
      s
    else
      s
  let s := { s with to := ({ out := s.out, bits := s.bits, used := s.used } : Top) }
  { s with result := s.done }

end WriteItems

/-! write_last_items() -/

namespace WriteLastItems

structure State where
  to : Pointer
  room : Nat
  b : Bits
  table : Nat → Nat
  items : Nat → Nat
  n : Nat
  t : Top
  writeItems : WriteItems.State
  result : Nat
  memory : Memory
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with t := ({ out := s.to, bits := ((if (s.b.used != 0) then ((s.b.bits <<< ((64 + (2 ^ 32 - s.b.used)) % 2 ^ 32)) % 2 ^ 64) else 0) : Nat), used := s.b.used } : Top) }
  let s := { s with writeItems := WriteItems.run fuel { s.writeItems with to := s.t, room := s.room, table := s.table, items := s.items, n := s.n, memory := s.memory } }
  let s := { s with memory := s.writeItems.memory }
  let s := { s with t := s.writeItems.to }
  if (!(s.writeItems.result != 0)) then
    { s with result := ((-1) % 2 ^ 32).toNat }
  else
    let s := { s with memory := s.t.out.store s.memory 1 ((Int.bmod (((((((s.t.out.read s.memory 0) : Nat) : Int) % 2 ^ 32).toNat &&& ((((1 : Int) * 2 ^ s.t.used) - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)) % 2 ^ 8).toNat }
    { s with result := ((((s.t.out.place - s.to.place) % 2 ^ 32).toNat + (decide (s.t.used > 0)).toNat) % 2 ^ 32) }

end WriteLastItems

/-! write_index_codes() -/

namespace WriteIndexCodes

structure State where
  b : Bits
  uses : Nat → Nat
  fars : Nat → Nat
  symbols : Nat → Nat
  table : Nat → Nat
  sorted : (Nat → Nat)
  codes : (Nat → Nat)
  i : Int
  bits : Nat
  writeTokenCode : WriteTokenCode.State
  fillEntries : FillEntries.State
  result : Nat
  writeDistances : WriteDistances.State
  memory : Memory
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.i < 256))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with sorted := fun «array index» => if «array index» = (s.symbols s.i.toNat) then (((s.sorted (s.symbols s.i.toNat)) + (s.uses s.i.toNat)) % 2 ^ 32) else s.sorted «array index» }
  let s := { s with i := (s.i + 1) }
  s

def more2 (s : State) : Bool :=
  (decide (s.i < 256))

def step2 (fuel : Nat) (s : State) : State :=
  let s := { s with table := fun «array index» => if «array index» = s.i.toNat then (entry (s.codes (s.symbols s.i.toNat))) else s.table «array index» }
  let s := { s with i := (s.i + 1) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with sorted := fun _ => 0 }
  let s := { s with codes := fun _ => 0 }
  let s := { s with i := 0 }
  let s := loop fuel more1 (step1 fuel) s
  let s := { s with sorted := fun «array index» => if 256 ≤ «array index» ∧ «array index» < 256 + 24 then (fun «array index» => s.uses (256 + «array index»)) («array index» - 256) else s.sorted «array index» }
  let s := { s with writeTokenCode := WriteTokenCode.run fuel { s.writeTokenCode with b := s.b, uses := s.sorted, size := 280, codes := s.codes, memory := s.memory } }
  let s := { s with memory := s.writeTokenCode.memory }
  let s := { s with b := s.writeTokenCode.b }
  let s := { s with codes := s.writeTokenCode.codes }
  let s := { s with bits := s.writeTokenCode.result }
  let s := { s with i := 0 }
  let s := loop fuel more2 (step2 fuel) s
  let s := { s with fillEntries := FillEntries.run fuel { s.fillEntries with codes := (fun «array index» => s.codes (256 + «array index»)), n := 24, entries := (fun «array index» => s.table (256 + «array index»)) } }
  let s := { s with table := fun «array index» => if 256 ≤ «array index» then s.fillEntries.entries («array index» - 256) else s.table «array index» }
  let s := { s with b := (putZeros s.b) }
  let after := spill s.memory s.b
  let s := { s with memory := after.1 }
  let s := { s with b := after.2 }
  let s := { s with writeDistances := WriteDistances.run fuel { s.writeDistances with b := s.b, uses := s.fars, entries := (fun «array index» => s.table (2072 + «array index»)), memory := s.memory } }
  let s := { s with memory := s.writeDistances.memory }
  let s := { s with b := s.writeDistances.b }
  let s := { s with table := fun «array index» => if 2072 ≤ «array index» then s.writeDistances.entries («array index» - 2072) else s.table «array index» }
  { s with result := ((s.bits + s.writeDistances.result) % 2 ^ 32) }

end WriteIndexCodes

/-! write_index_start() -/

namespace WriteIndexStart

structure State where
  b : Bits
  uses : Nat → Nat
  symbols : Nat → Nat
  table : Nat → Nat
  bits : Nat
  writeIndexCodes : WriteIndexCodes.State
  result : Nat
  fillRaw : FillRaw.State
  memory : Memory
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with b := (put s.b 0 1) }
  let s := { s with writeIndexCodes := WriteIndexCodes.run fuel { s.writeIndexCodes with b := s.b, uses := s.uses, fars := (fun «array index» => s.uses (2072 + «array index»)), symbols := s.symbols, table := s.table, memory := s.memory } }
  let s := { s with memory := s.writeIndexCodes.memory }
  let s := { s with b := s.writeIndexCodes.b }
  let s := { s with table := s.writeIndexCodes.table }
  let s := { s with bits := s.writeIndexCodes.result }
  let s := { s with fillRaw := FillRaw.run fuel { s.fillRaw with uses := s.uses, table := s.table } }
  let s := { s with table := s.fillRaw.table }
  { s with result := ((s.bits + s.fillRaw.result) % 2 ^ 32) }

end WriteIndexStart

end Kotsubu.Spec.Writer.Followed
