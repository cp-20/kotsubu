import Spec.Loop

/-! # What native/vp8l-writer.c does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Writer.Followed

/-- size_of() -/
def sizeOf (uses : Nat) : Nat :=
  let zeros : Int := (31 - Nat.log2 (uses ||| 1) : Int)
  ((((31 - zeros) * 2 ^ 4) % 2 ^ 32).toNat ||| ((((uses <<< zeros.toNat) % 2 ^ 32) >>> 27) &&& 15))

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

end Kotsubu.Spec.Writer.Followed
