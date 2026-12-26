/-! # What native/proofs/memory/vp8l-lengths.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Vp8l.Followed

structure Said where
  «from» : Nat
  «at» : Nat
  limit : Int
  most : Int
  next : Int
  left : Int
  last : Int
  wrong : Int
  length : Int
  number : Int
  symbols : Int
  deriving Repr, DecidableEq, Inhabited

structure State where
  said : Said
  deriving Inhabited

structure Any where
  s : Int
  n : Int
  deriving Inhabited

/-- says_length() -/
def saysLength (any : Any) (s : State) (count : Int) (length : Int) : State :=
  let s := if ((decide (any.s ≥ s.said.next)) && (decide (any.s < (s.said.next + count)))) then
      let s := { s with said.length := length }
      s
    else
      s
  let s := { s with said.number := (s.said.number + ((if (length == any.n) then count else 0) : Int)) }
  let s := { s with said.symbols := (s.said.symbols + ((if (length != 0) then count else 0) : Int)) }
  let s := { s with said.next := (s.said.next + count) }
  let s := { s with said.left := (s.said.left - count) }
  s

/-- says_start() -/
def saysStart (any : Any) (s : State) («at» : Nat) (symbols : Int) : State :=
  let s := { s with said.«at» := «at» }
  let s := { s with said.«from» := s.said.«at» }
  let s := { s with said.next := 0 }
  let s := { s with said.left := symbols }
  let s := { s with said.symbols := 0 }
  let s := { s with said.number := s.said.symbols }
  let s := { s with said.length := s.said.number }
  let s := { s with said.wrong := s.said.length }
  s

/-- says_begin() -/
def saysBegin (any : Any) (s : State) («at» : Nat) (alphabet : Int) (most : Int) : State :=
  let s := (saysStart any s «at» alphabet)
  let s := { s with said.most := most }
  let s := { s with said.limit := s.said.most }
  let s := { s with said.last := 8 }
  s

/-- says_number() -/
def saysNumber (any : Any) (s : State) (symbol : Nat) (size : Nat) (behind : Nat) : State :=
  let more : Nat := (((if (symbol == 16) then 2 else ((if (symbol == 17) then 3 else ((if (symbol == 18) then 7 else 0) : Int)) : Int)) : Int) % 2 ^ 32).toNat
  let count : Int := (Int.bmod ((((if (symbol == 16) then ((3 + (behind &&& 3)) % 2 ^ 32) else ((if (symbol == 17) then ((3 + (behind &&& 7)) % 2 ^ 32) else ((if (symbol == 18) then ((11 + (behind &&& 127)) % 2 ^ 32) else 1) : Nat)) : Nat)) : Nat) : Nat) : Int) (2 ^ 32))
  let length : Int := (Int.bmod ((((if (symbol == 16) then (s.said.last % 2 ^ 32).toNat else ((if ((symbol == 17) || (symbol == 18)) then 0 else symbol) : Nat)) : Nat) : Nat) : Int) (2 ^ 32))
  let s := if ((s.said.left == 0) || (s.said.most == 0)) then
      let s := { s with said.wrong := 1 }
      s
    else
      let s := { s with said.«at» := ((s.said.«at» + ((size + more) % 2 ^ 32)) % 2 ^ 32) }
      let s := { s with said.most := (s.said.most - 1) }
      let s := if (decide (count > s.said.left)) then
          let s := { s with said.wrong := 1 }
          s
        else
          let s := (saysLength any s count length)
          let s := if (length != 0) then
              let s := { s with said.last := length }
              s
            else
              s
          s
      s
  s

end Kotsubu.Spec.Vp8l.Followed
