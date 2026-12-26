/-! # What native/proofs/memory/lzw.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Places.Followed

structure Said where
  status : Int
  clear : Nat
  first : Nat
  «end» : Nat
  bit : Nat
  n : Nat
  w : Nat
  to : Nat
  source : Nat
  gone : Nat
  size : Nat
  data : Nat
  file : Nat
  «from» : Nat
  «at» : Nat
  place : Nat
  byte : Nat
  ended : Int
  deriving Repr, DecidableEq, Inhabited

structure State where
  said : Said
  saidStart : (Nat → Nat)
  saidLength : (Nat → Nat)
  lzwFlat : (Nat → Nat)
  deriving Inhabited

structure Any where
  addressOfData : Nat
  byte : Int
  pixel : Int
  deriving Inhabited

/-- lzw_says_begin() -/
def lzwSaysBegin (any : Any) (s : State) (bits : Nat) (count : Nat) (data : Nat → Nat) (file : Nat) («at» : Nat) : State :=
  let s := { s with said.status := 0 }
  let s := { s with said.clear := ((1 <<< bits) % 2 ^ 32) }
  let s := { s with said.first := ((bits + 1) % 2 ^ 32) }
  let s := { s with said.«end» := ((288 + count) % 2 ^ 32) }
  let s := { s with said.bit := 0 }
  let s := { s with said.n := ((s.said.clear + 1) % 2 ^ 32) }
  let s := { s with said.w := s.said.first }
  let s := { s with said.to := 288 }
  let s := { s with said.size := 0 }
  let s := { s with said.gone := s.said.size }
  let s := { s with said.data := (any.addressOfData % 2 ^ 64) }
  let s := { s with said.file := file }
  let s := { s with said.«at» := «at» }
  let s := { s with said.«from» := s.said.«at» }
  let s := { s with said.ended := 0 }
  s

/-- lzw_says_color() -/
def lzwSaysColor (any : Any) (s : State) (c : Nat) : State :=
  if (decide (c ≥ s.said.clear)) then
    s
  else
    let s := { s with saidStart := fun «array index» => if «array index» = c then (c % 256) else s.saidStart «array index» }
    let s := { s with saidLength := fun «array index» => if «array index» = c then 1 else s.saidLength «array index» }
    s

/-- lzw_says_block() -/
def lzwSaysBlock (any : Any) (s : State) (data : Nat → Nat) : State :=
  let «at» : Nat := s.said.«at»
  let file : Nat := s.said.file
  if (s.said.ended != 0) then
    s
  else
    if ((decide («at» ≥ file)) || (!((data «at») != 0))) then
      let s := { s with said.ended := 1 }
      s
    else
      let n : Nat := ((if (decide ((data «at») < ((file + (2 ^ 32 - ((«at» + 1) % 2 ^ 32))) % 2 ^ 32))) then (data «at») else ((file + (2 ^ 32 - ((«at» + 1) % 2 ^ 32))) % 2 ^ 32)) : Nat)
      let s := if (((decide (any.byte ≥ 0)) && (decide (s.said.size ≤ (any.byte % 2 ^ 32).toNat))) && (decide ((((any.byte % 2 ^ 32).toNat + (2 ^ 32 - s.said.size)) % 2 ^ 32) < n))) then
          let s := { s with said.place := ((((«at» + 1) % 2 ^ 32) + (((any.byte % 2 ^ 32).toNat + (2 ^ 32 - s.said.size)) % 2 ^ 32)) % 2 ^ 32) }
          let s := { s with said.byte := (data s.said.place) }
          s
        else
          s
      let s := { s with said.«at» := ((((«at» + 1) % 2 ^ 32) + n) % 2 ^ 32) }
      let s := { s with said.size := ((s.said.size + n) % 2 ^ 32) }
      s

/-- lzw_says_end() -/
def lzwSaysEnd (any : Any) (s : State) (data : Nat → Nat) : State :=
  let s := if ((decide (s.said.«at» ≥ s.said.file)) || (!((data s.said.«at») != 0))) then
      let s := (lzwSaysBlock any s data)
      s
    else
      s
  s

/-- lzw_says_gone() -/
def lzwSaysGone (any : Any) (s : State) (n : Nat) : State :=
  let s := { s with said.gone := ((s.said.gone + n) % 2 ^ 32) }
  s

/-- lzw_says_code() -/
def lzwSaysCode (any : Any) (s : State) : Nat :=
  (((((s.lzwFlat ((((s.said.bit + (2 ^ 64 - ((8 * s.said.gone) % 2 ^ 64))) % 2 ^ 64) % 2 ^ 32) / 8)) ||| (((s.lzwFlat ((((((s.said.bit + (2 ^ 64 - ((8 * s.said.gone) % 2 ^ 64))) % 2 ^ 64) % 2 ^ 32) / 8) + 1) % 2 ^ 32)) <<< 8) % 2 ^ 32)) ||| (((s.lzwFlat ((((((s.said.bit + (2 ^ 64 - ((8 * s.said.gone) % 2 ^ 64))) % 2 ^ 64) % 2 ^ 32) / 8) + 2) % 2 ^ 32)) <<< 16) % 2 ^ 32)) >>> ((((s.said.bit + (2 ^ 64 - ((8 * s.said.gone) % 2 ^ 64))) % 2 ^ 64) % 2 ^ 32) % 8)) &&& ((((1 <<< s.said.w) % 2 ^ 32) + (2 ^ 32 - 1)) % 2 ^ 32))

/-- lzw_says() -/
def lzwSays (any : Any) (s : State) : State :=
  if (s.said.status != 0) then
    s
  else
    if (decide (((8 * s.said.size) % 2 ^ 64) < ((s.said.bit + s.said.w) % 2 ^ 64))) then
      let s := { s with said.status := 2 }
      s
    else
      let code : Nat := (lzwSaysCode any s)
      let s := if (code == s.said.clear) then
          let s := { s with said.bit := ((s.said.bit + s.said.w) % 2 ^ 64) }
          let s := { s with said.n := ((s.said.clear + 1) % 2 ^ 32) }
          let s := { s with said.w := s.said.first }
          s
        else
          let s := if (code == ((s.said.clear + 1) % 2 ^ 32)) then
              let s := { s with said.status := 2 }
              s
            else
              let s := if (decide (s.said.n < code)) then
                  let s := { s with said.status := 3 }
                  s
                else
                  let start : Nat := (s.saidStart code)
                  let length : Nat := (s.saidLength code)
                  let next : Nat := ((if (decide (s.said.n < 4096)) then ((s.said.n + 1) % 2 ^ 32) else s.said.n) : Nat)
                  let s := if (((decide (any.pixel ≥ 0)) && (decide (s.said.to ≤ (any.pixel % 2 ^ 32).toNat))) && (decide ((any.pixel % 2 ^ 32).toNat < ((s.said.to + length) % 2 ^ 32)))) then
                      let s := { s with said.source := ((start + (((any.pixel % 2 ^ 32).toNat + (2 ^ 32 - s.said.to)) % 2 ^ 32)) % 2 ^ 32) }
                      s
                    else
                      s
                  let s := if (decide (s.said.n < 4096)) then
                      let s := { s with saidStart := fun «array index» => if «array index» = next then s.said.to else s.saidStart «array index» }
                      let s := { s with saidLength := fun «array index» => if «array index» = next then ((length + 1) % 2 ^ 32) else s.saidLength «array index» }
                      s
                    else
                      s
                  let s := { s with said.status := ((if (decide (s.said.«end» ≤ ((s.said.to + length) % 2 ^ 32))) then 1 else 0) : Int) }
                  let s := { s with said.bit := ((s.said.bit + s.said.w) % 2 ^ 64) }
                  let s := { s with said.n := next }
                  let s := { s with said.w := ((if ((decide (((1 <<< s.said.w) % 2 ^ 32) ≤ next)) && (decide (s.said.w < 12))) then ((s.said.w + 1) % 2 ^ 32) else s.said.w) : Nat) }
                  let s := { s with said.to := ((s.said.to + length) % 2 ^ 32) }
                  s
              s
          s
      s

end Kotsubu.Spec.Places.Followed
