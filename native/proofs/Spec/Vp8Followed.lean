/-! # What native/proofs/memory/vp8.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Vp8.Followed

def vp8SaysRest : Array Nat := #[159, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 165, 145, 0, 0, 0, 0, 0, 0, 0, 0, 0, 173, 148, 140, 0, 0, 0, 0, 0, 0, 0, 0, 176, 155, 140, 135, 0, 0, 0, 0, 0, 0, 0, 180, 157, 141, 134, 130, 0, 0, 0, 0, 0, 0, 254, 254, 243, 230, 196, 177, 153, 140, 133, 130, 129]

def vp8SaysBands : Array Nat := #[0, 1, 2, 3, 6, 4, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7]

def vp8SaysZigzag : Array Nat := #[0, 1, 4, 8, 5, 2, 3, 6, 9, 12, 13, 10, 7, 11, 14, 15]

def vp8SaysLeast : Array Nat := #[5, 7, 11, 19, 35, 67]

def vp8SaysBits : Array Nat := #[1, 2, 3, 4, 5, 11]

structure Said where
  status : Int
  question : Int
  place : Int
  context : Int
  afterZero : Int
  found : Int
  kind : Int
  watched : Int
  deriving Repr, DecidableEq, Inhabited

structure SaidSize where
  least : Int
  range : Int
  bits : Int
  number : Int
  deriving Repr, DecidableEq, Inhabited

structure SaidBlocks where
  large : Int
  next : Int
  outside : Nat
  found : Nat
  level : Int
  wrong : Int
  deriving Repr, DecidableEq, Inhabited

structure SaidRows where
  x : Int
  y : Int
  part : Int
  above : Nat
  left : Nat
  outside : Nat
  deriving Repr, DecidableEq, Inhabited

structure State where
  said : Said
  saidSize : SaidSize
  saidBlocks : SaidBlocks
  saidRows : SaidRows
  deriving Inhabited

structure Any where
  chance : Int
  probability : Int
  place : Int
  block : Int
  column : Int
  deriving Inhabited

/-- vp8_says_begin() -/
def vp8SaysBegin (any : Any) (s : State) (kind : Int) (first : Int) (context : Int) : State :=
  let s := { s with said.status := 0 }
  let s := { s with said.question := 0 }
  let s := { s with said.place := first }
  let s := { s with said.context := context }
  let s := { s with said.afterZero := 0 }
  let s := { s with said.found := 0 }
  let s := { s with said.kind := kind }
  s

/-- vp8_says_chance() -/
def vp8SaysChance (any : Any) (s : State) (chance : Int) : Int :=
  if (s.said.question == 12) then
    ((chance == 128).toNat : Int)
  else
    if (s.said.question == 11) then
      ((chance == ((vp8SaysRest[((11 * s.saidSize.range) + s.saidSize.bits).toNat]! : Nat) : Int)).toNat : Int)
    else
      ((((((((s.said.kind * 8) + ((vp8SaysBands[s.said.place.toNat]! : Nat) : Int)) * 64) + (s.said.context * 16)) + s.said.question) != any.chance) || (chance == any.probability)).toNat : Int)

/-- vp8_says_level() -/
def vp8SaysLevel (any : Any) (s : State) (level : Int) (context : Int) : State :=
  let s := if (((((((vp8SaysZigzag[s.said.place.toNat]! : Nat) : Int).tdiv 8) * 8) + (2 * (Int.tmod ((vp8SaysZigzag[s.said.place.toNat]! : Nat) : Int) 4))) + (Int.tmod (((vp8SaysZigzag[s.said.place.toNat]! : Nat) : Int).tdiv 4) 2)) == any.place) then
      let s := { s with said.found := level }
      s
    else
      s
  let s := { s with said.place := (s.said.place + 1) }
  let s := { s with said.context := context }
  let s := { s with said.afterZero := ((!(context != 0)).toNat : Int) }
  let s := { s with said.question := ((if (context != 0) then 0 else 1) : Int) }
  let s := if (s.said.place == 16) then
      let s := { s with said.status := ((if (context != 0) then 1 else 2) : Int) }
      s
    else
      s
  s

/-- vp8_says_range() -/
def vp8SaysRange (any : Any) (s : State) (range : Int) : State :=
  let s := { s with saidSize.range := range }
  let s := { s with saidSize.least := ((vp8SaysLeast[range.toNat]! : Nat) : Int) }
  let s := { s with saidSize.number := 0 }
  let s := { s with saidSize.bits := s.saidSize.number }
  let s := { s with said.question := 11 }
  s

/-- vp8_says_size() -/
def vp8SaysSize (any : Any) (s : State) (size : Int) : State :=
  let s := { s with saidSize.least := size }
  let s := { s with saidSize.number := 0 }
  let s := { s with said.question := 12 }
  s

/-- vp8_says() -/
def vp8Says (any : Any) (s : State) (one : Int) : State :=
  let question := s.said.question
  if question == 0 then
    let s := if (one != 0) then
        let s := { s with said.question := 1 }
        s
      else
        let s := { s with said.status := 1 }
        s
    s
  else if question == 1 then
    let s := if (one != 0) then
        let s := { s with said.question := 2 }
        s
      else
        let s := (vp8SaysLevel any s 0 0)
        s
    s
  else if question == 2 then
    let s := if (one != 0) then
        let s := { s with said.question := 3 }
        s
      else
        let s := (vp8SaysSize any s 1)
        s
    s
  else if question == 3 then
    let s := { s with said.question := ((if (one != 0) then 6 else 4) : Int) }
    s
  else if question == 4 then
    let s := if (one != 0) then
        let s := { s with said.question := 5 }
        s
      else
        let s := (vp8SaysSize any s 2)
        s
    s
  else if question == 5 then
    let s := (vp8SaysSize any s (3 + one))
    s
  else if question == 6 then
    let s := { s with said.question := ((if (one != 0) then 8 else 7) : Int) }
    s
  else if question == 7 then
    let s := (vp8SaysRange any s one)
    s
  else if question == 8 then
    let s := { s with said.question := ((if (one != 0) then 10 else 9) : Int) }
    s
  else if question == 9 then
    let s := (vp8SaysRange any s (2 + one))
    s
  else if question == 10 then
    let s := (vp8SaysRange any s (4 + one))
    s
  else if question == 11 then
    let s := { s with saidSize.number := ((2 * s.saidSize.number) + one) }
    let s := { s with saidSize.bits := (s.saidSize.bits + 1) }
    let s := if (s.saidSize.bits == ((vp8SaysBits[s.saidSize.range.toNat]! : Nat) : Int)) then
        let s := (vp8SaysSize any s (s.saidSize.least + s.saidSize.number))
        s
      else
        s
    s
  else
    let s := (vp8SaysLevel any s ((if (one != 0) then (-s.saidSize.least) else s.saidSize.least) : Int) ((if (decide (s.saidSize.least > 1)) then 2 else 1) : Int))
    s

/-- vp8_says_blocks() -/
def vp8SaysBlocks (any : Any) (s : State) (large : Int) (outside : Nat) : State :=
  let s := { s with saidBlocks.large := large }
  let s := { s with saidBlocks.next := ((!(large != 0)).toNat : Int) }
  let s := { s with saidBlocks.outside := outside }
  let s := { s with saidBlocks.found := 0 }
  let s := { s with saidBlocks.wrong := 0 }
  let s := { s with saidBlocks.level := s.saidBlocks.wrong }
  s

/-- vp8_says_block() -/
def vp8SaysBlock (any : Any) (s : State) (i : Int) : State :=
  let kind : Int := ((if (i == 0) then 1 else ((if (decide (i ≥ 17)) then 2 else ((if (s.saidBlocks.large != 0) then 0 else 3) : Int)) : Int)) : Int)
  let s := (vp8SaysBegin any s kind ((kind == 0).toNat : Int) (Int.bmod ((((((((((s.saidBlocks.outside + (((((s.saidBlocks.found ||| (s.saidBlocks.found >>> 1)) &&& 375299968947541) <<< 8) % 2 ^ 64) &&& 5726622720)) % 2 ^ 64) + (((((s.saidBlocks.found ||| (s.saidBlocks.found >>> 1)) &&& 375299968947541) <<< 4) % 2 ^ 64) &&& 353218110423040)) % 2 ^ 64) + (((((s.saidBlocks.found ||| (s.saidBlocks.found >>> 1)) &&& 375299968947541) <<< 2) % 2 ^ 64) &&& 300241053110608)) % 2 ^ 64) >>> (2 * i).toNat) &&& 3) : Nat) : Int) (2 ^ 32)))
  let s := { s with said.watched := ((i == any.block).toNat : Int) }
  s

/-- vp8_says_block_end() -/
def vp8SaysBlockEnd (any : Any) (s : State) (i : Int) : State :=
  let s := { s with saidBlocks.found := (s.saidBlocks.found ||| (((((if (s.said.place == ((s.said.kind == 0).toNat : Int)) then 0 else ((if (s.said.place == 1) then 1 else 2) : Int)) : Int) % 2 ^ 64).toNat <<< (2 * i).toNat) % 2 ^ 64)) }
  let s := { s with saidBlocks.next := (i + 1) }
  let s := { s with saidBlocks.wrong := (Int.bmod ((((s.saidBlocks.wrong % 2 ^ 32).toNat ||| (((s.said.status == 2).toNat : Int) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)) }
  let s := if (i == any.block) then
      let s := { s with saidBlocks.level := s.said.found }
      s
    else
      s
  s

/-- vp8_says_sides() -/
def vp8SaysSides (any : Any) (s : State) (above : Nat) (left : Nat) : Nat :=
  (((((((above &&& 1) + ((above >>> 24) &&& 340)) % 2 ^ 64) + ((above >>> 4) &&& 22076131901440)) % 2 ^ 64) + (((((left &&& 1) + ((left >>> 6) &&& 67372036)) % 2 ^ 64) + ((left >>> 2) &&& 75058848464896)) % 2 ^ 64)) % 2 ^ 64)

/-- vp8_says_macroblock() -/
def vp8SaysMacroblock (any : Any) (s : State) (x : Int) (skipped : Int) (large : Int) (above : Nat) (left : Nat) : State :=
  let s := { s with saidRows.outside := ((above + left) % 2 ^ 64) }
  let s := if (skipped != 0) then
      let s := (vp8SaysBlocks any s large s.saidRows.outside)
      let s := { s with saidBlocks.next := 25 }
      s
    else
      s
  s

/-- vp8_says_macroblock_end() -/
def vp8SaysMacroblockEnd (any : Any) (s : State) (x : Int) (large : Int) : State :=
  let s := if (x == any.column) then
      let s := { s with saidRows.above := ((if (large != 0) then ((s.saidBlocks.found ||| (s.saidBlocks.found >>> 1)) &&& 375299968947541) else ((s.saidRows.above &&& 1) ||| (((s.saidBlocks.found ||| (s.saidBlocks.found >>> 1)) &&& 375299968947541) &&& 18446744073709551614))) : Nat) }
      s
    else
      s
  let s := { s with saidRows.left := ((if (large != 0) then ((s.saidBlocks.found ||| (s.saidBlocks.found >>> 1)) &&& 375299968947541) else ((s.saidRows.left &&& 1) ||| (((s.saidBlocks.found ||| (s.saidBlocks.found >>> 1)) &&& 375299968947541) &&& 18446744073709551614))) : Nat) }
  let s := { s with saidRows.x := (s.saidRows.x + 1) }
  s

end Kotsubu.Spec.Vp8.Followed
