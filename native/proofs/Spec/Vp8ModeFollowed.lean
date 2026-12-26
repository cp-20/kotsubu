/-! # What native/proofs/memory/vp8-modes.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Vp8.ModeFollowed

structure Vp8Small where
  question : Int
  answer : Int
  loaded : Int
  deriving Inhabited

structure SaidSquares where
  up : (Nat → Nat)
  side : (Nat → Nat)
  small : (Nat → Nat)
  count : Int
  deriving Inhabited

structure SaidProbs where
  map : Int
  skips : Int
  segment : (Nat → Nat)
  skip : Nat
  deriving Inhabited

structure SaidModes where
  question : Int
  segment : Int
  skipped : Int
  brightness : Int
  color : Int
  deriving Inhabited

structure SaidBools where
  «at» : Nat
  range : Nat
  value : Nat
  missing : Int
  deriving Inhabited

structure SavedModeBools where
  «at» : Nat
  range : Nat
  value : Nat
  missing : Int
  deriving Inhabited

structure SaidRow where
  across : Int
  «at» : Int
  y : Int
  top : (Nat → Nat)
  side : (Nat → Nat)
  segment : Int
  skipped : Int
  brightness : Int
  color : Int
  small : Int
  deriving Inhabited

structure State where
  saidSquares : SaidSquares
  saidProbs : SaidProbs
  saidModes : SaidModes
  saidBools : SaidBools
  savedModeBools : SavedModeBools
  saidRow : SaidRow
  deriving Inhabited

structure Any where
  column : Int
  modeSquare : Int
  deriving Inhabited

/-- vp8_small_answer() -/
def vp8SmallAnswer (any : Any) (s : State) (q : Int) (one : Int) : Vp8Small :=
  if (q == 3) then
    ({ question := ((if (one != 0) then 6 else 4) : Int), answer := 0, loaded := 0 } : Vp8Small)
  else
    if (((one != 0) && (q != 5)) && (q != 8)) then
      ({ question := (q + 1), answer := 0, loaded := 0 } : Vp8Small)
    else
      ({ question := 9, answer := ((q - (((q == 4) || (q == 5)).toNat : Int)) + one), loaded := 0 } : Vp8Small)

/-- vp8_square_above() -/
def vp8SquareAbove (any : Any) (s : State) : Nat :=
  ((s.saidSquares.up (Int.tmod s.saidSquares.count 4).toNat) % 16)

/-- vp8_square_left() -/
def vp8SquareLeft (any : Any) (s : State) : Nat :=
  ((s.saidSquares.side (s.saidSquares.count.tdiv 4).toNat) % 16)

/-- vp8_says_square() -/
def vp8SaysSquare (any : Any) (s : State) (mode : Int) : State :=
  let i : Int := s.saidSquares.count
  let s := { s with saidSquares.count := (s.saidSquares.count + 1) }
  let s := { s with saidSquares.up := fun «array index» => if «array index» = (Int.tmod i 4).toNat then (mode % 2 ^ 8).toNat else s.saidSquares.up «array index» }
  let s := { s with saidSquares.side := fun «array index» => if «array index» = (i.tdiv 4).toNat then (mode % 2 ^ 8).toNat else s.saidSquares.side «array index» }
  let s := { s with saidSquares.small := fun «array index» => if «array index» = i.toNat then (mode % 2 ^ 8).toNat else s.saidSquares.small «array index» }
  s

/-- vp8_load_here() -/
def vp8LoadHere (any : Any) (s : State) (q : Int) : Int :=
  ((((q == 0) || (q == 4)) || (q == 6)).toNat : Int)

/-- vp8_says_modes() -/
def vp8SaysModes (any : Any) (s : State) : State :=
  let s := { s with saidModes.question := ((if (s.saidProbs.map != 0) then 0 else ((if (s.saidProbs.skips != 0) then 3 else 4) : Int)) : Int) }
  let s := { s with saidModes.skipped := 0 }
  let s := { s with saidModes.segment := s.saidModes.skipped }
  let s := { s with saidModes.color := (-1) }
  let s := { s with saidModes.brightness := s.saidModes.color }
  s

/-- vp8_mode_chance() -/
def vp8ModeChance (any : Any) (s : State) : Int :=
  let q : Int := s.saidModes.question
  ((if (decide (q ≤ 2)) then (((s.saidProbs.segment q.toNat) : Nat) : Int) else ((if (q == 3) then ((s.saidProbs.skip : Nat) : Int) else ((if (q == 4) then 145 else ((if (q == 5) then 156 else ((if (q == 6) then 163 else ((if (q == 7) then 128 else ((if (q == 8) then 142 else ((if (q == 9) then 114 else 183) : Int)) : Int)) : Int)) : Int)) : Int)) : Int)) : Int)) : Int)

/-- vp8_says_segment_number() -/
def vp8SaysSegmentNumber (any : Any) (s : State) (number : Int) : State :=
  let s := { s with saidModes.segment := number }
  let s := { s with saidModes.question := ((if (s.saidProbs.skips != 0) then 3 else 4) : Int) }
  s

/-- vp8_says_large_mode() -/
def vp8SaysLargeMode (any : Any) (s : State) (mode : Int) : State :=
  let s := { s with saidModes.brightness := mode }
  let s := { s with saidSquares.up := fun «array index» => if «array index» = 3 then (mode % 2 ^ 8).toNat else s.saidSquares.up «array index» }
  let s := { s with saidSquares.up := fun «array index» => if «array index» = 2 then (s.saidSquares.up 3) else s.saidSquares.up «array index» }
  let s := { s with saidSquares.up := fun «array index» => if «array index» = 1 then (s.saidSquares.up 2) else s.saidSquares.up «array index» }
  let s := { s with saidSquares.up := fun «array index» => if «array index» = 0 then (s.saidSquares.up 1) else s.saidSquares.up «array index» }
  let s := { s with saidSquares.side := fun «array index» => if «array index» = 3 then (mode % 2 ^ 8).toNat else s.saidSquares.side «array index» }
  let s := { s with saidSquares.side := fun «array index» => if «array index» = 2 then (s.saidSquares.side 3) else s.saidSquares.side «array index» }
  let s := { s with saidSquares.side := fun «array index» => if «array index» = 1 then (s.saidSquares.side 2) else s.saidSquares.side «array index» }
  let s := { s with saidSquares.side := fun «array index» => if «array index» = 0 then (s.saidSquares.side 1) else s.saidSquares.side «array index» }
  let s := { s with saidModes.question := 8 }
  s

/-- vp8_mode_answer() -/
def vp8ModeAnswer (any : Any) (s : State) (one : Int) : State :=
  let q : Int := s.saidModes.question
  let question := q
  if question == 0 then
    let s := { s with saidModes.question := ((if (one != 0) then 2 else 1) : Int) }
    s
  else if question == 1 then
    let s := (vp8SaysSegmentNumber any s one)
    s
  else if question == 2 then
    let s := (vp8SaysSegmentNumber any s (2 + one))
    s
  else if question == 3 then
    let s := { s with saidModes.skipped := one }
    let s := { s with saidModes.question := 4 }
    s
  else if question == 4 then
    let s := if (!(one != 0)) then
        let s := { s with saidModes.brightness := 10 }
        s
      else
        s
    let s := { s with saidModes.question := ((if (one != 0) then 5 else 8) : Int) }
    s
  else if question == 5 then
    let s := { s with saidModes.question := ((if (one != 0) then 7 else 6) : Int) }
    s
  else if question == 6 then
    let s := (vp8SaysLargeMode any s (2 * one))
    s
  else if question == 7 then
    let s := (vp8SaysLargeMode any s (3 - (2 * one)))
    s
  else
    let s := if ((one != 0) && (decide (q < 10))) then
        let s := { s with saidModes.question := (s.saidModes.question + 1) }
        s
      else
        let s := { s with saidModes.color := ((if (q == 8) then 0 else ((if (q == 9) then 2 else ((if (one != 0) then 1 else 3) : Int)) : Int)) : Int) }
        let s := { s with saidModes.question := 11 }
        s
    s

/-- vp8_save_modes() -/
def vp8SaveModes (any : Any) (s : State) : State :=
  let s := { s with savedModeBools.«at» := s.saidBools.«at» }
  let s := { s with savedModeBools.value := s.saidBools.value }
  let s := { s with savedModeBools.range := s.saidBools.range }
  let s := { s with savedModeBools.missing := s.saidBools.missing }
  s

/-- vp8_says_mode_row_end() -/
def vp8SaysModeRowEnd (any : Any) (s : State) : State :=
  let s := (vp8SaveModes any s)
  let s := { s with saidRow.y := (s.saidRow.y + 1) }
  s

/-- vp8_says_row_start() -/
def vp8SaysRowStart (any : Any) (s : State) : State :=
  let s := { s with saidRow.«at» := 0 }
  let s := { s with saidRow.side := fun «array index» => if «array index» = 3 then 0 else s.saidRow.side «array index» }
  let s := { s with saidRow.side := fun «array index» => if «array index» = 2 then (s.saidRow.side 3) else s.saidRow.side «array index» }
  let s := { s with saidRow.side := fun «array index» => if «array index» = 1 then (s.saidRow.side 2) else s.saidRow.side «array index» }
  let s := { s with saidRow.side := fun «array index» => if «array index» = 0 then (s.saidRow.side 1) else s.saidRow.side «array index» }
  s

/-- vp8_says_column() -/
def vp8SaysColumn (any : Any) (s : State) (up : Nat → Nat) : State :=
  let x : Int := s.saidRow.«at»
  let s := if (x == any.column) then
      let s := { s with saidSquares.up := fun «array index» => if «array index» = 0 then (s.saidRow.top 0) else s.saidSquares.up «array index» }
      let s := { s with saidSquares.up := fun «array index» => if «array index» = 1 then (s.saidRow.top 1) else s.saidSquares.up «array index» }
      let s := { s with saidSquares.up := fun «array index» => if «array index» = 2 then (s.saidRow.top 2) else s.saidSquares.up «array index» }
      let s := { s with saidSquares.up := fun «array index» => if «array index» = 3 then (s.saidRow.top 3) else s.saidSquares.up «array index» }
      s
    else
      let s := { s with saidSquares.up := fun «array index» => if «array index» = 0 then (up 0) else s.saidSquares.up «array index» }
      let s := { s with saidSquares.up := fun «array index» => if «array index» = 1 then (up 1) else s.saidSquares.up «array index» }
      let s := { s with saidSquares.up := fun «array index» => if «array index» = 2 then (up 2) else s.saidSquares.up «array index» }
      let s := { s with saidSquares.up := fun «array index» => if «array index» = 3 then (up 3) else s.saidSquares.up «array index» }
      s
  let s := { s with saidSquares.side := fun «array index» => if «array index» = 0 then (s.saidRow.side 0) else s.saidSquares.side «array index» }
  let s := { s with saidSquares.side := fun «array index» => if «array index» = 1 then (s.saidRow.side 1) else s.saidSquares.side «array index» }
  let s := { s with saidSquares.side := fun «array index» => if «array index» = 2 then (s.saidRow.side 2) else s.saidSquares.side «array index» }
  let s := { s with saidSquares.side := fun «array index» => if «array index» = 3 then (s.saidRow.side 3) else s.saidSquares.side «array index» }
  let s := { s with saidSquares.count := 0 }
  s

/-- vp8_says_column_end() -/
def vp8SaysColumnEnd (any : Any) (s : State) : State :=
  let s := { s with saidRow.side := fun «array index» => if «array index» = 0 then (s.saidSquares.side 0) else s.saidRow.side «array index» }
  let s := { s with saidRow.side := fun «array index» => if «array index» = 1 then (s.saidSquares.side 1) else s.saidRow.side «array index» }
  let s := { s with saidRow.side := fun «array index» => if «array index» = 2 then (s.saidSquares.side 2) else s.saidRow.side «array index» }
  let s := { s with saidRow.side := fun «array index» => if «array index» = 3 then (s.saidSquares.side 3) else s.saidRow.side «array index» }
  let s := if (s.saidRow.«at» == any.column) then
      let s := { s with saidRow.top := fun «array index» => if «array index» = 0 then (s.saidSquares.up 0) else s.saidRow.top «array index» }
      let s := { s with saidRow.top := fun «array index» => if «array index» = 1 then (s.saidSquares.up 1) else s.saidRow.top «array index» }
      let s := { s with saidRow.top := fun «array index» => if «array index» = 2 then (s.saidSquares.up 2) else s.saidRow.top «array index» }
      let s := { s with saidRow.top := fun «array index» => if «array index» = 3 then (s.saidSquares.up 3) else s.saidRow.top «array index» }
      let s := { s with saidRow.segment := s.saidModes.segment }
      let s := { s with saidRow.skipped := s.saidModes.skipped }
      let s := { s with saidRow.brightness := s.saidModes.brightness }
      let s := { s with saidRow.color := s.saidModes.color }
      let s := if (s.saidModes.brightness == 10) then
          let s := { s with saidRow.small := (((s.saidSquares.small (Int.bmod ((((any.modeSquare % 2 ^ 32).toNat &&& 15) : Nat) : Int) (2 ^ 32)).toNat) : Nat) : Int) }
          s
        else
          s
      s
    else
      s
  let s := { s with saidRow.«at» := (s.saidRow.«at» + 1) }
  s

end Kotsubu.Spec.Vp8.ModeFollowed
