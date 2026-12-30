import Spec.Loop
import Spec.Pointers

/-! # What the code for areas_axis, common_divisor and next_total does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Areas.Followed

structure Areas where
  src : Int
  dst : Int
  points : Int
  whole : Int
  most : Int
  deriving Inhabited

structure Window where
  start : Int
  «end» : Int
  deriving Inhabited

structure Rect where
  x : Int
  y : Int
  w : Int
  h : Int
  deriving Inhabited

structure Filter where
  w : Int
  h : Int
  outW : Int
  outH : Int
  orientation : Int
  alpha : Int
  way : Int
  x : Areas
  y : Areas
  columnPairs : Int
  line : Pointer
  held : Pointer
  sums : Pointer
  fed : Int
  done : Int
  next : Int
  total : Int
  clear : Int
  rounded : Int
  wait : Int
  longer : Int
  update : Int
  above : Window
  below : Window
  changed : Rect
  behind : Nat
  deriving Inhabited

/-- between() -/
def between (low : Int) (v : Int) (high : Int) : Int :=
  ((if (decide (v < low)) then low else ((if (decide (v < high)) then v else high) : Int)) : Int)

/-- areas_window() -/
def areasWindow (a : Areas) (i : Int) : Window :=
  let «end» : Int := (between 1 (((((i + 1) * a.src) + a.dst) - 1).tdiv a.dst) a.src)
  ({ start := (between 0 ((i * a.src).tdiv a.dst) («end» - 1)), «end» := «end» } : Window)

/-- points_before() -/
def pointsBefore (a : Areas) (place : Int) : Int :=
  ((((((2 * a.points) * place) - 1).tdiv a.src) + 1).tdiv 2)

/-- areas_weight() -/
def areasWeight (a : Areas) (i : Int) (j : Int) (sum : Int) : Int :=
  let start : Int := ((j * a.dst) - (i * a.src))
  let «end» : Int := (start + a.dst)
  if (((!(a.points != 0)) && (decide (start ≥ 0))) && (decide («end» ≤ a.src))) then
    (between 0 a.whole (a.most - sum))
  else
    let «from» : Int := ((if (decide (start > 0)) then start else 0) : Int)
    let to : Int := ((if (decide («end» < a.src)) then «end» else a.src) : Int)
    if (decide («from» ≥ to)) then
      0
    else
      let weight : Int := ((if (a.points != 0) then (((pointsBefore a to) - (pointsBefore a «from»)) * a.whole) else ((((to - «from») * a.whole) + (a.dst.tdiv 2)).tdiv a.dst)) : Int)
      (between 0 weight (a.most - sum))

/-! common_divisor() -/

namespace CommonDivisor

structure State where
  a : Int
  b : Int
  rest : Int
  result : Int
  deriving Inhabited

def more1 (s : State) : Bool :=
  (s.b != 0)

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with rest := (Int.tmod s.a s.b) }
  let s := { s with a := s.b }
  let s := { s with b := s.rest }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := loop fuel more1 (step1 fuel) s
  { s with result := s.a }

end CommonDivisor

/-! areas_axis() -/

namespace AreasAxis

structure State where
  src : Int
  dst : Int
  most : Int
  a : Areas
  divisor : Int
  commonDivisor : CommonDivisor.State
  parts : Int
  whole : Int
  result : Areas
  deriving Inhabited

def run (fuel : Nat) (s : State) : State :=
  let s := { s with a := ({ src := s.src, dst := s.dst, points := 0, whole := 0, most := s.most } : Areas) }
  let s := { s with commonDivisor := CommonDivisor.run fuel { s.commonDivisor with a := s.src, b := s.dst } }
  let s := { s with divisor := s.commonDivisor.result }
  let s := { s with parts := (s.src.tdiv s.divisor) }
  let s := { s with whole := unknown "areas_axis.whole" }
  let s := if ((decide (s.most < 8192)) && (decide (s.src > (64 * s.dst)))) then
      let s := { s with a := { s.a with points := 64 } }
      let s := { s with whole := (s.most.tdiv 64) }
      s
    else
      let s := if (decide (s.parts ≤ s.most)) then
          let s := { s with whole := ((s.most.tdiv s.parts) * (s.dst.tdiv s.divisor)) }
          s
        else
          let s := { s with whole := (((s.most - 1) * s.dst).tdiv s.src) }
          s
      s
  let s := { s with a := { s.a with whole := (between 1 s.whole s.most) } }
  { s with result := s.a }

end AreasAxis

/-! next_total() -/

namespace NextTotal

structure State where
  f : Filter
  rows : Window
  sum : Int
  i : Int
  result : Int
  deriving Inhabited

def more1 (s : State) : Bool :=
  (decide (s.i < s.rows.«end»))

def step1 (fuel : Nat) (s : State) : State :=
  let s := { s with sum := (s.sum + (areasWeight s.f.y s.f.done s.i s.sum)) }
  let s := { s with i := (s.i + 1) }
  s

def run (fuel : Nat) (s : State) : State :=
  let s := { s with rows := (areasWindow s.f.y s.f.done) }
  let s := { s with sum := 0 }
  let s := { s with i := s.rows.start }
  let s := loop fuel more1 (step1 fuel) s
  { s with result := s.sum }

end NextTotal

end Kotsubu.Spec.Areas.Followed
