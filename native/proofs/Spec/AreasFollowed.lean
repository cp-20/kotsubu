/-! # What native/areas.c does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Areas.Followed

structure Areas where
  src : Int
  dst : Int
  points : Int
  whole : Int
  most : Int
  deriving Repr, DecidableEq, Inhabited

structure Window where
  start : Int
  «end» : Int
  deriving Repr, DecidableEq, Inhabited

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- between() -/
def between (any : Any) (s : State) (low : Int) (v : Int) (high : Int) : Int :=
  ((if (decide (v < low)) then low else ((if (decide (v < high)) then v else high) : Int)) : Int)

/-- areas_window() -/
def areasWindow (any : Any) (s : State) (a : Areas) (i : Int) : Window :=
  let «end» : Int := (between any s 1 (((((i + 1) * a.src) + a.dst) - 1).tdiv a.dst) a.src)
  ({ start := (between any s 0 ((i * a.src).tdiv a.dst) («end» - 1)), «end» := «end» } : Window)

/-- points_before() -/
def pointsBefore (any : Any) (s : State) (a : Areas) (place : Int) : Int :=
  ((((((2 * a.points) * place) - 1).tdiv a.src) + 1).tdiv 2)

/-- areas_weight() -/
def areasWeight (any : Any) (s : State) (a : Areas) (i : Int) (j : Int) (sum : Int) : Int :=
  let start : Int := ((j * a.dst) - (i * a.src))
  let «end» : Int := (start + a.dst)
  if (((!(a.points != 0)) && (decide (start ≥ 0))) && (decide («end» ≤ a.src))) then
    (between any s 0 a.whole (a.most - sum))
  else
    let «from» : Int := ((if (decide (start > 0)) then start else 0) : Int)
    let to : Int := ((if (decide («end» < a.src)) then «end» else a.src) : Int)
    if (decide («from» ≥ to)) then
      0
    else
      let weight : Int := ((if (a.points != 0) then (((pointsBefore any s a to) - (pointsBefore any s a «from»)) * a.whole) else ((((to - «from») * a.whole) + (a.dst.tdiv 2)).tdiv a.dst)) : Int)
      (between any s 0 weight (a.most - sum))

end Kotsubu.Spec.Areas.Followed
