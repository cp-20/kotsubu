import Lean
import Spec.Vp8Filter
import Spec.Vp8Transform

/-! # Definitions as plain terms

The proofs about our compiled code are made with z3, which knows nothing about Lean. They compare the
code with formulas in `native/test/formulas.mjs`. Here, `terms%` turns what the definitions say into
sums, products, comparisons and so on, whose only variables are the numbers that go in. The program
`terms` prints them, and `native/test/definitions.mjs` lets z3 prove that the formulas are the same.

Every step from a definition to its terms is a proof that Lean checks. Only the program that prints
them, and what z3 is told about each operation, have to be read. -/

namespace Kotsubu.Spec.Terms

open Lean Meta Elab Term

/- ---- Printing ---- -/

/-- A line for each different part, and the number of the line where it is -/
structure Printed where
  lines : Array String := #[]
  places : Std.HashMap Expr Nat := {}

/-- Add a line. -/
private def add (line : String) : StateRefT Printed MetaM Nat :=
  modifyGet fun p => (p.lines.size, { p with lines := p.lines.push line })

/-- A term, after the parts that it needs. Everything that isn't here is refused. The input `x 3` is
    number 3 of those with this name. -/
private partial def print (e : Expr) : StateRefT Printed MetaM Nat := do
  if let some place := (← get).places[e]? then return place
  let op (name : String) (type : Expr) (parts : List Expr) : StateRefT Printed MetaM Nat := do
    unless type.isConstOf ``Int || type.isConstOf ``Nat do throwError "these aren't numbers: {e}"
    let places ← parts.mapM print
    add (" ".intercalate (name :: places.map toString))
  let logic (name : String) (parts : List Expr) : StateRefT Printed MetaM Nat := do
    let places ← parts.mapM print
    add (" ".intercalate (name :: places.map toString))
  let place ← match e.getAppFnArgs with
    | (``OfNat.ofNat, #[_, n, _]) => match n.rawNatLit? with
      | some n => add s!"= {n}"
      | none => throwError "this isn't a number: {e}"
    | (``Nat.cast, #[_, _, a]) => print a
    | (``Neg.neg, #[t, _, a]) => op "neg" t [a]
    | (``HAdd.hAdd, #[t, _, _, _, a, b]) => op "+" t [a, b]
    | (``HMul.hMul, #[t, _, _, _, a, b]) => op "*" t [a, b]
    | (``HSub.hSub, #[t, _, _, _, a, b]) =>
      -- A difference of natural numbers can be 0 although it would be less.
      if t.isConstOf ``Int then op "-" t [a, b] else throwError "nobody can print this: {e}"
    | (``HDiv.hDiv, #[t, _, _, _, a, b]) => op "/" t [a, b]
    | (``HShiftRight.hShiftRight, #[t, _, _, _, a, b]) => op ">>" t [a, b]
    | (``Min.min, #[t, _, a, b]) => op "min" t [a, b]
    | (``Max.max, #[t, _, a, b]) => op "max" t [a, b]
    | (``Int.natAbs, #[a]) => logic "abs" [a]
    | (``Int.toNat, #[a]) => logic "toNat" [a]
    | (``ite, #[t, c, _, a, b]) => op "if" t [c, a, b]
    | (``LE.le, #[t, _, a, b]) => op "<=" t [a, b]
    | (``GE.ge, #[t, _, a, b]) => op "<=" t [b, a]
    | (``LT.lt, #[t, _, a, b]) => op "<" t [a, b]
    | (``GT.gt, #[t, _, a, b]) => op "<" t [b, a]
    | (``Eq, #[t, a, b]) => match a.getAppFnArgs with
      | (``decide, #[p, _]) => if b.isConstOf ``true then print p else throwError "nobody can print this: {e}"
      | _ => op "==" t [a, b]
    | (``And, #[a, b]) => logic "and" [a, b]
    | (``Or, #[a, b]) => logic "or" [a, b]
    | (``Not, #[a]) => logic "not" [a]
    | _ => match e with
      | .app (.fvar x) k => match k.nat? with
        | some k => add s!"in {← x.getUserName} {k}"
        | none => throwError "nobody knows which input this is: {e}"
      | _ => throwError "nobody can print this: {e}"
  modify fun p => { p with places := p.places.insert e place }
  return place

/-- The items of a list -/
private partial def items (list : Expr) : MetaM (List Expr) := do
  match list.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, x, rest]) => return x :: (← items rest)
  | _ => throwError "this isn't a list with known items: {list}"

/-- `terms% f with tactics` is a text with the numbers in the list f x y .. as terms. x, y and so on
    are functions that have the inputs. The tactics bring the list to a form that can be printed. -/
syntax (name := termsOf) "terms% " term:max " with " tacticSeq : term

@[term_elab termsOf] def elabTerms : TermElab := fun code _ => do
  let f ← elabTerm code[1] none
  synthesizeSyntheticMVarsNoPostponing
  lambdaTelescope (← instantiateMVars f) fun inputs list => do
    let result ← mkFreshExprMVar (← inferType list)
    let proof ← mkFreshExprMVar (← mkEq list result) (kind := .syntheticOpaque)
    match ← Tactic.run proof.mvarId! (Tactic.evalTactic code[3]) with
    | [goal] => goal.refl
    | goals => throwError "there should be a single goal, and not {goals.length}"
    let result ← instantiateMVars result
    -- Lean itself has to agree that they are the same.
    let said ← mkForallFVars inputs (← mkEq list result)
    let name ← mkAuxDeclName `same
    addDecl <| .thmDecl { name, levelParams := [], type := said, value := ← mkLambdaFVars inputs (← instantiateMVars proof) }
    let (places, printed) ← (do (← items result).mapM print : StateRefT Printed MetaM (List Nat)).run {}
    return mkStrLit ("\n".intercalate (printed.lines.toList ++ [" ".intercalate ("->" :: places.map toString)]))

/-- The items of a list or an array, if it's known how many there are -/
private partial def known (e : Expr) : MetaM (Option (List Expr)) := do
  match (← whnfD e).getAppFnArgs with
  | (``Array.mk, #[_, list]) => known list
  | (``List.nil, _) => return some []
  | (``List.cons, #[_, x, rest]) => return (← known rest).map (x :: ·)
  | _ => return none

/-- `#[a, b, c][1]!` is b. -/
simproc known_item (_[_]!) := fun e => do
  let_expr GetElem?.getElem! _ _ _ _ _ _ list k := e | return .continue
  let some k := k.nat? | return .continue
  let some x := (← known list).bind (·[k]?) | return .continue
  return .visit { expr := x }

/-- The same for one that Lean has simplified already -/
simproc known_place (_[_]) := fun e => do
  let_expr GetElem.getElem _ _ _ _ _ list k _ := e | return .continue
  let some k := k.nat? | return .continue
  let some x := (← known list).bind (·[k]?) | return .continue
  return .visit { expr := x }

/-- A list that is calculated, with all of its items -/
private def written : Simp.Simproc := fun e => do
  let some items ← known e | return .continue
  let_expr List type := ← whnfD (← inferType e) | return .continue
  return .visit { expr := ← mkListLit type items }

simproc known_map (List.map _ _) := written
simproc known_flat_map (List.flatMap _ _) := written
simproc known_function (List.ofFn _) := written
simproc known_array (Array.toList _) := written

/-- Simplify with these definitions, and with what is known about lists and numbers. -/
macro "to_terms " "[" names:term,* "]" : tactic => `(tactic| simp only [$[$(names.getElems):term],*, known_item, known_place, known_map, known_flat_map, known_function, known_array,
  Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceGT, Nat.reduceEqDiff, ite_true, ite_false, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, ite_self])

/- ---- The loop filter ---- -/

open Vp8

/-- The samples behind an edge -/
def Segment.list (s : Segment) : List Nat := [s.p3, s.p2, s.p1, s.p0, s.q0, s.q1, s.q2, s.q3]

/-- Samples at an edge, from P3 to Q3 -/
def segmentOf (x : Nat → Nat) : Segment := ⟨x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7⟩

/-- The limits for the edge and for neighbours, and hev_threshold -/
def limitsOf (limit : Nat → Nat) : Thresholds := ⟨limit 1, limit 0, limit 0, limit 2⟩

def Thresholds.list (t : Thresholds) : List Nat := [t.mbedgeLimit, t.subBedgeLimit, t.interiorLimit, t.hevThreshold]

macro "edge_terms" : tactic => `(tactic| to_terms [Segment.list, segmentOf, limitsOf, mbFilter, subblockFilter, simpleSegment, filterYes, hev, commonAdjust,
  c, u2s, s2u, apart, apply_ite Segment.p3, apply_ite Segment.p2, apply_ite Segment.p1, apply_ite Segment.p0, apply_ite Segment.q0, apply_ite Segment.q1,
  apply_ite Segment.q2, apply_ite Segment.q3])

/- ---- Predictions ---- -/

/-- `predict` as a function of what is next to the block -/
def around (A L : Nat → Int) (P : Int) (up side : Bool) (n : Nat) (mode : MbMode) : Array Nat :=
  let known := (if up then (List.range n).map A else []) ++ (if side then (List.range n).map L else [])
  let mean : Int := if known.isEmpty then 128 else (known.sum + known.length / 2) / known.length
  Array.ofFn fun i : Fin (n * n) =>
    let column := i.val % n
    let row := i.val / n
    clamp255 <| match mode with
      | .dc => mean
      | .v => A column
      | .h => L row
      | .tm => L row + A column - P

theorem predict_around (plane : Samples) (x y n : Nat) (mode : MbMode) :
    predict plane x y n mode = around (fun i => plane.sample (x + i) (y - 1)) (fun i => plane.sample (x - 1) (y + i)) (plane.sample (x - 1) (y - 1))
      (y != 0) (x != 0) n mode := by
  by_cases h : y = 0 <;> by_cases k : x = 0 <;> simp [predict, around, h, k] <;> rfl

macro "prediction_terms" : tactic => `(tactic| to_terms [around, predictSubblock, Array.toList_map, Array.toList_replicate, Array.toList_ofFn, clamp255,
  Bool.false_eq_true, List.nil_append, List.append_nil, List.cons_append, List.isEmpty_cons, List.isEmpty_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil])

/- ---- Transforms ---- -/

/-- The first half of `inverse`: what it does with the columns, as rows -/
def columnsOf (one : (i0 i1 i2 i3 : Int) → List Int) (input : Array Int) : Array Int :=
  let columns := (List.range 4).map fun x => one input[x]! input[4 + x]! input[8 + x]! input[12 + x]!
  Array.ofFn fun k : Fin 16 => columns[k.val % 4]![k.val / 4]!

/-- The other half -/
def rowsOf (one : (i0 i1 i2 i3 : Int) → List Int) (round : Int) (middle : Array Int) : List Int :=
  let rows := (List.range 4).flatMap fun y => one middle[4 * y]! middle[4 * y + 1]! middle[4 * y + 2]! middle[4 * y + 3]!
  rows.map fun (value : Int) => (value + round) >>> 3

theorem inverse_halves (one : (i0 i1 i2 i3 : Int) → List Int) (round : Int) (input : Array Int) :
    inverse one round input = (do fits input; fits (columnsOf one input); return (rowsOf one round (columnsOf one input)).toArray) := rfl

/-- 16 numbers -/
def square (x : Nat → Int) : Array Int := #[x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7, x 8, x 9, x 10, x 11, x 12, x 13, x 14, x 15]

macro "transform_terms" : tactic => `(tactic| to_terms [columnsOf, rowsOf, square, dct1, wht1, timesSin, timesCos, Array.toList_ofFn])

set_option maxRecDepth 100000 in
/-- What the texts are about -/
def all : List (String × String) := [
  ("mbFilter", terms% (fun (x limit : Nat → Nat) => Segment.list (mbFilter (limitsOf limit) (segmentOf x))) with edge_terms),
  ("subblockFilter", terms% (fun (x limit : Nat → Nat) => Segment.list (subblockFilter (limitsOf limit) (segmentOf x))) with edge_terms),
  ("simpleSegment", terms% (fun (x limit : Nat → Nat) => Segment.list (simpleSegment (limit 0) (segmentOf x))) with edge_terms),
  ("thresholds", terms% (fun (level : Nat → Nat) => [0, 1, 2, 3, 4, 5, 6, 7].flatMap fun sharpness => Thresholds.list (thresholds (level 0) sharpness)) with
    to_terms [Thresholds.list, thresholds]),
  ("clamp255", terms% (fun (x : Nat → Int) => [clamp255 (x 0)]) with to_terms [clamp255]),
  ("subblock dc", terms% (fun (above left corner : Nat → Int) =>
    (predictSubblock #[above 0, above 1, above 2, above 3, above 4, above 5, above 6, above 7] #[left 0, left 1, left 2, left 3] (corner 0) .dc).toList) with prediction_terms),
  ("subblock tm", terms% (fun (above left corner : Nat → Int) =>
    (predictSubblock #[above 0, above 1, above 2, above 3, above 4, above 5, above 6, above 7] #[left 0, left 1, left 2, left 3] (corner 0) .tm).toList) with prediction_terms),
  ("subblock ve", terms% (fun (above left corner : Nat → Int) =>
    (predictSubblock #[above 0, above 1, above 2, above 3, above 4, above 5, above 6, above 7] #[left 0, left 1, left 2, left 3] (corner 0) .ve).toList) with prediction_terms),
  ("subblock he", terms% (fun (above left corner : Nat → Int) =>
    (predictSubblock #[above 0, above 1, above 2, above 3, above 4, above 5, above 6, above 7] #[left 0, left 1, left 2, left 3] (corner 0) .he).toList) with prediction_terms),
  ("subblock ld", terms% (fun (above left corner : Nat → Int) =>
    (predictSubblock #[above 0, above 1, above 2, above 3, above 4, above 5, above 6, above 7] #[left 0, left 1, left 2, left 3] (corner 0) .ld).toList) with prediction_terms),
  ("subblock rd", terms% (fun (above left corner : Nat → Int) =>
    (predictSubblock #[above 0, above 1, above 2, above 3, above 4, above 5, above 6, above 7] #[left 0, left 1, left 2, left 3] (corner 0) .rd).toList) with prediction_terms),
  ("subblock vr", terms% (fun (above left corner : Nat → Int) =>
    (predictSubblock #[above 0, above 1, above 2, above 3, above 4, above 5, above 6, above 7] #[left 0, left 1, left 2, left 3] (corner 0) .vr).toList) with prediction_terms),
  ("subblock vl", terms% (fun (above left corner : Nat → Int) =>
    (predictSubblock #[above 0, above 1, above 2, above 3, above 4, above 5, above 6, above 7] #[left 0, left 1, left 2, left 3] (corner 0) .vl).toList) with prediction_terms),
  ("subblock hd", terms% (fun (above left corner : Nat → Int) =>
    (predictSubblock #[above 0, above 1, above 2, above 3, above 4, above 5, above 6, above 7] #[left 0, left 1, left 2, left 3] (corner 0) .hd).toList) with prediction_terms),
  ("subblock hu", terms% (fun (above left corner : Nat → Int) =>
    (predictSubblock #[above 0, above 1, above 2, above 3, above 4, above 5, above 6, above 7] #[left 0, left 1, left 2, left 3] (corner 0) .hu).toList) with prediction_terms),
  ("large 8 dc 0 0", terms% (fun (above left corner : Nat → Int) => (around above left (corner 0) false false 8 .dc).toList) with prediction_terms),
  ("large 8 dc 1 0", terms% (fun (above left corner : Nat → Int) => (around above left (corner 0) true false 8 .dc).toList) with prediction_terms),
  ("large 8 dc 0 1", terms% (fun (above left corner : Nat → Int) => (around above left (corner 0) false true 8 .dc).toList) with prediction_terms),
  ("large 8 dc 1 1", terms% (fun (above left corner : Nat → Int) => (around above left (corner 0) true true 8 .dc).toList) with prediction_terms),
  ("large 8 v 1 1", terms% (fun (above left corner : Nat → Int) => (around above left (corner 0) true true 8 .v).toList) with prediction_terms),
  ("large 8 h 1 1", terms% (fun (above left corner : Nat → Int) => (around above left (corner 0) true true 8 .h).toList) with prediction_terms),
  ("large 8 tm 1 1", terms% (fun (above left corner : Nat → Int) => (around above left (corner 0) true true 8 .tm).toList) with prediction_terms),
  ("large 16 dc 0 0", terms% (fun (above left corner : Nat → Int) => (around above left (corner 0) false false 16 .dc).toList) with prediction_terms),
  ("large 16 dc 1 0", terms% (fun (above left corner : Nat → Int) => (around above left (corner 0) true false 16 .dc).toList) with prediction_terms),
  ("large 16 dc 0 1", terms% (fun (above left corner : Nat → Int) => (around above left (corner 0) false true 16 .dc).toList) with prediction_terms),
  ("large 16 dc 1 1", terms% (fun (above left corner : Nat → Int) => (around above left (corner 0) true true 16 .dc).toList) with prediction_terms),
  ("large 16 v 1 1", terms% (fun (above left corner : Nat → Int) => (around above left (corner 0) true true 16 .v).toList) with prediction_terms),
  ("large 16 h 1 1", terms% (fun (above left corner : Nat → Int) => (around above left (corner 0) true true 16 .h).toList) with prediction_terms),
  ("large 16 tm 1 1", terms% (fun (above left corner : Nat → Int) => (around above left (corner 0) true true 16 .tm).toList) with prediction_terms),
  ("dct columns", terms% (fun (x : Nat → Int) => (columnsOf dct1 (square x)).toList) with transform_terms),
  ("dct rows", terms% (fun (x : Nat → Int) => rowsOf dct1 4 (square x)) with transform_terms),
  ("wht columns", terms% (fun (x : Nat → Int) => (columnsOf wht1 (square x)).toList) with transform_terms),
  ("wht rows", terms% (fun (x : Nat → Int) => rowsOf wht1 3 (square x)) with transform_terms)]

end Kotsubu.Spec.Terms
