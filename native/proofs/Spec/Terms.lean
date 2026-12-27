import Lean
import Spec.Vp8Filter
import Spec.Vp8Transform
import Spec.Vp8l
import Spec.PngPixels
import Spec.Vp8Drawn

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
  let input (x : FVarId) (k : Expr) : StateRefT Printed MetaM Nat := do
    let some k := k.nat? | throwError "nobody knows which input this is: {e}"
    add s!"in {← x.getUserName} {k}"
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
    | (``HMod.hMod, #[t, _, _, _, a, b]) => op "%" t [a, b]
    | (``Int.tdiv, #[a, b]) => logic "tdiv" [a, b]
    | (``Min.min, #[t, _, a, b]) => op "min" t [a, b]
    | (``Max.max, #[t, _, a, b]) => op "max" t [a, b]
    | (``UInt8.toNat, #[.app (.fvar x) k]) => input x k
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
      | .app (.fvar x) k => input x k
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
  | (``ByteArray.mk, #[array]) => known array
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

/- ---- Bytes ---- -/

theorem byte_of_nat (n : Nat) : n.toUInt8.toNat = n % 256 := UInt8.toNat_ofNat'

theorem byte_of_int (x : Int) : (UInt8.ofInt x).toNat = (x % 256).toNat := by
  have : (UInt8.ofInt x).toNat = (x % 256).toNat % 256 := UInt8.toNat_ofNat'
  omega

theorem byte_add (a b : UInt8) : (a + b).toNat = (a.toNat + b.toNat) % 256 := UInt8.toNat_add a b

theorem signed_byte (a : UInt8) : a.toInt8.toInt = if a.toNat < 128 then (a.toNat : Int) else a.toNat - 256 := by
  have less : a.toNat < 256 := a.toNat_lt
  have : a.toInt8.toInt = if 2 * a.toNat < 256 then (a.toNat : Int) else a.toNat - 256 := BitVec.toInt_eq_toNat_cond a.toBitVec
  omega

simproc known_byte (ByteArray.get! _ _) := fun e => do
  let_expr ByteArray.get! bytes k := e | return .continue
  let some k := k.nat? | return .continue
  let some x := (← known bytes).bind (·[k]?) | return .continue
  return .visit { expr := x }

simproc known_size (ByteArray.size _) := fun e => do
  let_expr ByteArray.size bytes := e | return .continue
  let some all ← known bytes | return .continue
  return .visit { expr := toExpr all.length }

simproc known_less ((_ : Nat) < _) := fun e => do
  let_expr LT.lt _ _ a b := e | return .continue
  let (some a, some b) := (a.nat?, b.nat?) | return .continue
  if a < b then return .visit { expr := mkConst ``True, proof? := ← mkEqTrue (← mkDecideProof e) }
  return .visit { expr := mkConst ``False, proof? := ← mkEqFalse (← mkDecideProof (mkNot e)) }

/-- A component of one of two colors. `apply_ite` alone doesn't see that the condition is still the same after its parts
    have become simpler. -/
simproc known_component (UInt8.toNat _) := fun e => do
  let_expr UInt8.toNat component := e | return .continue
  let .app part color := component | return .continue
  let_expr ite type condition decision x y := color | return .continue
  let f ← withLocalDeclD `color type fun c => mkLambdaFVars #[c] (mkApp (mkConst ``UInt8.toNat) (.app part c))
  let result ← withDefault <| mkAppOptM ``ite #[mkConst ``Nat, condition, decision, (mkApp f x).headBeta, (mkApp f y).headBeta]
  return .visit { expr := result, proof? := ← withDefault <| mkAppOptM ``apply_ite #[type, mkConst ``Nat, f, condition, decision, x, y] }

/- ---- Lossless WebP ---- -/

/-- The components in the order of memory -/
def colorOf (x : Nat → UInt8) : Color := { b := x 0, g := x 1, r := x 2, a := x 3 }
def Color.list (c : Color) : List Nat := [c.b.toNat, c.g.toNat, c.r.toNat, c.a.toNat]

macro "lossless_terms" : tactic => `(tactic| to_terms [Color.list, colorOf, Vp8l.prediction, Vp8l.predict, Vp8l.average2, Vp8l.select, Vp8l.clampAddSubtractFull,
  Vp8l.clampAddSubtractHalf, Vp8l.clampByte, Vp8l.each, Vp8l.colorTransformDelta, Vp8l.undoColorPixel, Vp8l.addGreen, List.size_toArray, List.length_cons,
  List.length_nil, byte_of_nat, byte_of_int, byte_add, signed_byte, known_component, known_less,
  UInt8.reduceToNat])

/- ---- Filters of PNG ---- -/

/-- Three bytes, where a pixel has two -/
def rowOf (filter : Nat) (x above : Nat → UInt8) : List Nat :=
  (Png.unfilter filter 2 ⟨#[x 0, x 1, x 2]⟩ ⟨#[above 0, above 1, above 2]⟩).data.toList.map UInt8.toNat

macro "png_terms" : tactic => `(tactic| to_terms [rowOf, Png.unfilter, Png.taken, Png.paeth, known_byte, known_size, known_less, byte_of_nat])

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
  -- All 16 blocks of a macroblock, one after the other. The samples inside of it are row by row.
  ("neighbours", terms% (fun (above right left corner inside : Nat → Int) => (List.range 16).flatMap fun k =>
    let (a, l, c) := Drawn.neighbours above right left (corner 0) (fun column row => inside (16 * row + column)) k
    a.toList ++ l.toList ++ [c]) with to_terms [Drawn.neighbours, Array.toList_ofFn, List.range, List.range.loop, List.cons_append, List.nil_append, eq_self, known_less, Nat.reduceLeDiff,
      Nat.reduceEqDiff, true_or, or_true, false_or, or_false, true_and, false_and, and_true, and_false]),
  -- Each edge has three numbers.
  ("edges", terms% (fun (_none : Nat → Nat) => [8, 16].flatMap fun n => [false, true].flatMap fun left => [false, true].flatMap fun above => [false, true].flatMap fun inside =>
    (Drawn.edges n left above inside).flatMap fun e => [e.outer.toNat, e.vertical.toNat, e.at_]) with to_terms [Bool.toNat, Bool.cond_true, Bool.cond_false]),
  ("dct columns", terms% (fun (x : Nat → Int) => (columnsOf dct1 (square x)).toList) with transform_terms),
  ("dct rows", terms% (fun (x : Nat → Int) => rowsOf dct1 4 (square x)) with transform_terms),
  ("wht columns", terms% (fun (x : Nat → Int) => (columnsOf wht1 (square x)).toList) with transform_terms),
  ("wht rows", terms% (fun (x : Nat → Int) => rowsOf wht1 3 (square x)) with transform_terms),
  ("lossless 0", terms% (fun (left above right corner : Nat → UInt8) =>
    Color.list (Vp8l.predict 0 (colorOf left) (colorOf above) (colorOf right) (colorOf corner))) with lossless_terms),
  ("lossless 1", terms% (fun (left above right corner : Nat → UInt8) =>
    Color.list (Vp8l.predict 1 (colorOf left) (colorOf above) (colorOf right) (colorOf corner))) with lossless_terms),
  ("lossless 2", terms% (fun (left above right corner : Nat → UInt8) =>
    Color.list (Vp8l.predict 2 (colorOf left) (colorOf above) (colorOf right) (colorOf corner))) with lossless_terms),
  ("lossless 3", terms% (fun (left above right corner : Nat → UInt8) =>
    Color.list (Vp8l.predict 3 (colorOf left) (colorOf above) (colorOf right) (colorOf corner))) with lossless_terms),
  ("lossless 4", terms% (fun (left above right corner : Nat → UInt8) =>
    Color.list (Vp8l.predict 4 (colorOf left) (colorOf above) (colorOf right) (colorOf corner))) with lossless_terms),
  ("lossless 5", terms% (fun (left above right corner : Nat → UInt8) =>
    Color.list (Vp8l.predict 5 (colorOf left) (colorOf above) (colorOf right) (colorOf corner))) with lossless_terms),
  ("lossless 6", terms% (fun (left above right corner : Nat → UInt8) =>
    Color.list (Vp8l.predict 6 (colorOf left) (colorOf above) (colorOf right) (colorOf corner))) with lossless_terms),
  ("lossless 7", terms% (fun (left above right corner : Nat → UInt8) =>
    Color.list (Vp8l.predict 7 (colorOf left) (colorOf above) (colorOf right) (colorOf corner))) with lossless_terms),
  ("lossless 8", terms% (fun (left above right corner : Nat → UInt8) =>
    Color.list (Vp8l.predict 8 (colorOf left) (colorOf above) (colorOf right) (colorOf corner))) with lossless_terms),
  ("lossless 9", terms% (fun (left above right corner : Nat → UInt8) =>
    Color.list (Vp8l.predict 9 (colorOf left) (colorOf above) (colorOf right) (colorOf corner))) with lossless_terms),
  ("lossless 10", terms% (fun (left above right corner : Nat → UInt8) =>
    Color.list (Vp8l.predict 10 (colorOf left) (colorOf above) (colorOf right) (colorOf corner))) with lossless_terms),
  ("lossless 11", terms% (fun (left above right corner : Nat → UInt8) =>
    Color.list (Vp8l.predict 11 (colorOf left) (colorOf above) (colorOf right) (colorOf corner))) with lossless_terms),
  ("lossless 12", terms% (fun (left above right corner : Nat → UInt8) =>
    Color.list (Vp8l.predict 12 (colorOf left) (colorOf above) (colorOf right) (colorOf corner))) with lossless_terms),
  ("lossless 13", terms% (fun (left above right corner : Nat → UInt8) =>
    Color.list (Vp8l.predict 13 (colorOf left) (colorOf above) (colorOf right) (colorOf corner))) with lossless_terms),
  -- The pixels of a picture with three columns: which others predict them
  ("lossless place 0", terms% (fun (_none : Nat → UInt8) => Color.list (Vp8l.prediction 3 10 #[])) with lossless_terms),
  ("lossless place 1", terms% (fun (a : Nat → UInt8) => Color.list (Vp8l.prediction 3 10 #[colorOf a])) with lossless_terms),
  ("lossless place 2", terms% (fun (a b : Nat → UInt8) => Color.list (Vp8l.prediction 3 10 #[colorOf a, colorOf b])) with lossless_terms),
  ("lossless place 3", terms% (fun (a b c : Nat → UInt8) => Color.list (Vp8l.prediction 3 10 #[colorOf a, colorOf b, colorOf c])) with lossless_terms),
  ("lossless place 4", terms% (fun (a b c d : Nat → UInt8) => Color.list (Vp8l.prediction 3 10 #[colorOf a, colorOf b, colorOf c, colorOf d])) with lossless_terms),
  ("lossless place 5", terms% (fun (a b c d e : Nat → UInt8) => Color.list (Vp8l.prediction 3 10 #[colorOf a, colorOf b, colorOf c, colorOf d, colorOf e])) with lossless_terms),
  ("lossless crossed", terms% (fun (element x : Nat → UInt8) => Color.list (Vp8l.undoColorPixel (colorOf element) (colorOf x))) with lossless_terms),
  ("lossless green", terms% (fun (x : Nat → UInt8) => Color.list (Vp8l.addGreen (colorOf x))) with lossless_terms),
  ("png filter 0", terms% (fun (a b c : Nat → Nat) => [Png.taken 0 (a 0) (b 0) (c 0)]) with png_terms),
  ("png row 0", terms% (fun (x above : Nat → UInt8) => rowOf 0 x above) with png_terms),
  ("png filter 1", terms% (fun (a b c : Nat → Nat) => [Png.taken 1 (a 0) (b 0) (c 0)]) with png_terms),
  ("png row 1", terms% (fun (x above : Nat → UInt8) => rowOf 1 x above) with png_terms),
  ("png filter 2", terms% (fun (a b c : Nat → Nat) => [Png.taken 2 (a 0) (b 0) (c 0)]) with png_terms),
  ("png row 2", terms% (fun (x above : Nat → UInt8) => rowOf 2 x above) with png_terms),
  ("png filter 3", terms% (fun (a b c : Nat → Nat) => [Png.taken 3 (a 0) (b 0) (c 0)]) with png_terms),
  ("png row 3", terms% (fun (x above : Nat → UInt8) => rowOf 3 x above) with png_terms),
  ("png filter 4", terms% (fun (a b c : Nat → Nat) => [Png.taken 4 (a 0) (b 0) (c 0)]) with png_terms),
  ("png row 4", terms% (fun (x above : Nat → UInt8) => rowOf 4 x above) with png_terms)]

end Kotsubu.Spec.Terms
