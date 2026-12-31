import Spec.JpegRefinementCall

/-! # The boundary words through an entire refinement scan

Record the optional forced run before each batch, its final
correction suffix, and the closing word at the end of the scan.
This record deliberately excludes the sign slots inside each
batch. One traversal uses integer counts and observed masks.
The other keeps the actual squares and encodes their pending
runs. Their records coincide for every number of batches. -/

namespace Kotsubu.Spec.Jpeg.RefinementTrace
open RefinementCall

structure Trace where
  calls : List (List Nat × List Nat)
  last : List Nat

def push (front back : List Nat) (rest : Trace) : Trace :=
  ⟨(front, back) :: rest.calls, rest.last⟩

def actual (scan : Scan) : Nat → List Batch → Trace
  | n, [] => ⟨[], RefinementClose.raw n⟩
  | n, b :: bs =>
    let x := RefinementDrain.sent scan b.src (input n) b.stored
    push (RefinementReserve.raw n) x.1 (actual scan x.2 bs)

def encode (s : HeaderNames.Scan) (xs : List HeaderNames.Input) := xs.map (TokenBuffer.value s.mode)

def expected (s : HeaderNames.Scan) (scan : Scan) : List ACMany.Block → List Batch → Trace
  | old, [] => ⟨[], encode s (RefinementClose.words s.mode old)⟩
  | old, b :: bs =>
    let first := RefinementClose.words s.mode (RefinementReserve.emit old)
    let final := RefinementContinue.words s.mode (ending s scan old b)
    push (encode s first) (encode s final) (expected s scan (next s scan old b) bs)

def pending (s : HeaderNames.Scan) (scan : Scan) (old : List ACMany.Block) (bs : List Batch) :=
  bs.foldl (next s scan) old

variable {s : HeaderNames.Scan} {scan : Scan} {old : List ACMany.Block} {bs : List Batch}

theorem safeAfter (s : HeaderNames.Scan) (ac : ACBytes.later scan) (ok : safe scan old)
    (all : ∀ b ∈ bs, seen scan b) : safe scan (pending s scan old bs) := by
  induction bs generalizing old with
  | nil => exact ok
  | cons b bs ih =>
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp all
    exact ih (after s ac ok here) rest

theorem close (mode : s.mode = 2) (ok : safe scan old) :
    RefinementReserve.raw old.length =
      encode s (RefinementClose.words s.mode (RefinementReserve.emit old)) := by
  rw [RefinementReserve.words]
  exact (RefinementClose.value mode (Nat.le_trans (RefinementReserve.length old) ok.2)).symm

attribute [local irreducible] RefinementDrain.sent RefinementClose.raw RefinementContinue.words
  RefinementClose.words next

theorem trace (mode : s.mode = 2) (ac : ACBytes.later scan) (ok : safe scan old)
    (all : ∀ b ∈ bs, seen scan b) : actual scan old.length bs = expected s scan old bs := by
  induction bs generalizing old with
  | nil =>
    rw [actual, expected, encode, RefinementClose.value mode ok.2]
  | cons b bs ih =>
    obtain ⟨here, rest⟩ := List.forall_mem_cons.mp all
    rw [actual, expected, step mode ac ok here, close mode ok]
    dsimp only
    rw [ih (after s ac ok here) rest]
    rfl

theorem last (s : HeaderNames.Scan) (scan : Scan) (old : List ACMany.Block) (bs : List Batch) :
    (expected s scan old bs).last = encode s (RefinementClose.words s.mode (pending s scan old bs)) := by
  induction bs generalizing old with
  | nil => rfl
  | cons b bs ih => exact ih (next s scan old b)

theorem calls (scan : Scan) (n : Nat) (bs : List Batch) :
    (actual scan n bs).calls.length = bs.length := by
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    rw [actual]
    dsimp only [push, List.length_cons]
    rw [ih]

theorem scanWords (mode : s.mode = 2) (ac : ACBytes.later scan) (all : ∀ b ∈ bs, seen scan b) :
    actual scan 0 bs = expected s scan [] bs ∧ safe scan (pending s scan [] bs) :=
  ⟨trace mode ac (initial scan) all, safeAfter s ac (initial scan) all⟩
/-- info: 'Kotsubu.Spec.Jpeg.RefinementTrace.safeAfter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms safeAfter

/-- info: 'Kotsubu.Spec.Jpeg.RefinementTrace.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms close

/-- info: 'Kotsubu.Spec.Jpeg.RefinementTrace.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trace

/-- info: 'Kotsubu.Spec.Jpeg.RefinementTrace.last' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms last

/-- info: 'Kotsubu.Spec.Jpeg.RefinementTrace.calls' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms calls

/-- info: 'Kotsubu.Spec.Jpeg.RefinementTrace.scanWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scanWords

end Kotsubu.Spec.Jpeg.RefinementTrace
