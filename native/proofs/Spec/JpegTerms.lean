import Spec.Terms
import Spec.JpegChecked

/-! # What the JPEG writer calculates, as plain terms for z3 (see Terms.lean) -/

namespace Kotsubu.Spec.Terms

open JpegWritten

/-- The writer has its tables by columns. -/
def turned (x : Nat → Int) (k : Nat) : Int := x (k % 8 * 8 + k / 8)

/-- All levels in the order of the file, and which of them stay -/
def jpegWritten (strength factor shift none weak : Nat → Int) : List Int :=
  let d : Division := ⟨turned factor, turned shift, turned none, turned weak⟩
  ((List.range 64).map fun i => d.level (turned strength) JpegLimits.places[i]!) ++ (List.range 64).map fun i => if d.stays (turned strength) i then 1 else 0

macro "jpeg_terms" : tactic => `(tactic| to_terms [jpegWritten, turned, Division.level, Division.quotient, Division.some, Division.stays, JpegWritten.times, saturated, JpegLimits.places,
  List.range, List.range.loop, List.map_cons, List.map_nil, List.cons_append, List.nil_append, known_less, Nat.reduceLeDiff,
  Bool.false_eq_true, ne_eq, not_true_eq_false, not_false_eq_true, Nat.reduceEqDiff, eq_self, true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false])

/-- A check with these tables, by columns, too -/
def checkOf (scale eight half limits : Nat → Int) : Check := ⟨turned scale, turned eight, turned half, limits 0, limits 1⟩

macro "check_terms" : tactic => `(tactic| to_terms [turned, checkOf, Check.wave, Check.lost, Check.inFile, Check.looksRight, Check.isRight, staysIn, saturated, wrapped, back, behindOf, patterns,
  JpegWritten.times, JpegLimits.places, List.range, List.range.loop, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.foldl_cons, List.foldl_nil, known_less, Nat.reduceLeDiff,
  Bool.false_eq_true, ne_eq, not_true_eq_false, not_false_eq_true, Nat.reduceEqDiff, eq_self, true_and, and_true, false_and, and_false, true_or, or_true, false_or, or_false])

set_option maxRecDepth 100000 in
def jpeg : List (String × String) := [
  ("jpeg written", terms% (fun (strength factor shift none weak : Nat → Int) => jpegWritten strength factor shift none weak) with jpeg_terms),
  -- What square_stays() calculates on its way, one step after the other
  ("jpeg stays file", terms% (fun (level kept eight : Nat → Int) =>
    (List.range 64).map (Check.inFile (checkOf eight eight eight eight) (turned level) (turned kept))) with check_terms),
  ("jpeg stays back", terms% (fun (x : Nat → Int) => (List.range 8).map (back x)) with check_terms),
  ("jpeg stays behind", terms% (fun (value : Nat → Int) => [behindOf (value 0)]) with check_terms),
  ("jpeg stays first", terms% (fun (level kept strength scale eight half limits : Nat → Int) =>
    [if (checkOf scale eight half limits).looksRight (turned level) (turned kept) (turned strength) then 1 else 0]) with check_terms),
  ("jpeg stays second", terms% (fun (strength scale half limits waves first behind : Nat → Int) =>
    [if (checkOf scale scale half limits).isRight (turned strength) (turned waves) first (turned behind) then 1 else 0]) with check_terms)]

end Kotsubu.Spec.Terms
