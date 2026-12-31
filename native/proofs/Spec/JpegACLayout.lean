import Spec.JpegACEmit
import Spec.JpegLaterBand

/-! # A refinement square specified by the writer's entries

The positions determine which signs, full skips and corrections
the writer may send. These conditions are independent of the bit
stream, the reader cursor and the intermediate coefficient arrays.
They imply all the reader's conditions on a later AC band. -/

namespace Kotsubu.Spec.Jpeg.ACLayout
open ACChange ACState ACGap Refine LaterBand

def prepend (op : RefineOp.Op) (p : Plan) : Plan := { p with ops := op :: p.ops }

def stops (last k pending : Nat) (e : RefineEnd.Kind) (path : Path) :=
  match e with
  | .covered => last < k ∨ 0 < pending
  | .packed => k ≤ last ∧ pending = 0 ∧ (bits path).length ≤ 13
  | .run n => k ≤ last ∧ pending = 0 ∧ 0 < n ∧ n ≤ 32767

inductive Fits (scan : Scan) (xs : Nat → Cell) : Nat → Nat → Plan → Prop where
  | endAt {k pending e path} :
      follows xs k path → k + path.length = scan.last + 1 → stops scan.last k pending e path →
      Fits scan xs k pending ⟨[], e, path⟩
  | more {k op p} : ACEmit.fits scan xs k op →
      Fits scan xs (k + op.path.length + 1) 0 p → Fits scan xs k 0 (prepend op p)

theorem close (s : HeaderNames.Scan) {scan : Scan} {xs c e path}
    (legal : sound xs) (held : Through scan.low xs c) (small : scan.last < 64)
    (gap : follows xs c.k path) (last : c.k + path.length = scan.last + 1)
    (kind : stops scan.last c.k c.ends e path) :
    allowed s scan c ⟨[], e, path⟩ ∧ Through scan.low xs (result s scan c ⟨[], e, path⟩) := by
  have start : Through scan.low xs (RefineClose.marked c e) := same held rfl rfl
  obtain ⟨valid, out⟩ := walkTo (scan := scan) legal start gap small (by
    change c.k + path.length ≤ _; omega)
  have endHere : (walk scan (RefineClose.marked c e) path).k = scan.last + 1 :=
    (position scan _ _).1.trans last
  have status : RefineEnd.allowed scan c e (bits path) := by cases e <;> exact kind
  exact ⟨⟨by omega, .inr rfl, .nil, status, valid, endHere⟩, same out endHere.symm rfl⟩

theorem followsPlan (s : HeaderNames.Scan) {scan : Scan} {xs c p}
    (legal : sound xs) (held : Through scan.low xs c) (small : scan.last < 64)
    (scale : 1 + scan.low ≤ scan.bits + 2) (fit : Fits scan xs c.k c.ends p) :
    allowed s scan c p ∧ Through scan.low xs (result s scan c p) := by
  generalize key : c.k = k, saved : c.ends = pending at fit
  induction fit generalizing c with
  | @endAt k pending e path gap last kind =>
    subst k pending
    exact close s legal held small gap last kind
  | @more k op p head _ ih =>
    subst k
    obtain ⟨accept, updated, next⟩ := ACEmit.accepted s legal held head small scale
    obtain ⟨inside, _, _, keep, _⟩ := RefineOp.progress (s := s) accept
    obtain ⟨⟨_, _, later, endHere⟩, done⟩ := ih updated next (keep.trans saved)
    exact ⟨⟨by omega, .inl saved, .cons accept later, endHere⟩, same done rfl rfl⟩

theorem readBack (s : HeaderNames.Scan) {scan : Scan} {xs c p}
    (legal : sound xs) (held : Through scan.low xs c) (small : scan.last < 64)
    (scale : 1 + scan.low ≤ scan.bits + 2) (fit : Fits scan xs c.k c.ends p)
    (i : Nat) (inside : i ≤ scan.last) :
    (result s scan c p).levels[i]? = some (after scan.low (xs i)) := by
  have done := (followsPlan s legal held small scale fit).2
  exact past done i (by change i < scan.last + 1; omega) (by omega)

/-- info: 'Kotsubu.Spec.Jpeg.ACLayout.close' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms close

/-- info: 'Kotsubu.Spec.Jpeg.ACLayout.followsPlan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms followsPlan

/-- info: 'Kotsubu.Spec.Jpeg.ACLayout.readBack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms readBack

end Kotsubu.Spec.Jpeg.ACLayout
