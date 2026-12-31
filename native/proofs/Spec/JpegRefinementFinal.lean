import Spec.JpegRefinementDrain

/-! # Reading the final corrections after the last signed square

The physical output is the tail selected from the observed
level and mask arrays. The run begins in the previous signed
square exactly when that square still has an open tail. No
claim about an independent list of correction bits is needed. -/

namespace Kotsubu.Spec.Jpeg.RefinementFinal
open RefinementMatch (Source)
open RefinementDrain RefinementRemainder RefinementLast

def ready (scan : Scan) (pending : List ACMany.Block) :=
  (∀ b bs, pending = b :: bs → b.first ≤ scan.last) ∧ ∀ b ∈ pending, ACMany.valid scan b

def returns (s : HeaderNames.Scan) (scan : Scan) (src : List Source) (before : Nat)
    (o : Output) (pending : List ACMany.Block) (arrays : List (Array Int))
    (left right : List HeaderNames.Input) :=
  let raw := (sent scan src before o).1
  let words := ACManyEnd.words s.mode pending
  (sent scan src before o).2 = 0 ∧
  (∀ j y, raw[j]? = some y → PhysicalWords.atWord s (left ++ words ++ right) (left.length + j) y) ∧
  ∀ w : Writer.Buffer, w.held.Clean ∧ w.held.size < 8 → ∀ tail back,
    let data := ACFinish.file s left right raw w tail back
    let i := (w.bits .jpeg).length + (s.stream left).length
    ACManyBytes.received s scan data pending i =
      .ok (arrays, i + (s.stream words).length, 0)

variable {s : HeaderNames.Scan} {scan : Scan} {src prev : List Source} {a : Source}
  {o : Output} {before : Nat} {pending : List ACMany.Block}
  {left right : List HeaderNames.Input}

theorem suffix (s : HeaderNames.Scan) (order : ACTarget.band scan)
    (no : quiet scan src) (a : Source) :
    ready scan (RefinementPending.run s scan a.q (targets src)) :=
  ⟨fun _ _ eq => RefinementPending.start s order eq,
    RefinementPending.valid s order (list no) _⟩

theorem identified (s : HeaderNames.Scan) (order : ACTarget.band scan)
    (has : signed scan a) (no : quiet scan src) (prev : List Source) (before : Nat) :
    identifies scan (prev ++ a :: src) before (RefinementPending.run s scan a.q (targets src)) :=
  ⟨count s has no prev before, corrections s order has no prev⟩

attribute [local irreducible] returns ACMany.updated RefinementPending.output

theorem read (mode : s.mode = 2) (ac : ACBytes.later scan) (seen : observed scan src before o)
    (same : identifies scan src before pending) (ok : ready scan pending)
    (header : SquareBytes.Tables s (left ++ ACManyEnd.words s.mode pending ++ right))
    (early : Events.fits s.mode left) (late : Events.fits s.mode right) :
    returns s scan src before o pending (pending.map (ACMany.updated scan)) left right := by
  have raw := emitted mode ac seen same
  have fits : Events.fits s.mode (ACManyEnd.words s.mode pending) := by
    rw [mode]
    exact ACManyEnd.fits (size ac seen same).1 (size ac seen same).2
  have names := PhysicalWords.all header (Events.append (Events.append early fits) late)
    (congrArg Prod.fst raw).symm
  unfold returns
  exact ⟨congrArg Prod.snd raw, fun j y h => (names.2 j y h).2,
    fun w clean tail back => (RefinementDrain.read mode ac seen same ok.1 ok.2 header
      early late w clean tail back).2.2⟩

theorem signedEnd (mode : s.mode = 2) (ac : ACBytes.later scan)
    (has : signed scan a) (no : quiet scan src) (seen : observed scan (prev ++ a :: src) before o)
    (header : SquareBytes.Tables s (left ++ ACManyEnd.words s.mode
      (RefinementPending.run s scan a.q (targets src)) ++ right))
    (early : Events.fits s.mode left) (late : Events.fits s.mode right) :
    returns s scan (prev ++ a :: src) before o (RefinementPending.run s scan a.q (targets src))
      (RefinementPending.output scan a.q (targets src)) left right := by
  rw [← RefinementPending.updated s ac.1 (list no) a.q]
  exact read mode ac seen (identified s ac.1 has no prev before) (suffix s ac.1 no a) header early late
/-- info: 'Kotsubu.Spec.Jpeg.RefinementFinal.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms suffix

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFinal.identified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms identified

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFinal.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

/-- info: 'Kotsubu.Spec.Jpeg.RefinementFinal.signedEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms signedEnd

end Kotsubu.Spec.Jpeg.RefinementFinal
