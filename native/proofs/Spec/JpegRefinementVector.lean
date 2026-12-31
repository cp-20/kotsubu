import Spec.JpegRefinementFields

/-! # All words and field sizes of a JPEG refinement scan

The writer passes a count between calls. The interpretation
passes the corresponding list of pending squares instead.
The last word is produced only if the count is nonzero. -/

namespace Kotsubu.Spec.Jpeg.RefinementVector
open RefinementCall RefinementPayload

def written (scan : Scan) : Nat → List Packet → List Nat
  | n, [] => RefinementClose.raw n
  | n, p :: ps =>
    let got := output scan n p
    got.1 ++ written scan got.2 ps

def fields (s : HeaderNames.Scan) (scan : Scan) :
    List ACMany.Block → List Packet → List HeaderNames.Input
  | old, [] => RefinementClose.words s.mode old
  | old, p :: ps => inputs s scan old p ++ fields s scan (next s scan old p.call) ps

variable {s : HeaderNames.Scan} {scan : Scan} {old : List ACMany.Block} {ps : List Packet}

attribute [local irreducible] RefinementClose.words RefinementClose.raw output inputs
  next Events.fits TokenBuffer.value

theorem equal (mode : s.mode = 2) (ac : ACBytes.later scan)
    (ok : safe scan old) (seen : ∀ p ∈ ps, checked scan p) :
    written scan old.length ps = (fields s scan old ps).map (TokenBuffer.value s.mode) := by
  induction ps generalizing old with
  | nil => rw [written, fields, RefinementClose.value mode ok.2]
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp seen
    rw [written, fields, List.map_append, packet mode ac ok head]
    dsimp only
    rw [ih (ready s ac ok head) tail]

theorem fits (mode : s.mode = 2) (ac : ACBytes.later scan)
    (ok : safe scan old) (seen : ∀ p ∈ ps, checked scan p) :
    Events.fits s.mode (fields s scan old ps) := by
  induction ps generalizing old with
  | nil => exact RefinementFields.close mode ok.2
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp seen
    exact Events.append (RefinementFields.packet mode ac ok head) (ih (ready s ac ok head) tail)

theorem scanWords (mode : s.mode = 2) (ac : ACBytes.later scan)
    (seen : ∀ p ∈ ps, checked scan p) :
    written scan 0 ps = (fields s scan [] ps).map (TokenBuffer.value s.mode) ∧
      Events.fits s.mode (fields s scan [] ps) :=
  ⟨equal mode ac (initial scan) seen, fits mode ac (initial scan) seen⟩

theorem size (mode : s.mode = 2) (ac : ACBytes.later scan)
    (seen : ∀ p ∈ ps, checked scan p) :
    (written scan 0 ps).length = (fields s scan [] ps).length := by
  rw [(scanWords mode ac seen).1, List.length_map]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementVector.equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms equal

/-- info: 'Kotsubu.Spec.Jpeg.RefinementVector.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fits

/-- info: 'Kotsubu.Spec.Jpeg.RefinementVector.scanWords' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scanWords

/-- info: 'Kotsubu.Spec.Jpeg.RefinementVector.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms size

end Kotsubu.Spec.Jpeg.RefinementVector
