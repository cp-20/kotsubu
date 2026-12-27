import Spec.WriterPlanned

/-! # From the emitting call to the returned bytes

The caller fixes its arguments, the choices of its bit writers, the old
output and the available space before the result is examined. A return
value cannot define its own notion of success. -/

namespace Kotsubu.Spec.Writer

private def checkPixels (p : Pixels) (images : List Image) (file : File) : Read Unit := do
  checkImages .vp8l images file
  let (pic, _) ← Vp8l.readImage file 0
  rule "all channels of the original pixels, after undoing the transforms"
    (pic.w = p.w && pic.h = p.h && pic.values = p.source.values)

private def checkAlpha (w h : Nat) (values : Array UInt8) (file : File) : Read Unit := do
  Webp.strictAlpha w h file
  let plane ← readAlpha w h file
  rule "the unfiltered alpha plane equals the original" (plane.w = w && plane.h = h && plane.values = values)

/-- Check the actual returned payload, including all headers, unused
    bits, escaping and the end position. -/
def Emission.check (file : File) : Emission → Read Unit
  | .deflate input blocks _ => do checkDeflate (← input.source) blocks file
  | .vp8l_alpha w h source _ images => do
    checkAlpha w h source.data file
    if !images.isEmpty then checkImages (.alpha w h) images file
  | .mask_write w h unseen images => do
    checkImages (.mask w h) images file
    checkAlpha w h (maskSource w h unseen).values file
  | .vp8l_colors p _ images | .vp8l_any p images | .vp8l_write_plain p _ images =>
    checkPixels p images file
  | .jpeg_write s _ q scans | .jpeg_write_planes s _ q scans =>
    checkScans (s.plan q.levels q.gray) scans file

def Call.enough (c : Call) (planned : File) : Bool := c.prior.size + planned.size ≤ c.capacity

/-- Record both the size field and the concatenation of the live pieces.
    Only a write without enough room may report an allocation failure.
    In that case a partial append is allowed, but the old bytes must stay. -/
def Call.accepts (c : Call) (out : Return) : Bool :=
  c.input.planned.toOption.any fun expected =>
    c.prior.size ≤ out.size && out.size ≤ c.capacity && out.bytes.size = out.size &&
    (out.bytes.extract 0 c.prior.size).data = c.prior.data &&
    if c.enough expected then
      out.status = c.input.success && out.size = c.prior.size + expected.size &&
        out.bytes.data = (c.prior ++ expected).data &&
        (c.input.check (out.bytes.extract c.prior.size out.size)).toOption.isSome
    else out.status = c.input.noMemory

/-- The obligation for an actual call and its independently recorded
    result. There is no success predicate to instantiate. -/
def FromHeaders (c : Call) (out : Return) : Prop := c.accepts out = true

theorem success_with_room {c : Call} {out : Return} {file : File}
    (h : FromHeaders c out) (original : c.input.planned = .ok file) (room : c.enough file) :
    out.status = c.input.success ∧ out.size = c.prior.size + file.size ∧
      out.bytes.data = (c.prior ++ file).data ∧
      c.input.check (out.bytes.extract c.prior.size out.size) = .ok () := by
  simp only [FromHeaders, Call.accepts, original, Except.toOption, Option.any, room,
    ite_true, Bool.and_eq_true, decide_eq_true_eq] at h
  cases decoded : c.input.check (out.bytes.extract c.prior.size out.size) with
  | error e => simp [decoded] at h
  | ok x =>
    cases x
    exact ⟨h.2.1.1.1, h.2.1.1.2, h.2.1.2, rfl⟩

/-- Conversely, a success always fits. The size of the original plan
    witnesses this fact, without an estimate made from the return. -/
theorem room_on_success {c : Call} {out : Return}
    (h : FromHeaders c out) (status : out.status = c.input.success) :
    ∃ file, c.input.planned = .ok file ∧ c.enough file := by
  cases plan : c.input.planned with
  | error e => simp [FromHeaders, Call.accepts, plan, Except.toOption] at h
  | ok file =>
    refine ⟨file, rfl, ?_⟩
    by_cases no : c.enough file
    · exact no
    have different : c.input.success ≠ c.input.noMemory := by
      unfold Emission.noMemory
      split <;> omega
    simp [FromHeaders, Call.accepts, plan, Except.toOption, no, status, different] at h

end Kotsubu.Spec.Writer
