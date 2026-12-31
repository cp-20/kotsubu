import Spec.JpegEndCodes

/-! # AC instructions of the first scan of a band

Describe one instruction by its effect on levels. The reader is
given the table of the component and the cursor. Its choice of
instruction and the number of bits consumed follow from the file. -/

namespace Kotsubu.Spec.Jpeg.BandStep
open Writer Coefficient

inductive Op where
  | level (zeros : Nat) (value : Int)
  | skip
  | stop
  | run (blocks : Nat)

def stream (mode side : Nat) : Op → List HeaderNames.Input
  | .level z v => Events.ac mode side z v
  | .skip => EndCodes.skip mode side
  | .stop => EndCodes.stop side
  | .run b => Events.run mode b

def modeOK (scan : Scan) (mode side : Nat) :=
  mode = 1 ∧ side = 0 ∧ scan.progressive = true ∨ mode = 3 ∧ side < 2

def allowed (scan : Scan) (mode k : Nat) : Op → Prop
  | .level z v => z < 16 ∧ v ≠ 0 ∧ v.natAbs < 1024 ∧
      Signed.width v + scan.low ≤ scan.bits + 2 ∧ k + z ≤ scan.last
  | .skip => k + 16 ≤ scan.last
  | .stop => mode = 3
  | .run b => mode = 1 ∧ 0 < b ∧ b ≤ 32767

def move (scan : Scan) (c : Cursor) : Op → Cursor
  | .level z v => { c with k := c.k + z }.put (v * 2 ^ scan.low)
  | .skip => { c with k := c.k + 16 }
  | .stop => { c with ends := 1 }
  | .run b => { c with ends := b }

def advance (s : HeaderNames.Scan) (scan : Scan) (side : Nat) (c : Cursor) (op : Op) : Cursor :=
  { move scan c op with bit := c.bit + (s.stream (stream s.mode side op)).length }

theorem fits {scan mode side k op} (ok : modeOK scan mode side) (can : allowed scan mode k op) :
    Events.fits mode (stream mode side op) := by
  unfold modeOK at ok
  cases op with
  | level z v =>
    obtain ⟨a, b, c, _, _⟩ := can
    exact Events.ac_fits (by omega) a b c
  | skip =>
    have h : (mode = 1 ∨ mode = 2) ∧ side = 0 ∨ mode = 3 ∧ side < 2 := by omega
    simp only [stream]
    with_reducible exact EndCodes.skip_fits h
  | stop =>
    change mode = 3 at can
    subst mode
    exact EndCodes.stop_fits (by omega)
  | run b =>
    obtain ⟨a, positive, bound⟩ := can
    exact Events.run_fits (.inl a) positive bound

theorem progress {scan mode c op} (can : allowed scan mode (Cursor.k c) op) :
    0 < (move scan c op).ends ∨ c.k < (move scan c op).k := by
  cases op with
  | level z v =>
    right
    simp only [move, Cursor.put]
    omega
  | skip => right; simp [move]
  | stop => left; exact Nat.zero_lt_one
  | run b => exact .inl can.2.1

theorem read {s : HeaderNames.Scan} {scan side c op file}
    (ok : modeOK scan s.mode side) (can : allowed scan s.mode (Cursor.k c) op)
    (haveIt : ready s (stream s.mode side op))
    (feed : Feeds .jpeg file c.bit (s.stream (stream s.mode side op))) :
    scan.firstAc (book s (2 + side)) file c = .ok (advance s scan side c op) := by
  unfold modeOK at ok
  have component : side < 2 := by omega
  cases op with
  | level z v =>
    obtain ⟨_, nonzero, bound, width, place⟩ := can
    exact firstAc scan c haveIt component nonzero bound width place feed
  | skip =>
    have step : stream s.mode side .skip = EndCodes.skip s.mode side := by simp only [stream]
    rw [step] at haveIt feed
    rw [advance, move, step]
    exact EndCodes.firstSkip scan c haveIt component can feed
  | stop => exact EndCodes.firstStop scan c haveIt component feed
  | run b =>
    obtain ⟨mode, positive, bound⟩ := can
    obtain ⟨_, rfl, progressive⟩ := ok.resolve_right (by omega)
    have step : stream s.mode 0 (.run b) = Events.run s.mode b := by simp only [stream]
    rw [step] at haveIt feed
    rw [advance, move, step]
    exact (EndCodes.run scan c progressive positive bound haveIt feed).1
/-- info: 'Kotsubu.Spec.Jpeg.BandStep.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fits

/-- info: 'Kotsubu.Spec.Jpeg.BandStep.progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms progress

/-- info: 'Kotsubu.Spec.Jpeg.BandStep.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.BandStep
