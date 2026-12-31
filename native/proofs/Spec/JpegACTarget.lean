import Spec.JpegACSource
import Spec.JpegACRun

/-! # A signed array after a refinement scan

The instructions are a function of the target values and the
scan limits. The previous values are the same coefficients at
twice the step. There are no premises about intermediate paths
or the number of zeros, signs and corrections in the square. -/

namespace Kotsubu.Spec.Jpeg.ACTarget
open ACSource ACChoose LaterBand

def band (scan : Scan) :=
  scan.first ≤ scan.last ∧ scan.last < 64 ∧ 1 + scan.low ≤ scan.bits + 2

def layout (scan : Scan) (q : Nat → Int) (blocks : Nat) :=
  program scan (cells scan q) blocks

def inputs (mode : Nat) (scan : Scan) (q : Nat → Int) (blocks : Nat) :=
  words mode (layout scan q blocks)

def expected (s : HeaderNames.Scan) (scan : Scan) (q : Nat → Int) (blocks bit : Nat) : Cursor :=
  ⟨bit + (s.stream (inputs s.mode scan q blocks)).length, ACRun.pending blocks (layout scan q blocks),
    scan.last + 1, array scan q scan.low⟩

theorem valid (s : HeaderNames.Scan) {scan blocks} (q : Nat → Int) (bit : Nat)
    (order : band scan) (count : 0 < blocks ∧ blocks ≤ 32767) :
    allowed s scan (initial scan q bit) (layout scan q blocks) ∧
      ACState.Through scan.low (cells scan q) (result s scan (initial scan q bit) (layout scan q blocks)) :=
  ACLayout.followsPlan s (legal scan q) (ACSource.start scan q bit) order.2.1 order.2.2
    (complete order.1 count)

theorem fits {s : HeaderNames.Scan} {scan blocks} (q : Nat → Int)
    (mode : s.mode = 2) (order : band scan) (count : 0 < blocks ∧ blocks ≤ 32767) :
    Events.fits s.mode (inputs s.mode scan q blocks) :=
  encoded (valid s q 0 order count).1 mode

theorem restored (s : HeaderNames.Scan) {scan blocks} (q : Nat → Int) (bit : Nat)
    (order : band scan) (count : 0 < blocks ∧ blocks ≤ 32767) :
    result s scan (initial scan q bit) (layout scan q blocks) = expected s scan q blocks bit := by
  obtain ⟨ok, held⟩ := valid s q bit order count
  have plan : ACRun.specified blocks (layout scan q blocks) := ACRun.selected _ _ _ _ _ _
  obtain ⟨run, pos, used⟩ := ACRun.square plan ok rfl
  have levels := finished held pos
  unfold expected
  change (result s scan (initial scan q bit) (layout scan q blocks)).bit =
    bit + (s.stream (inputs s.mode scan q blocks)).length at used
  rw [← used, ← run, ← pos, ← levels]

theorem last {s : HeaderNames.Scan} {scan : Scan} {q blocks bit} (low : scan.low = 0) :
    (expected s scan q blocks bit).levels = Dense.array q := by
  simp only [expected, low, full]

/-- info: 'Kotsubu.Spec.Jpeg.ACTarget.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid

/-- info: 'Kotsubu.Spec.Jpeg.ACTarget.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fits

/-- info: 'Kotsubu.Spec.Jpeg.ACTarget.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms restored

/-- info: 'Kotsubu.Spec.Jpeg.ACTarget.last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms last

end Kotsubu.Spec.Jpeg.ACTarget
