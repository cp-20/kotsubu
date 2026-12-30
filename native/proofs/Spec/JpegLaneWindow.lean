import Spec.JpegPhotoScan

/-! # Decoding the same block in two different lane buffers

A lane starts at a trial bit in a window of bytes of the scan. It does
not have to start on an MCU boundary, or even at the beginning of a real
block. No agreement is required beyond the bytes in that window. If a
complete block fits, any other window for the same bit and part gives
the same coefficients and end. This is what licenses a splice. A second
result relates the accepted block to the program for the ordinary walk.
-/

namespace Kotsubu.Spec.Jpeg.WalkFollowed.Parallel

open Places (Alike bitAt after behind after_bit)
open Broken (Both Scanned)

/-- The buffer in increasing order of file bits, after unstuffing.
    Earlier turns have already dropped the first skipped data bytes.
    Bytes beyond used can be arbitrary, including stale lookahead. -/
structure Window where
  data : File
  skipped : Nat
  used : Nat

/-- The observation available from the forward byte program, for each
    of the bytes kept in this window. The observation may be taken after
    the reader has crossed one or more restart markers. -/
def Window.Loaded (b : Window) (f : File) (input : Nat → Nat) (first : Nat) : Prop :=
  ∀ i, i < b.used → ∃ (a : ScanFollowed.Any) (t : ScanFollowed.State) (m : Nat),
    a.scanByte = b.skipped + i ∧ a.mark = m ∧ b.skipped + i < 2 ^ 31 ∧ m < 2 ^ 31 ∧
    ScanSame.Reaches f input a first t ∧ b.skipped + i < t.saidScan.passed ∧
    byte b.data i = .ok t.saidScan.value.toNat

variable {o : Order} {f : File} {first : Nat} {input : Nat → Nat} {bytes : ScanFollowed.Any}
  {b : Window} {component : Nat → Nat} {any : Any} {w : State}

theorem Window.alike (scanned : Scanned o f input bytes first) (loaded : b.Loaded f input first) :
    Alike b.data (stream o.segments) (8 * b.skipped) (8 * b.used) := by
  intro i lt
  obtain ⟨a, t, m, k, marker, small, few, steps, passed, here⟩ := loaded (i / 8) (by omega)
  obtain ⟨stop, most, read⟩ := scanned.coded
  have seen := ScanSame.says_right scanned.reads k marker small few scanned.small scanned.inside read steps
  obtain ⟨inside, eq⟩ := seen.2.1 passed
  have inFile := stream_lookup (List.getElem?_eq_some_iff.mpr ⟨inside, eq.symm⟩)
  have quo : (i + 8 * b.skipped) / 8 = b.skipped + i / 8 := by omega
  have rem : (i + 8 * b.skipped) % 8 = i % 8 := by omega
  unfold bitAt highBit
  rw [quo, rem, here, inFile]

/-- A trial only needs its own bytes, its start and the part in the MCU.
    The difference of first coefficients is read with predictor zero. -/
structure Trial where
  window : Window
  start : Nat
  part : Nat

def Trial.beginBit (a : Trial) : Nat := a.start + 8 * a.window.skipped

def Trial.square (a : Trial) (o : Order) (i : Nat) : Places.State :=
  after o.scan.parts[i]!.dc o.scan.parts[i]!.ac a.window.data 0 a.start 63

def Trial.endBit (a : Trial) (o : Order) (i : Nat) : Nat :=
  (a.square o i).bit + 8 * a.window.skipped

/-- The deciding tests for a complete entry. In particular, a guessed
    code that ran out of real data is never sufficient. -/
structure Complete (o : Order) (a : Trial) (i : Nat) : Prop where
  kind : o.kinds[a.part]? = some i
  bits : Alike a.window.data (stream o.segments) (8 * a.window.skipped) (8 * a.window.used)
  finished : (a.square o i).status = .complete
  inside : (a.square o i).bit ≤ 8 * a.window.used

variable {a c : Trial} {i j : Nat}

/-- In particular the window is enough even if arbitrary unrelated
    bytes follow the last whole block and the other reader looks ahead. -/
theorem Complete.stream_square (h : Complete o a i) :
    after o.scan.parts[i]!.dc o.scan.parts[i]!.ac (stream o.segments) 0 a.beginBit 63 =
      (a.square o i).shift (8 * a.window.skipped) :=
  by
    unfold Trial.beginBit Trial.square
    have eq := behind o.scan.parts[i]!.dc o.scan.parts[i]!.ac h.bits 0 a.start 63 h.finished h.inside
    with_reducible exact eq

/-- Same bit and part at a meeting imply the same DC difference, all
    AC levels, and the next bit, without any assumption on the previous
    predictors. The two buffers may begin and end at different bytes. -/
theorem meet (left : Complete o a i) (right : Complete o c j) (part : a.part = c.part)
    (place : a.beginBit = c.beginBit) :
    i = j ∧ a.endBit o i = c.endBit o j ∧ ∀ k, (a.square o i).levels k = (c.square o j).levels k := by
  have kind := left.kind
  rw [part] at kind
  have same := Option.some.inj (kind.symm.trans right.kind)
  subst j
  have firstSquare := left.stream_square
  rw [place, right.stream_square] at firstSquare
  have ends := congrArg Places.State.bit firstSquare
  have values := congrArg Places.State.levels firstSquare
  simp only [Places.State.shift] at ends values
  unfold Trial.endBit
  refine ⟨rfl, ends.symm, ?_⟩
  intro k
  with_reducible exact congrFun values.symm k

/-- The next state of the ordered walk using the difference read by the
    lane and the absolute end bit from its list. -/
def Trial.take (a : Trial) (o : Order) (component : Nat → Nat) (any : Any) (w : State) (i : Nat) : State :=
  jpegSaysNext any w o.kinds.length (component i) (a.endBit o i % 2 ^ 64) ((a.square o i).levels 0)

theorem Complete.same_step (h : Complete o a i) (start : w.saidWalk.bit = a.beginBit) :
    a.take o component any w i = followed o component any w (stream o.segments) w.saidWalk.bit i := by
  have grows : a.start ≤ (a.square o i).bit := after_bit _ _ _ _ _ _
  have le : w.saidWalk.bit ≤ a.endBit o i := by
    rw [start]
    exact Nat.add_le_add_right grows _
  unfold followed
  rw [start, h.stream_square]
  have eq : a.beginBit + (a.endBit o i - a.beginBit) = a.endBit o i := by rw [start] at le; omega
  unfold Trial.endBit at eq
  simp only [Places.State.shift, h.finished, ↓reduceIte, Trial.take, Trial.endBit]
  rw [eq]

/-- A splice can take the first coefficients of the first piece and
    the changes of the second one. Subtraction of adjacent sums cancels
    the offset even when any of the stored 16-bit values wrap. -/
def adjust (x src dst : Int) : Int := (x + (dst - src)) % 2 ^ 16

theorem seam_difference (a b start other : Int) :
    (adjust b other start - adjust a other start) % 2 ^ 16 = (b - a) % 2 ^ 16 ∧
    adjust other other start = start % 2 ^ 16 := by
  unfold adjust
  omega

theorem low_sum {a b da db : Int} (sum : a % 2 ^ 16 = b % 2 ^ 16)
    (change : da % 2 ^ 16 = db % 2 ^ 16) :
    ((a + da) % 2 ^ 32) % 2 ^ 16 = (b + db) % 2 ^ 16 := by omega

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.meet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms meet
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Complete.same_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Complete.same_step

end Kotsubu.Spec.Jpeg.WalkFollowed.Parallel
