import Spec.JpegLaneList

/-! # When a JPEG lane has enough bytes

A window is a suffix of the input that was read. Its lookahead can be
different from what follows those bytes in the file. Transfer a successful
ordinary block into that window, in the opposite direction to the use of
a complete lane. This removes the test on the status of the speculative
decoder when the serial block fits. -/

namespace Kotsubu.Spec.Jpeg.WalkFollowed.Parallel

open TablesSame
open Broken (Scanned)
open Places (after bitAt bitsAt Alike)

namespace Listed

private theorem suffix_byte (f : File) (skip i : Nat) :
    byte (f.extract skip f.size) i = byte f (skip + i) := by
  by_cases inside : skip + i < f.size
  · have lt : i < (f.extract skip f.size).size := by rw [ByteArray.size_extract]; omega
    rw [byte, dite_eq_left lt, ByteArray.getElem_extract, byte, dite_eq_left inside]
  · have no : ¬i < (f.extract skip f.size).size := by rw [ByteArray.size_extract]; omega
    rw [byte, dite_eq_right no, byte, dite_eq_right inside]

/-- The identity also applies to lookahead beyond the end of the file. -/
theorem suffix_bit (f : File) (skip i : Nat) :
    bitAt (f.extract skip f.size) i = bitAt f (i + 8 * skip) := by
  unfold bitAt highBit
  rw [suffix_byte, show (i + 8 * skip) / 8 = skip + i / 8 by omega,
    show (i + 8 * skip) % 8 = i % 8 by omega]

private theorem moved (dc ac : Code) {f g : File} {d : Nat}
    (stream : ∀ i, bitAt g i = bitAt f (i + d)) (start n : Nat) :
    after dc ac f 0 (start + d) n = (after dc ac g 0 start n).shift d := by
  have bits : ∀ i k, bitsAt f (i + d) k = bitsAt g i k := by
    intro i k
    exact (Places.bitsAt_alike (data := g) (other := f) (d := d) (stop := i + k)
      (fun x _ => stream x) i k (by omega)).symm
  have plus : ∀ a b, a + d + b = a + b + d := fun _ _ => by omega
  have one : ∀ s : Places.State, Places.step ac f (s.shift d) = (Places.step ac g s).shift d := by
    intro s
    simp only [Places.step, Places.State.shift, plus, bits]
    split
    · rfl
    split
    · rfl
    split
    · rfl
    split <;> rfl
  induction n with
  | zero => simp only [after, Places.begin, Places.State.shift, plus, bits]
  | succ n ih => rw [after, ih, one, after]

/-- The last bit is a bound on the part of the window used by the block.
    No bound on how far a lookup reads ahead is needed. -/
theorem covered (dc ac : Code) {b : Window} {source : File} {start : Nat} (n : Nat)
    (same : Alike b.data source (8 * b.skipped) (8 * b.used))
    (finished : (after dc ac source 0 (start + 8 * b.skipped) n).status = .complete)
    (room : (after dc ac source 0 (start + 8 * b.skipped) n).bit ≤ 8 * (b.skipped + b.used)) :
    (after dc ac b.data 0 start n).status = .complete ∧
    (after dc ac b.data 0 start n).bit ≤ 8 * b.used ∧
    after dc ac source 0 (start + 8 * b.skipped) n =
      (after dc ac b.data 0 start n).shift (8 * b.skipped) := by
  let tail := source.extract b.skipped source.size
  have fromFile : Alike tail b.data 0 (8 * b.used) := by
    intro i lt
    exact (suffix_bit source b.skipped i).trans (same i lt).symm
  have beyond := moved dc ac (suffix_bit source b.skipped) start n
  rw [beyond] at finished room ⊢
  have good : (after dc ac tail 0 start n).status = .complete := finished
  have inside : (after dc ac tail 0 start n).bit ≤ 8 * b.used := by
    change (after dc ac tail 0 start n).bit + 8 * b.skipped ≤ _ at room
    omega
  have eq := Places.behind dc ac fromFile 0 start n good inside
  have read : after dc ac b.data 0 start n = after dc ac tail 0 start n := by
    simpa only [Nat.add_zero, Places.State.shift] using eq
  rw [read]
  exact ⟨good, inside, rfl⟩

/-- The 16 bits of the longest code, and at most 11 or 10 payload bits. -/
private theorem step_bound (ac : Code) (f : File) (s : Places.State) : (Places.step ac f s).bit ≤ s.bit + 26 := by
  have bound := Places.length_most ac (bitsAt f s.bit 16)
  unfold Places.step
  split
  · omega
  dsimp only
  split
  · dsimp only; omega
  split
  · dsimp only; omega
  split <;> dsimp only <;> omega

theorem worst (dc ac : Code) (f : File) (start n : Nat)
    (ok : (after dc ac f 0 start n).status ≠ .wrong) :
    (after dc ac f 0 start n).bit ≤ start + 27 + 26 * n := by
  induction n with
  | zero =>
    have bound := Places.length_most dc (bitsAt f start 16)
    simp only [after, Places.begin] at ok ⊢
    split at ok
    · exact False.elim (ok rfl)
    · omega
  | succ n ih =>
    rw [after] at ok ⊢
    have before : (after dc ac f 0 start n).status ≠ .wrong := by
      intro bad
      rw [Places.step_wrong ac f _ bad] at ok
      exact ok bad
    have prev := ih before
    have step := step_bound ac f (after dc ac f 0 start n)
    omega

variable {o : Order} {f : File} {input component : Nat → Nat} {first count : Nat}
  {seg : Segment} {final : Array Squares} {any : Any} {buf : ScanFollowed.Any}
  {j i : Nat} {t : ScanFollowed.State} {w : State} {d : ListData} {b : Block}

/-- The reference block at the actual list position, before any test
    on the status of the lane. -/
def ordinary (o : Order) (d : ListData) (i kind : Nat) : Places.State :=
  after o.scan.parts[kind]!.dc o.scan.parts[kind]!.ac (stream o.segments) 0 (d.bit i) 63

theorem Observation.ordinary_ok (given : Observation o d i b)
    (order : OrderedScan f first count seg o final) (numbers : Numbers o component)
    (scan : Scanned o f input buf (firstData f first count))
    (path : Path o component any f input buf (firstData f first count) j t w)
    (start : w.saidWalk.bit = d.bit i) (part : w.saidWalk.part = b.trial.part)
    (column : w.saidWalk.x < o.across) (row : w.saidWalk.y < o.down)
    (left : o.interval = 0 ∨ w.saidWalk.done < o.interval) :
    (ordinary o d i b.kind).status = .complete := by
  have prior := path.ordered order numbers scan
  obtain ⟨_, _, _, stand, _⟩ := reaches_right order.right numbers (Broken.both_right order.right numbers scan prior).1
  obtain ⟨_, _, _, _, _, _, next⟩ :=
    order.square numbers scan prior stand.segment (stream_alike stand.segment)
      (start := d.bit i) (by rw [start]) part given.part column row left
  obtain ⟨_, _, _, _, reached⟩ := reaches_right order.right numbers (Broken.both_right order.right numbers scan next).1
  have live := reached.going
  by_cases bad : (ordinary o d i b.kind).status = .complete
  · exact bad
  unfold ordinary at bad
  simp only [followed, bad, ite_false] at live
  exact False.elim ((by decide : (1 : Int) ≠ 0) live)

/-- A long enough suffix need not know in advance where the block ends.
    Near the edge only the bits of the actual serial block are needed. -/
def Enough (o : Order) (d : ListData) (i kind : Nat) : Prop :=
  bitOf d.wide (d.word i) + 1665 ≤ 8 * d.window.used ∨
    (ordinary o d i kind).bit ≤ 8 * (d.window.skipped + d.window.used)

/-- The forward scan can have reached a restart or the end already.
    In that case a single bound covers all the remaining blocks of this
    segment, independently of their sizes. -/
def Buffered (o : Order) (d : ListData) (j i kind : Nat) : Prop :=
  Enough o d i kind ∨ o.base (j + 1) ≤ 8 * (d.window.skipped + d.window.used)

theorem at_marker {pos : Nat} (scan : Scanned o f input buf pos)
    (seen : ScanSame.Reaches f input buf pos t) (marker : t.saidScan.status = 1)
    (which : t.saidScan.marks = j) (suffix : t.saidScan.passed ≤ d.window.skipped + d.window.used) :
    ∀ k kind, Buffered o d j k kind := by
  intro k kind
  right
  rw [← Broken.marker_base scan seen marker which]
  exact Nat.mul_le_mul_left 8 suffix

theorem at_end {pos : Nat} (scan : Scanned o f input buf pos)
    (seen : ScanSame.Reaches f input buf pos t) (over : (ScanSame.scanOf t.saidScan).status = .over)
    (suffix : t.saidScan.passed = d.window.skipped + d.window.used) :
    ∀ segIndex k kind, Buffered o d segIndex k kind := by
  obtain ⟨_, _, _, followed⟩ := Broken.scan_follows scan seen
  have all : t.saidScan.passed = (ScanPlaces.bytes o.segments).length := (followed.over over).1
  intro segIndex k kind
  right
  apply Nat.le_trans (base_most o (segIndex + 1))
  rw [Broken.base_bytes, List.take_length, ← all, suffix]
  exact Nat.le_refl _

/-- At the bit reached by the serial walk the actual end of a valid
    block is at or before the next restart, including the last segment.
    Use the position after the square, before rounding to a byte. -/
theorem Observation.stops (given : Observation o d i b)
    (order : OrderedScan f first count seg o final) (numbers : Numbers o component)
    (scan : Scanned o f input buf (firstData f first count))
    (path : Path o component any f input buf (firstData f first count) j t w)
    (fit : d.window.skipped + d.window.used < 2 ^ 31)
    (start : w.saidWalk.bit = d.bit i) (part : w.saidWalk.part = b.trial.part)
    (column : w.saidWalk.x < o.across) (row : w.saidWalk.y < o.down)
    (left : o.interval = 0 ∨ w.saidWalk.done < o.interval)
    (ok : (ordinary o d i b.kind).status = .complete) :
    (ordinary o d i b.kind).bit ≤ o.base (j + 1) := by
  have walk := (Broken.both_right order.right numbers scan (path.ordered order numbers scan)).1
  obtain ⟨_, _, _, stand, here⟩ := reaches_right order.right numbers walk
  obtain ⟨_, _, next, there, _⟩ := square_right order.right numbers (any := any)
    stand here (stream_alike stand.segment) (start := d.bit i) (by rw [start]) part given.part column row left
  have bound := stand_bit order.right _ _ _ (Nat.add_sub_cancel' next.length) next
  have small : d.bit i < 2 ^ 36 := by
    unfold ListData.bit bitOf
    omega
  have good : (ordinary o d i b.kind).status ≠ .wrong := by rw [ok]; decide
  have low : d.bit i ≤ (ordinary o d i b.kind).bit := Places.after_bit _ _ _ _ _ _
  have high : (ordinary o d i b.kind).bit ≤ d.bit i + 27 + 26 * 63 := worst _ _ _ _ _ good
  have exactBit : (w.saidWalk.bit + ((ordinary o d i b.kind).bit - d.bit i)) % 2 ^ 64 =
      (ordinary o d i b.kind).bit := by omega
  have live : (w.saidWalk.status == 1) = false := by rw [here.going]; rfl
  have reached := there.bit
  rw [base_next stand.segment]
  unfold ordinary at ok exactBit ⊢
  simp only [followed, ok, ite_true, jpegSaysNext, live, Bool.false_eq_true, ite_false, exactBit] at reached
  split at reached <;> dsimp only at reached <;> omega

theorem Observation.checked (given : Observation o d i b)
    (same : Alike d.window.data (stream o.segments) (8 * d.window.skipped) (8 * d.window.used))
    (ok : (ordinary o d i b.kind).status = .complete) (enough : Enough o d i b.kind) :
    (d.read i b.trial.part).status = .complete ∧
      (d.read i b.trial.part).bit ≤ 8 * d.window.used ∧
      ordinary o d i b.kind = (d.read i b.trial.part).shift (8 * d.window.skipped) := by
  have room : (ordinary o d i b.kind).bit ≤ 8 * (d.window.skipped + d.window.used) := by
    rcases enough with margin | last
    · have ok' : (ordinary o d i b.kind).status ≠ .wrong := by rw [ok]; decide
      unfold ordinary at ok' ⊢
      have most := worst _ _ _ _ _ ok'
      unfold ListData.bit at most ⊢
      omega
    · exact last
  unfold ListData.read
  rw [given.dc, given.ac]
  exact covered _ _ (b := d.window) (start := bitOf d.wide (d.word i)) 63 same ok room

theorem Observation.item (given : Observation o d i b)
    (same : Alike d.window.data (stream o.segments) (8 * d.window.skipped) (8 * d.window.used))
    (ok : (ordinary o d i b.kind).status = .complete) (enough : Enough o d i b.kind) :
    Item o d i b := by
  obtain ⟨complete, inside, _⟩ := given.checked same ok enough
  have good : (d.read i b.trial.part).status ≠ .wrong := by rw [complete]; decide
  refine ⟨given, good, ?_⟩
  obtain ⟨_, _, _, atEnd, report⟩ := given.marks
  rcases report with ⟨_, _, last⟩ | bad | past
  · rw [position atEnd last]
    exact inside
  · exact False.elim (good bad)
  · omega

/-- At the serial position, a wrong result requires a lookup beyond
    the real bytes in the window. In particular this cannot happen with
    1665 bits left, even for the longest possible baseline block. -/
theorem Observation.failure (given : Observation o d i b)
    (order : OrderedScan f first count seg o final) (numbers : Numbers o component)
    (scan : Scanned o f input buf (firstData f first count))
    (path : Path o component any f input buf (firstData f first count) j t w)
    (load : d.window.Loaded f input (firstData f first count))
    (start : w.saidWalk.bit = d.bit i) (part : w.saidWalk.part = b.trial.part)
    (column : w.saidWalk.x < o.across) (row : w.saidWalk.y < o.down)
    (left : o.interval = 0 ∨ w.saidWalk.done < o.interval)
    (failed : (d.read i b.trial.part).status = .wrong) :
    8 * d.window.used < bitOf d.wide (d.word i) + 1665 ∧
    8 * (d.window.skipped + d.window.used) < (ordinary o d i b.kind).bit := by
  have ok := given.ordinary_ok order numbers scan path start part column row left
  have short : ¬Enough o d i b.kind := fun enough => (given.item (Window.alike scan load) ok enough).valid failed
  unfold Enough at short
  exact ⟨Nat.lt_of_not_ge (fun le => short (.inl le)), Nat.lt_of_not_ge (fun le => short (.inr le))⟩

/-- A piece can begin in the middle of an MCU and finish at any later
    MCU boundary. Its records need no hypothesis about the status of
    the local decoder, nor one about the position in the next number. -/
theorem verified {p : Point} {bs : List Block} {x y done : Int} {n : Nat}
    (order : OrderedScan f first count seg o final) (numbers : Numbers o component)
    (scan : Scanned o f input buf (firstData f first count))
    (load : d.window.Loaded f input (firstData f first count))
    (fit : d.window.skipped + d.window.used < 2 ^ 31)
    (bit : p.bit = d.bit i) (part : p.part < o.kinds.length)
    (size : p.units * o.kinds.length + p.part + bs.length = n * o.kinds.length)
    (items : ∀ k b, bs[k]? = some b → Observation o d (i + k) b ∧
      b.trial.part = (p.part + k) % o.kinds.length ∧ Buffered o d j (i + k) b.kind)
    (room : x + n ≤ o.across) (line : y < o.down) (left : o.interval = 0 ∨ done + n ≤ o.interval)
    (here : p.Here x y done w) (path : Path o component any f input buf (firstData f first count) j t w) :
    ∃ q, Chain o f input (firstData f first count) p bs q ∧
      q.bit = d.bit (i + bs.length) ∧ q.part = 0 ∧ q.units = n := by
  induction bs generalizing i p w with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at size
    have zero := congrArg (· % o.kinds.length) size
    rw [Nat.mul_comm p.units _, Nat.mul_add_mod, Nat.mod_eq_of_lt part, Nat.mul_mod_left] at zero
    rw [zero, Nat.add_zero] at size
    exact ⟨p, .empty _, bit, zero, Nat.eq_of_mul_eq_mul_right order.right.blocks size⟩
  | cons b bs ih =>
    obtain ⟨given, current, enough⟩ := items 0 b (by simp)
    rw [Nat.add_zero, Nat.mod_eq_of_lt part] at current
    have before : p.units < n := by
      apply Nat.lt_of_not_ge
      intro le
      have := Nat.mul_le_mul_right o.kinds.length le
      rw [List.length_cons] at size
      omega
    have column : w.saidWalk.x < o.across := by rw [here.column]; omega
    have row : w.saidWalk.y < o.down := by rw [here.row]; exact line
    have remain : o.interval = 0 ∨ w.saidWalk.done < o.interval := by rw [here.left]; omega
    have ok := given.ordinary_ok order numbers scan path (here.bit.trans bit)
      (here.part.trans (congrArg Int.ofNat current.symm)) column row remain
    have covered : Enough o d i b.kind := by
      rcases enough with ready | segment
      · exact ready
      have stopped : (ordinary o d i b.kind).bit ≤ o.base (j + 1) :=
        given.stops order numbers scan path fit (here.bit.trans bit)
          (here.part.trans (congrArg Int.ofNat current.symm)) column row remain ok
      exact .inr (Nat.le_trans stopped segment)
    obtain ⟨entry, next⟩ := (given.item (Window.alike scan load) ok covered).ready load fit bit current.symm
    have take : Accepted o f input (firstData f first count) w b.trial b.kind :=
      ⟨entry.loaded, here.bit.trans entry.start, here.part.trans (congrArg Int.ofNat entry.part),
       entry.kind, column, row, remain, entry.finished, entry.inside⟩
    have following : (b.after o p).part = (p.part + 1) % o.kinds.length ∧
        (b.after o p).part < o.kinds.length := by
      unfold Block.after Point.next
      split
      · rw [Nat.mod_eq_of_lt (by assumption : p.part + 1 < o.kinds.length)]
        exact ⟨rfl, by assumption⟩
      · rw [show p.part + 1 = o.kinds.length by omega, Nat.mod_self]
        exact ⟨rfl, by dsimp; omega⟩
    have rest : (b.after o p).units * o.kinds.length + (b.after o p).part + bs.length = n * o.kinds.length := by
      have step := (Chain.step entry (.empty _)).length
      simp only [List.length_cons, List.length_nil] at step size
      omega
    have later : ∀ k c, bs[k]? = some c → Observation o d (i + 1 + k) c ∧
        c.trial.part = ((b.after o p).part + k) % o.kinds.length ∧ Buffered o d j (i + 1 + k) c.kind := by
      intro k c found
      rw [show i + 1 + k = i + (k + 1) by omega, following.1, Nat.mod_add_mod,
        show p.part + 1 + k = p.part + (k + 1) by omega]
      exact items (k + 1) c found
    obtain ⟨q, tail, last, boundary, count⟩ := ih next following.2 rest later (entry.move here) (.lane path take)
    refine ⟨q, .step entry tail, ?_, boundary, count⟩
    rw [last, List.length_cons, show i + 1 + bs.length = i + (bs.length + 1) by omega]

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Listed.at_marker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms at_marker
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Listed.at_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms at_end
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Listed.Observation.stops' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Observation.stops
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Listed.covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms covered
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Listed.worst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms worst
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Listed.Observation.failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Observation.failure
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Listed.verified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms verified

end Listed
end Kotsubu.Spec.Jpeg.WalkFollowed.Parallel
