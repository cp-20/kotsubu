import Spec.JpegRectangles

/-! # The bits at a sequential block or a restart

The byte program collects the entropy data, removing stuffing, fill bytes
and markers. The block program counts bits in this one string. At a restart,
discard the padding, and start each DC predictor at zero. -/

namespace Kotsubu.Spec.Jpeg.WalkFollowed

open ScanPlaces (bytes at0 byte_at)
open Broken (Scanned Both)
open Places (bitAt Alike)
open TablesSame (OrderedScan firstData Selected octet)

/-- The file seen by a decoder that continues to read across blocks. -/
def stream (chunks : List File) : File := ⟨(chunks.flatMap (·.data.toList)).toArray⟩

private theorem stream_bytes (chunks : List File) :
    bytes [stream chunks] = bytes chunks := by
  simp only [ScanPlaces.bytes_one, stream]
  induction chunks with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, List.map_append, ih]
    rfl

private theorem get_byte {f : File} {k : Nat} (inside : k < f.size) :
    (bytes [f])[k]? = some (at0 f k) := by
  have h : k < f.data.toList.length := by rw [Array.length_toList]; exact inside
  rw [ScanPlaces.bytes_one, List.getElem?_map, List.getElem?_eq_getElem h]
  simp [at0, inside]
  rfl

theorem stream_at {o : Order} {j : Nat} {chunk : File} (part : o.segments[j]? = some chunk)
    {k : Nat} (inside : k < chunk.size) :
    (bytes o.segments)[(bytes (o.segments.take j)).length + k]? = some (at0 chunk k) := by
  have split : o.segments = o.segments.take j ++ ([chunk] ++ o.segments.drop (j + 1)) := by
    rw [← List.append_assoc, ← show o.segments.take (j + 1) = o.segments.take j ++ [chunk] by
      rw [List.take_add_one, part]; rfl, List.take_append_drop]
  have enough : k < (bytes [chunk]).length := by simpa [Broken.bytes_length] using inside
  have allBytes := congrArg bytes split
  rw [allBytes]
  rw [ScanPlaces.bytes_append, ScanPlaces.bytes_append, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left, List.getElem?_append_left enough, get_byte inside]

theorem stream_lookup {chunks : List File} {k b : Nat}
    (found : (bytes chunks)[k]? = some b) : byte (stream chunks) k = .ok b := by
  rw [← stream_bytes chunks] at found
  obtain ⟨inside, -⟩ := List.getElem?_eq_some_iff.mp found
  have lt : k < (stream chunks).size := by simpa [Broken.bytes_length] using inside
  have eq := Option.some.inj ((get_byte lt).symm.trans found)
  rw [← eq, byte_at (stream chunks) lt]

/-- These are exactly the bits supplied by the byte program, including
    in the last partial byte of a segment. -/
theorem stream_alike {o : Order} {j : Nat} {chunk : File} (part : o.segments[j]? = some chunk) :
    Alike chunk (stream o.segments) (o.base j) (8 * chunk.size) := by
  intro i small
  have inside : i / 8 < chunk.size := by omega
  have atStream := stream_lookup (stream_at part inside)
  rw [Broken.base_bytes]
  have quo : (i + 8 * (bytes (o.segments.take j)).length) / 8 = (bytes (o.segments.take j)).length + i / 8 := by omega
  have rem : (i + 8 * (bytes (o.segments.take j)).length) % 8 = i % 8 := by omega
  unfold bitAt highBit
  rw [quo, rem, byte_at chunk inside, atStream]

section
variable {f : File} {first count : Nat} {seg : Segment} {o : Order} {final : Array Squares}
    {component : Nat → Nat} {any : Any} {data : Nat → Nat} {buf : ScanFollowed.Any}
    {j k m : Nat} {t : ScanFollowed.State} {w : State}

/-- For an arbitrary observed byte, show its actual value in the virtual
    stream used by stream_alike. This applies even before the scan ends. -/
theorem passed_byte (order : OrderedScan f first count seg o final)
    (numbers : Numbers o component) (scanned : Scanned o f data buf (firstData f first count))
    (path : Both o component any f data buf (firstData f first count) j t w)
    (which : buf.scanByte = k) (small : k < 2 ^ 31) (passed : k < t.saidScan.passed) :
    byte (stream o.segments) k = .ok t.saidScan.value.toNat := by
  obtain ⟨-, scan, -⟩ := Broken.both_right order.right numbers scanned path
  obtain ⟨m, mark, few⟩ := scanned.mark
  obtain ⟨stop, read⟩ := order.bytes
  have seen := ScanSame.says_right scanned.reads which mark small few order.small order.inside read scan
  obtain ⟨inside, eq⟩ := seen.2.1 passed
  exact stream_lookup (List.getElem?_eq_some_iff.mpr ⟨inside, eq.symm⟩)

/-- Advancing past a real restart marker preserves the position in the image.
    No bit from the preceding segment contributes to the next DC predictor. -/
theorem restart_at_boundary (order : OrderedScan f first count seg o final)
    (numbers : Numbers o component) (scanned : Scanned o f data buf (firstData f first count))
    (path : Both o component any f data buf (firstData f first count) j t w)
    (reached : t.saidScan.status = 1) (room : t.saidScan.at < f.size)
    (part : w.saidWalk.part = 0) (done : w.saidWalk.done = o.interval) (some : 0 < o.interval)
    (more : w.saidWalk.y * o.across + w.saidWalk.x < o.across * o.down) :
    let next := ScanFollowed.jpegSaysSegment buf t data f.size
    let after := jpegSaysRestart any w o.interval (8 * next.saidScan.passed % 2 ^ 64)
    Both o component any f data buf (firstData f first count) (j + 1) next after ∧
    j + 1 < o.segments.length ∧ next.saidScan.marks = j + 1 ∧
    after.saidWalk.bit = o.base (j + 1) ∧ after.saidWalk.bit = 8 * next.saidScan.first ∧
    after.saidWalk.bit = 8 * ((w.saidWalk.bit + 7) / 8) ∧
    after.saidWalk.done = 0 ∧ after.saidWalk.part = 0 ∧
    after.saidWalk.x = w.saidWalk.x ∧ after.saidWalk.y = w.saidWalk.y ∧
    ∀ i, i < 4 → after.saidWalk.sum i = 0 := by
  let next := ScanFollowed.jpegSaysSegment buf t data f.size
  have path' := Both.restart path reached room part done some more
  obtain ⟨walk, scan, marks⟩ := Broken.both_right order.right numbers scanned path
  obtain ⟨walk', scan', marks'⟩ := Broken.both_right order.right numbers scanned path'
  obtain ⟨_, _, _, stand, -⟩ := reaches_right order.right numbers walk'
  obtain ⟨l, chunk, m, old, here⟩ := reaches_right order.right numbers walk
  have endOfChunk := (Broken.at_interval order.right old here part done some).1
  rw [endOfChunk] at old
  have last := (stand_last order.right old).1
  have padded : o.base (j + 1) = 8 * ((w.saidWalk.bit + 7) / 8) := by
    rw [base_next old.segment, here.bit, Broken.base_bytes o j]
    omega
  have nextSegment : j + 1 < o.segments.length := (List.getElem?_eq_some_iff.mp stand.segment).1
  have passed := (Broken.segment_marks scanned scan reached room marks nextSegment).2
  have boundary : 8 * next.saidScan.passed = o.base (j + 1) := by
    unfold next
    rw [passed, Broken.marker_base scanned scan reached marks]
  obtain ⟨_, _, _, follows⟩ := Broken.scan_follows scanned scan'
  have firstByte : next.saidScan.first = (bytes (o.segments.take (j + 1))).length := by
    have first := follows.first
    simp only [ScanSame.scanOf, marks'] at first
    exact first
  have size : o.base (j + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (base_most o _) order.right.small
  have ok := (Broken.never_broken order.right numbers scanned path).1
  refine ⟨path', nextSegment, marks', ?_⟩
  change (jpegSaysRestart any w o.interval (8 * next.saidScan.passed % 2 ^ 64)).saidWalk.bit = _ ∧ _
  unfold next at boundary firstByte
  simp only [next, jpegSaysRestart, ok, beq_iff_eq, Int.zero_ne_one, ↓reduceIte, boundary, Nat.mod_eq_of_lt size, part,
    firstByte, true_and, ← Broken.base_bytes, ← padded]
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> simp

/-- The postconditions of read_picture for an ordered input. The bit and byte
    programs may report errors, so none of the three clauses alone promises
    success or even a position. -/
structure Reported (o : Order) (t : ScanFollowed.State) (w : State) (result : Int) (pos : Nat) : Prop where
  error : result ≠ 0 → w.saidWalk.status = 1
  blocks : result = 0 → w.saidWalk.status ≠ 1 →
    w.saidWalk.part = 0 ∧ w.saidWalk.x = 0 ∧ w.saidWalk.y = o.down
  marker : result = 0 → t.saidScan.status ≠ 3 →
    t.saidScan.status = 1 ∧ t.saidScan.at = pos + 1

/-- A valid scan followed in order succeeds. The reader leaves its position
    at exactly the FF found by the independent marker search. -/
theorem picture_end {result : Int} {pos : Nat} (order : OrderedScan f first count seg o final)
    (numbers : Numbers o component) (scanned : Scanned o f data buf (firstData f first count))
    (path : Both o component any f data buf (firstData f first count) j t w)
    (report : Reported o t w result pos) :
    result = 0 ∧ j + 1 = o.segments.length ∧
    8 * ((w.saidWalk.bit + 7) / 8) = o.base o.segments.length ∧
    t.saidScan.passed = (bytes o.segments).length ∧ pos = TablesSame.seek f f.size (firstData f first count) := by
  obtain ⟨ok, alive, -⟩ := Broken.never_broken order.right numbers scanned path
  have right : w.saidWalk.status ≠ 1 := by omega
  have done : result = 0 := Decidable.byContradiction fun bad => right (report.error bad)
  obtain ⟨part, col, row⟩ := report.blocks done right
  obtain ⟨status, atMarker⟩ := report.marker done alive
  obtain ⟨last, bit, _, passed, ends⟩ := order.finished numbers scanned path part
    (by rw [col, row, Int.add_zero, Int.mul_comm]) status
  exact ⟨done, last, bit, passed, Nat.add_right_cancel (atMarker.symm.trans ends)⟩

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.picture_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms picture_end
end

/-- A sequential decoder at block k of an MCU consumes the DC and AC codes
    selected by the corresponding header bytes. Its predictor and levels are those
    of that component and that rectangle, also after a restart. -/
theorem block_levels {s : Jpeg.State} {frame : Frame} {f : File} {first count : Nat} {seg : Segment}
    {band : Band} {cs : List Channel} {ps : List Part} {component edge : Nat → Nat}
    {final : Array Squares} {any : Any} {bytes : ScanFollowed.Any} {data : Nat → Nat}
    {j k x y : Nat} {t : ScanFollowed.State} {w : State}
    (order : OrderedScan f first count seg (orderOf s frame band cs ps seg.coded) final)
    (h : PartNames frame seg.data ps) (began : Started s frame seg.data band cs ps)
    (chosen : ChosenComponents frame seg.data component)
    (edges : Edges frame (octet seg.data 0) component edge)
    (scanned : Scanned (orderOf s frame band cs ps seg.coded) f data bytes (firstData f first count))
    (path : Both (orderOf s frame band cs ps seg.coded) component any f data bytes (firstData f first count) j t w)
    (here : w.saidWalk.part = k) (inside : k < edge (octet seg.data 0))
    (col : w.saidWalk.x = x) (row : w.saidWalk.y = y)
    (column : x < (orderOf s frame band cs ps seg.coded).across) (line : y < (orderOf s frame band cs ps seg.coded).down)
    (left : s.interval = 0 ∨ w.saidWalk.done < s.interval) :
    let o := orderOf s frame band cs ps seg.coded
    ∃ i p, InBlock o edge x y k i p ∧
      let selector := octet seg.data (2 + 2 * i)
      Selected f first count (selector / 16) (selector / 16) p.dc ∧
      Selected f first count (4 + selector % 16) (16 + selector % 16) p.ac ∧
      let next := followed o component any w (stream seg.coded) w.saidWalk.bit i
      Known o component final w next (stream seg.coded) w.saidWalk.bit k i (blockPlace i (k - edge i) ps.length x y p) ∧
      Both o component any f data bytes (firstData f first count) j t next := by
  obtain ⟨i, p, atBlock⟩ := edges.block_at h chosen began.length order.right inside column line
  have numbers : Numbers (orderOf s frame band cs ps seg.coded) component := h.numbers chosen
  obtain ⟨walk, -⟩ := Broken.both_right order.right numbers scanned path
  obtain ⟨_, _, _, stand, -⟩ := reaches_right order.right numbers walk
  obtain ⟨_, _, place, -, -, known, next⟩ :=
    order.square numbers scanned path stand.segment (stream_alike stand.segment) (start := w.saidWalk.bit) rfl here atBlock.kind
      (by rw [col]; exact Int.ofNat_lt.mpr column) (by rw [row]; exact Int.ofNat_lt.mpr line) left
  obtain ⟨-, -, -, dc, ac⟩ := order.selectors i p atBlock.chosen
  have atPlace := known.place
  rw [col, row] at atPlace
  simp only [← Int.natCast_mul, ← Int.natCast_add, Int.toNat_natCast] at atPlace
  have eq := Option.some.inj (atPlace.symm.trans atBlock.place)
  subst place
  exact ⟨i, p, atBlock, dc, ac, known, next⟩

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.block_levels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms block_levels

end Kotsubu.Spec.Jpeg.WalkFollowed
