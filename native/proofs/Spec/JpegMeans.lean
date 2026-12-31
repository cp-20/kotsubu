import Spec.JpegSquareBytes

/-! # The progressive DC scan

The mean token has a single table bit, a four-bit category and
eleven low bits for the difference. The category and masked
amplitude are those of jpeg_means. A complete DC square reads
exactly one such token and leaves all AC positions alone. -/

namespace Kotsubu.Spec.Jpeg.Means
open Writer Coefficient SequentialBlock

def scan (parts : List Part) : Scan :=
  { first := 0, last := 0, high := 0, low := 0, parts, progressive := true, bits := 8 }

def words (side : Nat) (previous value : Int) :=
  Events.dc 0 side (value - previous)

def word (side : Nat) (change : Int) :=
  (side <<< 15) + (Signed.width change <<< 11) + Signed.masked change

theorem one {previous value : Int} (old : range previous) (now : range value) (side : Nat) :
    (words side previous value).map (TokenBuffer.value 0) = [word side (value - previous)] := by
  have size : (Events.amplitude (value - previous)).size ≤ 11 :=
    (Signed.category _ 11).mpr (difference old now)
  simp only [words, Events.dc, ite_true, Fragments.put, Fragments.head, Fragments.whole size,
    ite_eq_right (Nat.not_lt_of_ge size), List.map_cons, List.map_nil]
  simp [word, TokenBuffer.value, Passes.shift, Events.amplitude, Nat.shiftLeft_eq,
    Nat.mul_comm]
  omega

theorem corrected {previous value : Int} (old : range previous) (now : range value) (side : Nat) :
    let d := value - previous
    let n := Signed.width d
    (word side d : Int) = side * 32768 + n * 2048 + d +
      (if d < 0 then ((2 ^ n : Nat) : Int) - 1 else 0) := by
  have small := difference old now
  dsimp only [word]
  rw [Signed.c_bits (by omega), Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have := Signed.corrected (value - previous)
  omega

theorem encoded {s : HeaderNames.Scan} {side : Nat} {previous value : Int}
    (mean : s.mode = 0) (small : side < 2) (old : range previous) (now : range value) :
    Events.fits s.mode (words side previous value) := by
  rw [mean]
  exact Events.dc_fits (.inl rfl) small (difference old now)

theorem read {s : HeaderNames.Scan} {side : Nat} (across down : Nat) {previous value : Int}
    {file start} (a : Array Int) (small : side < 2) (old : range previous) (now : range value)
    (known : ready s (words side previous value))
    (feed : Feeds .jpeg file start (s.stream (words side previous value))) (mean : s.mode = 0) :
    let p := component s side across down
    (scan [p]).square p file previous ⟨start, 0, 0, a⟩ =
      .ok ⟨start + (s.stream (words side previous value)).length, 0, 1, a.setIfInBounds 0 value⟩ := by
  let p := component s side across down
  have same : words side previous value = Events.dc s.mode side (value - previous) := by
    rw [mean]; rfl
  rw [same] at known feed
  have restored : previous + (value - previous) * 2 ^ (scan [p]).low = value := by
    simp [scan]
    omega
  have fits : (scan [p]).fits (previous + (value - previous) * 2 ^ (scan [p]).low) := by
    rw [restored]
    exact (Places.fits_iff [p] _).mpr now
  have dc := Coefficient.firstDc (scan [p]) ⟨start, 0, 0, a⟩ previous known small
    (difference old now) fits feed
  rw [restored] at dc
  let next : Cursor := ⟨start + (s.stream (Events.dc s.mode side (value - previous))).length,
    0, 1, a.setIfInBounds 0 value⟩
  change (scan [p]).firstDc p.dc file previous ⟨start, 0, 0, a⟩ = .ok next at dc
  have done : (scan [p]).codes ((scan [p]).firstAc p.ac file) 64 next = .ok next := by
    rw [Scan.codes, ite_eq_left (.inl (show (0 : Nat) < 1 by decide))]
  have pos : ¬ (scan [p]).first > 0 := by change ¬ (0 : Nat) > 0; omega
  have first : (scan [p]).high = 0 := rfl
  change (scan [p]).square p file previous ⟨start, 0, 0, a⟩ =
    .ok ⟨start + (s.stream (words side previous value)).length, 0, 1, a.setIfInBounds 0 value⟩
  rw [same]
  simp only [Scan.square, ite_eq_right pos, ite_eq_left first, dc, read_bind, done, read_pure]
  rfl

theorem bytes {s : HeaderNames.Scan} {side : Nat} (across down : Nat) {previous value : Int}
    {left right} (a : Array Int) (mean : s.mode = 0) (small : side < 2)
    (old : range previous) (now : range value)
    (header : SquareBytes.Tables s (left ++ words side previous value ++ right))
    (before : Events.fits s.mode left) (after : Events.fits s.mode right)
    (b : Writer.Buffer) (clean : b.held.Clean ∧ b.held.size < 8)
    (tail : List UInt8) (back : List Bool) :
    let xs := words side previous value
    let i := (b.bits .jpeg).length + (s.stream left).length
    let p := component s side across down
    (unpack .jpeg (SquareBytes.file s (left ++ xs ++ right) b tail back) >>= fun raw =>
      (scan [p]).square p raw previous ⟨i, 0, 0, a⟩) =
        .ok ⟨i + (s.stream xs).length, 0, 1, a.setIfInBounds 0 value⟩ := by
  have fit := encoded mean small old now
  obtain ⟨known, raw, got, feed⟩ := SquareBytes.bits header
    (Events.append (Events.append before fit) after) b clean tail back
  dsimp only
  rw [got, read_bind]
  exact read across down a small old now known feed mean

/-- info: 'Kotsubu.Spec.Jpeg.Means.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one

/-- info: 'Kotsubu.Spec.Jpeg.Means.corrected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms corrected

/-- info: 'Kotsubu.Spec.Jpeg.Means.encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encoded

/-- info: 'Kotsubu.Spec.Jpeg.Means.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

/-- info: 'Kotsubu.Spec.Jpeg.Means.bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bytes

end Kotsubu.Spec.Jpeg.Means
