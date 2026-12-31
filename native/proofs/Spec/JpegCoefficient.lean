import Spec.JpegEvents
import Spec.JpegPrefixField

/-! # JPEG coefficients at the actual scan cursor

Use the book selected for this component and pass only the entropy
bytes, the scan state and the DC predictor to the JPEG reader.
It discovers the size and any leading zeros from the emitted code.
The bit index includes the raw suffix of a wide coefficient. -/

namespace Kotsubu.Spec.Jpeg.Coefficient
open Writer Events

def book (s : HeaderNames.Scan) (table : Nat) : Code :=
  match s.tables[PrefixField.selected s table]? with
  | some a => dht a.table
  | none => dht []

def ready (s : HeaderNames.Scan) (xs : List HeaderNames.Input) :=
  ∀ t ∈ xs, Decoded.Prepared s t

theorem part {s : HeaderNames.Scan} {before xs after}
    (all : Decoded.Account s (before ++ xs ++ after)) : ready s xs := by
  intro t ht
  exact Decoded.checked all t (by simp [ht])

theorem get {s : HeaderNames.Scan} {p k table symbol : Nat} {w : Word} {file i}
    (ok : ready s (Fragments.put p k table symbol w)) (code : table < 4) (small : w.Clean)
    (feed : Feeds .jpeg file i (s.stream (Fragments.put p k table symbol w))) :
    ∃ j, (book s table).decode file i = .ok (symbol, j) ∧
      highBits file j w.size = .ok w.value ∧
      j + w.size = i + (s.stream (Fragments.put p k table symbol w)).length := by
  obtain ⟨a, j, here, _, result, field, last⟩ := PrefixField.read ok code small _ _ feed
  exact ⟨j, by simpa [book, here] using result, field, last⟩

theorem signed {s : HeaderNames.Scan} {p k table symbol : Nat} {v : Int} {file i}
    (ok : ready s (Fragments.put p k table symbol (amplitude v))) (code : table < 4)
    (bound : v.natAbs < 2048)
    (feed : Feeds .jpeg file i (s.stream (Fragments.put p k table symbol (amplitude v)))) :
    ∃ j, (book s table).decode file i = .ok (symbol, j) ∧
      highBits file j (Signed.width v) = .ok (Signed.payload v) ∧
      j + Signed.width v = i + (s.stream (Fragments.put p k table symbol (amplitude v))).length := by
  obtain ⟨j, got, field, stop⟩ := get ok code (Events.clean bound) feed
  change highBits file j (Signed.width v) = .ok (Signed.masked v) at field
  rw [Signed.c_bits (by omega : v.natAbs < 2 ^ 31)] at field
  exact ⟨j, got, field, stop⟩

theorem difference {s : HeaderNames.Scan} {side : Nat} {v : Int} {file i}
    (ok : ready s (dc s.mode side v)) (component : side < 2) (bound : v.natAbs < 2048)
    (feed : Feeds .jpeg file i (s.stream (dc s.mode side v))) :
    ∃ j, (book s side).decode file i = .ok (Signed.width v, j) ∧
      highBits file j (Signed.width v) = .ok (Signed.payload v) ∧
      j + Signed.width v = i + (s.stream (dc s.mode side v)).length := by
  by_cases mean : s.mode = 0 <;> simp only [dc, mean, ite_true, ite_false] at ok feed ⊢ <;>
    exact signed ok (by omega) bound feed

theorem firstDc {s : HeaderNames.Scan} {side : Nat} {v : Int} {file}
    (scan : Scan) (c : Cursor) (previous : Int)
    (ok : ready s (dc s.mode side v)) (component : side < 2) (bound : v.natAbs < 2048)
    (fits : scan.fits (previous + v * 2 ^ scan.low))
    (feed : Feeds .jpeg file c.bit (s.stream (dc s.mode side v))) :
    scan.firstDc (book s side) file previous c =
      .ok ({ c with bit := c.bit + (s.stream (dc s.mode side v)).length }.put
        (previous + v * 2 ^ scan.low)) := by
  obtain ⟨j, got, field, stop⟩ := difference ok component bound feed
  simp only [Scan.firstDc, got, read_bind, field, Signed.restored, stop, rule, fits, ite_true, read_pure]

theorem firstAc {s : HeaderNames.Scan} {side z : Nat} {v : Int} {file}
    (scan : Scan) (c : Cursor)
    (ok : ready s (ac s.mode side z v)) (component : side < 2)
    (nonzero : v ≠ 0) (bound : v.natAbs < 1024)
    (width : Signed.width v + scan.low ≤ scan.bits + 2) (place : c.k + z ≤ scan.last)
    (feed : Feeds .jpeg file c.bit (s.stream (ac s.mode side z v))) :
    scan.firstAc (book s (2 + side)) file c =
      .ok ({ c with bit := c.bit + (s.stream (ac s.mode side z v)).length, k := c.k + z }.put (v * 2 ^ scan.low)) := by
  have n := (Signed.category v 10).mpr bound
  have positive : 0 < Signed.width v := by simp [Signed.width, nonzero]
  have first : (16 * z + Signed.width v) / 16 = z := by omega
  have last : (16 * z + Signed.width v) % 16 = Signed.width v := by omega
  unfold ac at ok feed ⊢
  obtain ⟨j, got, field, stop⟩ := signed ok (by omega) (by omega) feed
  simp only [Scan.firstAc, got, read_bind, first, last, Nat.ne_of_gt positive, ite_false, field,
    Signed.restored, stop, rule, width, place, decide_true, ite_true, read_pure]
/-- info: 'Kotsubu.Spec.Jpeg.Coefficient.part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms part

/-- info: 'Kotsubu.Spec.Jpeg.Coefficient.get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get

/-- info: 'Kotsubu.Spec.Jpeg.Coefficient.signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms signed

/-- info: 'Kotsubu.Spec.Jpeg.Coefficient.difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms difference

/-- info: 'Kotsubu.Spec.Jpeg.Coefficient.firstDc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms firstDc

/-- info: 'Kotsubu.Spec.Jpeg.Coefficient.firstAc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms firstAc

end Kotsubu.Spec.Jpeg.Coefficient
