import Spec.JpegACMany
import Spec.JpegACTailWords

/-! # A single JPEG end code for all remaining blocks

Read the code once with the first block's table. Every following
square starts at the end of its predecessor's corrections, even
when that predecessor used no bits. The last square clears the run. -/

namespace Kotsubu.Spec.Jpeg.ACManyEnd
open Writer Coefficient ACMany

theorem behind {s : HeaderNames.Scan} {scan : Scan} {file b i j n}
    (ac : 0 < scan.first) (later : scan.high ≠ 0) (has : 0 < n)
    (got : scan.codes (scan.laterAc (book s 2) file) 64 (beginAt b i 0) = .ok (beginAt b j n)) :
    scan.square (SequentialBlock.component s 0 1 1) file 0 (beginAt b i 0) =
      scan.square (SequentialBlock.component s 0 1 1) file 0 (beginAt b j n) := by
  have keep := RefineEnd.done (scan := scan) (c := beginAt b j n)
    (scan.laterAc (book s 2) file) 64 (.inr has)
  rw [square ac later, square ac later, RefineClose.read, RefineClose.read,
    show (SequentialBlock.component s 0 1 1).ac = book s 2 from rfl, got, keep]

theorem advance {s : HeaderNames.Scan} {scan : Scan} {file b bs i j n}
    (ac : 0 < scan.first) (later : scan.high ≠ 0) (has : 0 < n)
    (got : scan.codes (scan.laterAc (book s 2) file) 64 (beginAt b i 0) = .ok (beginAt b j n)) :
    ACMany.read scan (SequentialBlock.component s 0 1 1) file (b :: bs) i 0 =
      ACMany.read scan (SequentialBlock.component s 0 1 1) file (b :: bs) j n := by
  rw [ACMany.read, ACMany.read, behind ac later has got]

def words (m : Nat) (bs : List Block) :=
  ACTailWords.wanted m bs.length (corrections bs)

theorem fits {bs : List Block} (pos : 0 < bs.length) (bound : bs.length ≤ 32767) :
    Events.fits 2 (words 2 bs) := by
  exact Events.append (Events.run_fits (.inr rfl) pos bound) (CorrectionString.fits _ _)

attribute [local irreducible] RefineEnd.words

theorem squares {s : HeaderNames.Scan} {scan : Scan} {file b bs i}
    (ac : 0 < scan.first) (later : scan.high ≠ 0) (small : scan.last < 64)
    (prog : scan.progressive) (start : Block.first b ≤ scan.last)
    (ok : ∀ x ∈ b :: bs, valid scan x) (bound : (b :: bs).length ≤ 32767)
    (known : Coefficient.ready s (words s.mode (b :: bs)))
    (feed : Feeds .jpeg file i (s.stream (words s.mode (b :: bs)))) :
    ACMany.read scan (SequentialBlock.component s 0 1 1) file (b :: bs) i 0 =
      .ok ((b :: bs).map (updated scan), i + (s.stream (words s.mode (b :: bs))).length, 0) := by
  have pos : 0 < (b :: bs).length := Nat.succ_pos _
  have allowed : RefineEnd.allowed scan (beginAt b i 0) (.run (b :: bs).length) (corrections (b :: bs)) :=
    ⟨start, rfl, pos, bound⟩
  obtain ⟨j, got, rest, endAt⟩ := RefineEnd.read prog allowed 64 (by omega) known feed
  change scan.codes (scan.laterAc (book s 2) file) 64 (beginAt b i 0) =
    .ok (beginAt b j (b :: bs).length) at got
  rw [advance ac later pos got, many ac later small _ ok (Nat.le_refl _) rest,
    Nat.sub_self, endAt]
  rfl
/-- info: 'Kotsubu.Spec.Jpeg.ACManyEnd.behind' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms behind

/-- info: 'Kotsubu.Spec.Jpeg.ACManyEnd.advance' depends on axioms: [Quot.sound] -/
#guard_msgs in #print axioms advance

/-- info: 'Kotsubu.Spec.Jpeg.ACManyEnd.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fits

/-- info: 'Kotsubu.Spec.Jpeg.ACManyEnd.squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms squares

end Kotsubu.Spec.Jpeg.ACManyEnd
