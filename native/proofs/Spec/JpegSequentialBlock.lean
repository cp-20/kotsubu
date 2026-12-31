import Spec.JpegTrailing
import Spec.JpegPlaces

/-! # One sequential JPEG square

Compute the DC difference from the two signed predictors. In the
AC list each position is absolute and only nonzero levels occur.
The scan reader uses the component's own DC and AC books. -/

namespace Kotsubu.Spec.Jpeg.SequentialBlock
open Writer Coefficient Sparse

def component (s : HeaderNames.Scan) (side across down : Nat) : Part :=
  ⟨across, down, book s side, book s (2 + side)⟩

def range (value : Int) := -1024 ≤ value ∧ value ≤ 1023

theorem difference {previous value : Int} (old : range previous) (now : range value) :
    (value - previous).natAbs < 2048 := by
  unfold range at *
  omega

def tokens (mode side : Nat) (previous value : Int) (xs : Levels) :=
  Events.dc mode side (value - previous) ++ Trailing.tokens mode side 1 63 1 xs

def levels (p : Part) (value : Int) (xs : Levels) :=
  write (Places.sequential [p]) (blank.setIfInBounds 0 value) xs

theorem encoded {s : HeaderNames.Scan} {side : Nat} {previous value : Int} {xs} {p : Part}
    (seq : s.mode = 3) (small : side < 2) (old : range previous) (now : range value)
    (ok : allows (Places.sequential [p]) 1 xs) :
    Events.fits s.mode (tokens s.mode side previous value xs) := by
  refine Events.append (Events.dc_fits (.inr seq) small (difference old now)) ?_
  exact Trailing.encoded (scan := Places.sequential [p]) (s := s)
    (c := ⟨0, 0, 1, blank⟩) (blocks := 1) (side := side) (.inr ⟨seq, small⟩)
    (.inl ⟨seq, rfl⟩) rfl ok

theorem read {s : HeaderNames.Scan} {side across down : Nat} {previous value : Int} {xs file start}
    (seq : s.mode = 3) (small : side < 2) (old : range previous) (now : range value)
    (ok : allows (Places.sequential [component s side across down]) 1 xs)
    (known : ready s (tokens s.mode side previous value xs))
    (feed : Feeds .jpeg file start (s.stream (tokens s.mode side previous value xs))) :
    let p := component s side across down
    (Places.sequential [p]).square p file previous ⟨start, 0, 0, blank⟩ =
      .ok ⟨start + (s.stream (tokens s.mode side previous value xs)).length, 0,
        endAt 1 xs, levels p value xs⟩ := by
  let p := component s side across down
  let scan := Places.sequential [p]
  let d := Events.dc s.mode side (value - previous)
  let a := Trailing.tokens s.mode side 1 63 1 xs
  let next : Cursor := ⟨start + (s.stream d).length, 0, 1, blank.setIfInBounds 0 value⟩
  have kd : ready s d := fun t ht => known t (List.mem_append.mpr (.inl ht))
  have ka : ready s a := fun t ht => known t (List.mem_append.mpr (.inr ht))
  change Feeds .jpeg file start (s.stream (d ++ a)) at feed
  rw [BandProgram.emitted] at feed
  obtain ⟨fd, fa⟩ := feed.append
  have restored : previous + (value - previous) * 2 ^ scan.low = value := by
    change previous + (value - previous) * 2 ^ (0 : Nat) = value
    simp
    omega
  have fits : scan.fits (previous + (value - previous) * 2 ^ scan.low) := by
    rw [restored]
    exact (Places.fits_iff [p] value).mpr now
  have dc := Coefficient.firstDc scan ⟨start, 0, 0, blank⟩ previous kd small
    (difference old now) fits fd
  rw [restored] at dc
  change scan.firstDc p.dc file previous ⟨start, 0, 0, blank⟩ = .ok next at dc
  have ac := Trailing.read (s := s) (side := side) (scan := scan) (c := next) (blocks := 1)
    (.inr ⟨seq, small⟩) (.inl ⟨seq, rfl⟩) rfl ok (by change 63 < 64; decide) ka fa
  change scan.codes (scan.firstAc p.ac file) 64 next =
    .ok ⟨next.bit + (s.stream a).length, if endAt 1 xs ≤ 63 then 1 else 0, endAt 1 xs,
      levels p value xs⟩ at ac
  change scan.square p file previous ⟨start, 0, 0, blank⟩ =
    .ok ⟨start + (s.stream (d ++ a)).length, 0, endAt 1 xs, levels p value xs⟩
  have noAcOnly : ¬ scan.first > 0 := by change ¬ (0 : Nat) > 0; omega
  have initial : scan.high = 0 := rfl
  have ended : (if endAt 1 xs ≤ 63 then 1 else 0) - 1 = 0 := by split <;> rfl
  simp only [Scan.square, ite_eq_right noAcOnly, ite_eq_left initial, dc, read_bind, ac,
    read_pure, ended, BandProgram.emitted, List.length_append, ← Nat.add_assoc]
  rfl

/-- info: 'Kotsubu.Spec.Jpeg.SequentialBlock.difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms difference

/-- info: 'Kotsubu.Spec.Jpeg.SequentialBlock.encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encoded

/-- info: 'Kotsubu.Spec.Jpeg.SequentialBlock.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.SequentialBlock
