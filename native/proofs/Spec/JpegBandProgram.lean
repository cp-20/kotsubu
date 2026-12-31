import Spec.JpegBandStep

/-! # All first-scan AC codes of a block

A program ends when the band is full or its end run has begun.
There is no bound on the length of the program in the premise.
Every instruction with a successor advances the cursor, so the
reader's 64 steps suffice. The final bit index is exactly the
length of the bits consumed, starting at the incoming index. -/

namespace Kotsubu.Spec.Jpeg.BandProgram
open Writer Coefficient BandStep

def inputs (mode side : Nat) (xs : List Op) := xs.flatMap (stream mode side)

theorem more (mode side : Nat) (op : Op) (xs : List Op) :
    inputs mode side (op :: xs) = stream mode side op ++ inputs mode side xs := by
  simp only [inputs, List.flatMap_cons]

def play (s : HeaderNames.Scan) (scan : Scan) (side : Nat) (c : Cursor) (xs : List Op) :=
  xs.foldl (advance s scan side) c

inductive Valid (s : HeaderNames.Scan) (scan : Scan) (side : Nat) : Cursor → List Op → Prop where
  | nil {c : Cursor} : scan.last < c.k ∨ 0 < c.ends → Valid s scan side c []
  | cons {c : Cursor} {op xs} : c.k ≤ scan.last → c.ends = 0 →
      allowed scan s.mode c.k op → Valid s scan side (advance s scan side c op) xs →
      Valid s scan side c (op :: xs)

theorem fits {s : HeaderNames.Scan} {scan side c xs} (ok : modeOK scan s.mode side) (program : Valid s scan side c xs) :
    Events.fits s.mode (inputs s.mode side xs) := by
  induction program with
  | nil => simp [Events.fits, inputs]
  | cons _ _ can _ ih =>
    rw [more]
    exact Events.append (BandStep.fits ok can) ih

theorem emitted (s : HeaderNames.Scan) (xs ys : List HeaderNames.Input) :
    s.stream (xs ++ ys) = s.stream xs ++ s.stream ys := by
  simp [HeaderNames.Scan.stream]

theorem bits (s : HeaderNames.Scan) (scan : Scan) (side : Nat) (c : Cursor) (xs : List Op) :
    (play s scan side c xs).bit = c.bit + (s.stream (inputs s.mode side xs)).length := by
  induction xs generalizing c with
  | nil => simp [play, inputs, HeaderNames.Scan.stream]
  | cons op xs ih =>
    rw [more]
    change (play s scan side (advance s scan side c op) xs).bit =
      c.bit + (s.stream (stream s.mode side op ++ inputs s.mode side xs)).length
    rw [ih, emitted, List.length_append]
    simp [advance, Nat.add_assoc]

theorem finish {s : HeaderNames.Scan} {scan side c xs} (program : Valid s scan side c xs) :
    scan.last < (play s scan side c xs).k ∨ 0 < (play s scan side c xs).ends := by
  induction program with
  | nil done => exact done
  | cons _ _ _ _ ih => exact ih

theorem read {s : HeaderNames.Scan} {scan side c xs file}
    (ok : modeOK scan s.mode side) (program : Valid s scan side c xs)
    (haveIt : ready s (inputs s.mode side xs))
    (feed : Feeds .jpeg file c.bit (s.stream (inputs s.mode side xs)))
    (fuel : Nat) (enough : scan.last < c.k + fuel ∨ 0 < c.ends) :
    scan.codes (scan.firstAc (book s (2 + side)) file) fuel c =
      .ok (play s scan side c xs) := by
  induction program generalizing fuel with
  | nil done =>
    cases fuel
    · rfl
    · rw [Scan.codes, ite_eq_left done]
      rfl
  | @cons c op xs room running can _ ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [more] at haveIt feed
      have advanced := BandStep.progress can
      have next : scan.last < (advance s scan side c op).k + fuel ∨
          0 < (advance s scan side c op).ends := by
        simp only [advance]
        omega
      have start : ready s (stream s.mode side op) :=
        fun t ht => haveIt t (List.mem_append.mpr (.inl ht))
      have after : ready s (inputs s.mode side xs) :=
        fun t ht => haveIt t (List.mem_append.mpr (.inr ht))
      rw [emitted] at feed
      obtain ⟨one, rest⟩ := feed.append
      rw [Scan.codes, ite_eq_right (by omega), BandStep.read ok can start one, read_bind]
      exact ih after rest fuel next

theorem block {s : HeaderNames.Scan} {scan side c xs file}
    (ok : modeOK scan s.mode side) (band : scan.last < 64) (program : Valid s scan side c xs)
    (haveIt : ready s (inputs s.mode side xs))
    (feed : Feeds .jpeg file c.bit (s.stream (inputs s.mode side xs))) :
    scan.codes (scan.firstAc (book s (2 + side)) file) 64 c =
      .ok (play s scan side c xs) := by
  simp only [read ok program haveIt feed 64 (by omega)]
/-- info: 'Kotsubu.Spec.Jpeg.BandProgram.more' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms more

/-- info: 'Kotsubu.Spec.Jpeg.BandProgram.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fits

/-- info: 'Kotsubu.Spec.Jpeg.BandProgram.emitted' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms emitted

/-- info: 'Kotsubu.Spec.Jpeg.BandProgram.bits' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms bits

/-- info: 'Kotsubu.Spec.Jpeg.BandProgram.finish' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms finish

/-- info: 'Kotsubu.Spec.Jpeg.BandProgram.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

/-- info: 'Kotsubu.Spec.Jpeg.BandProgram.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms block

end Kotsubu.Spec.Jpeg.BandProgram
