import Spec.JpegRefineOp

/-! # How a refinement band ends

The end may have come from an earlier square. Otherwise the
writer uses either an end with the corrections in the same word
or an end count followed by raw words. The reader must still
apply every correction in this square before leaving it. -/

namespace Kotsubu.Spec.Jpeg.RefineEnd
open Writer Coefficient Refine RefineWords

inductive Kind where
  | covered
  | packed
  | run (blocks : Nat)

def words (mode : Nat) (e : Kind) (bs : List Bool) : List HeaderNames.Input :=
  match e with
  | .covered => CorrectionString.tokens bs
  | .packed => [last (CorrectionString.word bs)]
  | .run n => Events.run mode n ++ CorrectionString.tokens bs

def allowed (scan : Scan) (c : Cursor) (e : Kind) (bs : List Bool) :=
  match e with
  | .covered => scan.last < c.k ∨ 0 < c.ends
  | .packed => c.k ≤ scan.last ∧ c.ends = 0 ∧ bs.length ≤ 13
  | .run n => c.k ≤ scan.last ∧ c.ends = 0 ∧ 0 < n ∧ n ≤ 32767

def ends (c : Cursor) : Kind → Nat
  | .covered => c.ends
  | .packed => 1
  | .run n => n

theorem encoded {scan c e bs} (ok : allowed scan c e bs) :
    Events.fits 2 (words 2 e bs) := by
  cases e with
  | covered => exact CorrectionString.fits _ _
  | packed =>
    exact lastFits (CorrectionString.value _).1 (by rw [CorrectionString.size]; exact ok.2.2)
  | run n => exact Events.append (Events.run_fits (.inr rfl) ok.2.2.1 ok.2.2.2) (CorrectionString.fits _ _)

theorem done {scan : Scan} {c : Cursor} (next : Cursor → Read Cursor)
    (fuel : Nat) (endHere : scan.last < c.k ∨ 0 < c.ends) :
    scan.codes next fuel c = .ok c := by
  cases fuel with
  | zero => rfl
  | succ fuel => rw [Scan.codes, ite_eq_left endHere]

theorem read {s : HeaderNames.Scan} {scan : Scan} {c e bs file}
    (prog : scan.progressive = true) (ok : allowed scan c e bs)
    (fuel : Nat) (room : scan.last < c.k + fuel)
    (known : ready s (words s.mode e bs))
    (feed : Feeds .jpeg file c.bit (s.stream (words s.mode e bs))) :
    ∃ j, scan.codes (scan.laterAc (book s 2) file) fuel c =
      .ok { c with bit := j, ends := ends c e } ∧ Feeds .jpeg file j bs ∧
      j + bs.length = c.bit + (s.stream (words s.mode e bs)).length := by
  cases e with
  | covered =>
    rw [words] at known feed ⊢
    rw [CorrectionString.whole known] at feed ⊢
    exact ⟨c.bit, done _ fuel ok, feed, rfl⟩
  | packed =>
    obtain ⟨inside, live, _⟩ := ok
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [words] at known feed ⊢
      have one := known _ List.mem_cons_self
      have fed : Feeds .jpeg file c.bit (s.stream [last (CorrectionString.word bs)] ++ []) :=
        by simpa using feed
      obtain ⟨j, got, rest, width⟩ := lastRead (scan := scan) one fed
      rw [List.append_nil, (CorrectionString.value _).2] at rest
      rw [CorrectionString.size] at width
      refine ⟨j, ?_, rest, width⟩
      rw [Scan.codes, ite_eq_right (by omega), got, read_bind]
      exact done _ fuel (.inr (Nat.zero_lt_succ 0))
  | run n =>
    obtain ⟨inside, live, pos, small⟩ := ok
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [words] at known feed ⊢
      have one : ready s (Events.run s.mode n) := fun t ht =>
        known t (List.mem_append.mpr (.inl ht))
      have raw : ready s (CorrectionString.tokens bs) := fun t ht =>
        known t (List.mem_append.mpr (.inr ht))
      rw [BandProgram.emitted, CorrectionString.whole raw] at feed ⊢
      obtain ⟨first, rest⟩ := feed.append
      have got := (EndCodes.run scan c prog pos small one first).2
      generalize cursor : c.bit + (s.stream (Events.run s.mode n)).length = j at rest
      refine ⟨j, ?_, rest, by rw [List.length_append, ← cursor, Nat.add_assoc]⟩
      rw [← cursor]
      rw [Scan.codes, ite_eq_right (by omega), got, read_bind]
      exact done _ fuel (.inr pos)

/-- info: 'Kotsubu.Spec.Jpeg.RefineEnd.encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encoded

/-- info: 'Kotsubu.Spec.Jpeg.RefineEnd.done' does not depend on any axioms -/
#guard_msgs in #print axioms done

/-- info: 'Kotsubu.Spec.Jpeg.RefineEnd.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.RefineEnd
