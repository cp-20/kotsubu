import Spec.JpegRefineOp

/-! # Refinement instructions before the end of a band

Every new level or full skip advances past at least one place.
The rest of the square starts after the bits of precisely those
instructions, with the reader's remaining fuel. -/

namespace Kotsubu.Spec.Jpeg.RefineProgram
open Writer Coefficient RefineOp

def inputs (ops : List Op) := ops.flatMap words

def play (s : HeaderNames.Scan) (scan : Scan) (c : Cursor) (ops : List Op) :=
  ops.foldl (advance s scan) c

inductive Valid (s : HeaderNames.Scan) (scan : Scan) : Cursor → List Op → Prop where
  | nil {c} : Valid s scan c []
  | cons {c op ops} :
      allowed scan c op → Valid s scan (advance s scan c op) ops → Valid s scan c (op :: ops)

theorem more (op : Op) (ops : List Op) : inputs (op :: ops) = words op ++ inputs ops := by
  simp only [inputs, List.flatMap_cons]

theorem encoded {s : HeaderNames.Scan} {scan c ops} (valid : Valid s scan c ops) :
    Events.fits 2 (inputs ops) := by
  induction valid with
  | nil => simp [Events.fits, inputs]
  | cons ok _ ih =>
    rw [more]
    exact Events.append (RefineOp.encoded ok) ih

theorem limits {s : HeaderNames.Scan} {scan c ops} (valid : Valid s scan c ops)
    (inside : c.k ≤ scan.last + 1) :
    let out := play s scan c ops
    c.k + ops.length ≤ out.k ∧ out.k ≤ scan.last + 1 ∧ out.ends = c.ends ∧
      out.bit = c.bit + (s.stream (inputs ops)).length := by
  induction valid with
  | nil => simp [play, inside, inputs, HeaderNames.Scan.stream]
  | @cons c op ops ok _ ih =>
    obtain ⟨_, step, room, ends, bits⟩ := RefineOp.progress (s := s) ok
    obtain ⟨low, high, same, width⟩ := ih room
    dsimp only
    rw [List.length_cons, more, BandProgram.emitted, List.length_append]
    change c.k + _ ≤ (play s scan (advance s scan c op) ops).k ∧ _
    rw [bits] at width
    exact ⟨by omega, high, same.trans ends, by rw [← Nat.add_assoc]; exact width⟩

theorem read {s : HeaderNames.Scan} {scan c ops file}
    (valid : Valid s scan c ops) (active : c.ends = 0) (small : scan.last < 64)
    (known : ready s (inputs ops)) (feed : Feeds .jpeg file c.bit (s.stream (inputs ops)))
    (fuel : Nat) (enough : scan.last < c.k + fuel) :
    scan.codes (scan.laterAc (book s 2) file) fuel c =
      scan.codes (scan.laterAc (book s 2) file) (fuel - ops.length) (play s scan c ops) := by
  induction valid generalizing fuel with
  | nil => rfl
  | @cons c op ops ok _ ih =>
    obtain ⟨inside, step, _, same, _⟩ := RefineOp.progress (s := s) ok
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [more] at known feed
      have one : ready s (words op) := fun t ht => known t (List.mem_append.mpr (.inl ht))
      have rest : ready s (inputs ops) := fun t ht => known t (List.mem_append.mpr (.inr ht))
      rw [BandProgram.emitted] at feed
      obtain ⟨before, after⟩ := feed.append
      rw [Scan.codes, ite_eq_right (by omega), RefineOp.read ok small one before, read_bind,
        List.length_cons, Nat.succ_sub_succ_eq_sub]
      exact ih (same.trans active) rest after fuel (by omega)

theorem block {s : HeaderNames.Scan} {scan c ops file}
    (valid : Valid s scan c ops) (active : c.ends = 0) (small : scan.last < 64)
    (known : ready s (inputs ops)) (feed : Feeds .jpeg file c.bit (s.stream (inputs ops))) :
    scan.codes (scan.laterAc (book s 2) file) 64 c =
      scan.codes (scan.laterAc (book s 2) file) (64 - ops.length) (play s scan c ops) := by
  simp only [read valid active small known feed 64 (by omega)]

/-- info: 'Kotsubu.Spec.Jpeg.RefineProgram.more' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms more

/-- info: 'Kotsubu.Spec.Jpeg.RefineProgram.encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encoded

/-- info: 'Kotsubu.Spec.Jpeg.RefineProgram.limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms limits

/-- info: 'Kotsubu.Spec.Jpeg.RefineProgram.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

/-- info: 'Kotsubu.Spec.Jpeg.RefineProgram.block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms block

end Kotsubu.Spec.Jpeg.RefineProgram
