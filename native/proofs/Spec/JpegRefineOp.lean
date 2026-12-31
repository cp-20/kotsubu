import Spec.JpegRefineStep
import Spec.JpegCorrectionString

/-! # One complete refinement instruction

A common sign code stores the old levels' corrections after its
own sign, in the same word. A long gap or a long string can use a
separate sequence of raw words. The reader takes the same bits in
the same order in each case. -/

namespace Kotsubu.Spec.Jpeg.RefineOp
open Writer Coefficient Refine RefineWords

inductive Kind where
  | skip
  | fresh (positive joined : Bool)

structure Op where
  path : Path
  kind : Kind

def fieldWord (joined : Bool) (bs : List Bool) :=
  CorrectionString.word (if joined then bs else [])

def extra (joined : Bool) (bs : List Bool) := if joined then [] else bs

theorem field (joined : Bool) (bs : List Bool) :
    let w := fieldWord joined bs
    w.Clean ∧ w.bits .jpeg ++ extra joined bs = bs ∧ w.size = if joined then bs.length else 0 := by
  unfold fieldWord
  refine ⟨(CorrectionString.value _).1, ?_⟩
  rw [(CorrectionString.value _).2, CorrectionString.size]
  cases joined <;> simp [extra]

def words (op : Op) : List HeaderNames.Input :=
  let bs := bits op.path
  match op.kind with
  | .skip => [RefineStep.skip] ++ CorrectionString.tokens bs
  | .fresh positive joined =>
    [sign (zeros op.path) positive (fieldWord joined bs)] ++ CorrectionString.tokens (extra joined bs)

def level (scan : Scan) : Kind → Int
  | .skip => 0
  | .fresh positive _ => RefineStep.value positive scan.low

def advance (s : HeaderNames.Scan) (scan : Scan) (c : Cursor) (op : Op) :=
  RefineStep.after scan c op.path (level scan op.kind) (s.stream (words op))

def allowed (scan : Scan) (c : Cursor) (op : Op) :=
  let last := walk scan c op.path
  Valid scan c op.path ∧ last.levels[last.k]! = 0 ∧
    match op.kind with
    | .skip => last.k < scan.last ∧ zeros op.path = 15
    | .fresh _ joined => last.k ≤ scan.last ∧ zeros op.path < 16 ∧
        1 + scan.low ≤ scan.bits + 2 ∧ (joined = true → (bits op.path).length ≤ 13)

theorem progress {s : HeaderNames.Scan} {scan c op} (ok : allowed scan c op) :
    let out := advance s scan c op
    c.k ≤ scan.last ∧ c.k < out.k ∧ out.k ≤ scan.last + 1 ∧ out.ends = c.ends ∧
      out.bit = c.bit + (s.stream (words op)).length := by
  have h := ok.2.2
  have inside : (walk scan c op.path).k ≤ scan.last := by
    split at h
    · exact Nat.le_of_lt h.1
    · exact h.1
  obtain ⟨k, _, run⟩ := position scan c op.path
  change _ ∧ c.k < (walk scan c op.path).k + 1 ∧ (walk scan c op.path).k + 1 ≤ _ ∧ _
  exact ⟨by omega, by omega, by omega, run, rfl⟩

theorem encoded {scan c op} (ok : allowed scan c op) : Events.fits 2 (words op) := by
  have h := ok.2.2
  unfold words
  dsimp only
  cases k : op.kind with
  | skip => exact Events.append RefineStep.skipFits (CorrectionString.fits _ _)
  | fresh positive joined =>
    rw [k] at h
    obtain ⟨a, _, size⟩ := field joined (bits op.path)
    have short : (fieldWord joined (bits op.path)).size ≤ 13 := by
      rw [size]
      split
      · exact h.2.2.2 ‹_›
      · decide
    exact Events.append (signFits h.2.1 a short positive) (CorrectionString.fits _ _)

theorem split {s : HeaderNames.Scan} {t bs} (known : ready s ([t] ++ CorrectionString.tokens bs)) :
    Decoded.Prepared s t ∧ s.stream ([t] ++ CorrectionString.tokens bs) = s.stream [t] ++ bs := by
  have tail : ready s (CorrectionString.tokens bs) := fun x hx => known x (List.mem_append.mpr (.inr hx))
  exact ⟨known t List.mem_cons_self, by rw [BandProgram.emitted, CorrectionString.whole tail]⟩

theorem read {s : HeaderNames.Scan} {scan c op file} (ok : allowed scan c op) (small : scan.last < 64)
    (known : ready s (words op)) (feed : Feeds .jpeg file c.bit (s.stream (words op))) :
    scan.laterAc (book s 2) file c = .ok (advance s scan c op) := by
  obtain ⟨valid, empty, h⟩ := ok
  unfold advance
  cases k : op.kind with
  | skip =>
    have form : words op = [RefineStep.skip] ++ CorrectionString.tokens (bits op.path) := by
      simp only [words, k]
    rw [form] at known
    rw [k] at h
    obtain ⟨one, sent⟩ := split known
    rw [form, sent] at feed ⊢
    exact RefineStep.skipped valid empty h.1 small h.2 one feed
  | fresh positive joined =>
    have form : words op =
        [sign (zeros op.path) positive (fieldWord joined (bits op.path))] ++
          CorrectionString.tokens (extra joined (bits op.path)) := by simp only [words, k]
    rw [form] at known
    rw [k] at h
    obtain ⟨one, sent⟩ := split known
    obtain ⟨clean, part, _⟩ := field joined (bits op.path)
    rw [form, sent] at feed ⊢
    exact RefineStep.level positive valid empty h.1 small h.2.2.1 clean part one feed

/-- info: 'Kotsubu.Spec.Jpeg.RefineOp.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms field

/-- info: 'Kotsubu.Spec.Jpeg.RefineOp.progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms progress

/-- info: 'Kotsubu.Spec.Jpeg.RefineOp.encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encoded

/-- info: 'Kotsubu.Spec.Jpeg.RefineOp.split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms split

/-- info: 'Kotsubu.Spec.Jpeg.RefineOp.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.RefineOp
