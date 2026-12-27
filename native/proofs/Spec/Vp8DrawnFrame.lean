import Spec.Vp8DrawnRows
import Spec.Vp8InnerEdges

/-! # The levels of a frame, for drawing: how many blocks there are, and that one level isn't zero if there are any -/

namespace Kotsubu.Spec.Vp8.Drawn

open Places (does_last reads_last)

/-- Does this hold for each value of a tree? -/
def _root_.Kotsubu.Spec.Vp8.Tree.all (P : α → Bool) : Tree α → Bool
  | .leaf value => P value
  | .node _ zero one => zero.all P && one.all P

theorem read_all {P : α → Bool} {probs : Array Nat} : ∀ {t : Tree α} {d e : Decoder} {x : α}, t.all P → t.read probs d = .ok (x, e) → P x := by
  intro t
  induction t with
  | leaf value =>
    intro d e x all h
    simp only [Tree.read, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact all
  | node n zero one a b =>
    intro d e x all h
    simp only [Tree.all, Bool.and_eq_true] at all
    simp only [Tree.read, bind, StateT.bind, Except.bind] at h
    split at h
    · simp at h
    split at h
    · exact b all.2 h
    · exact a all.1 h

/-- Behind a level of 0 there is another one. -/
theorem another {probs : Array Nat} {d e : Decoder} (h : readLevel probs true d = .ok (none, e)) : False := by
  unfold readLevel at h
  simp only [ite_true, bind, StateT.bind, Except.bind] at h
  split at h
  · simp at h
  next r hr =>
  obtain ⟨token, m⟩ := r
  have value := read_all (P := fun t : Token => match t with | .eob => false | _ => true) (by decide) hr
  cases token with
  | eob => simp at value
  | value base extra =>
    simp only [bind, StateT.bind, Except.bind] at h
    split at h
    · simp at h
    split at h
    · simp [pure, StateT.pure, Except.pure] at h
    · simp only [StateT.bind, bind, Except.bind] at h
      split at h <;> simp [pure, StateT.pure, Except.pure] at h

/-- If a block has levels, one of them isn't zero. -/
theorem known_levels {probs : Array (Array (Array Nat))} (n : Nat) : ∀ {context : Nat} {afterZero : Bool} {d e : Decoder} {levels : Levels},
    readLevels probs n context afterZero d = .ok (levels, e) →
      levels.length ≤ n ∧ (levels = [] → afterZero = false) ∧ (levels ≠ [] → ∃ i, i < levels.length ∧ levels.getD i 0 ≠ 0) := by
  induction n with
  | zero =>
    intro context afterZero d e levels h
    cases afterZero
    · simp only [readLevels, rule, Bool.not_false, ite_true, bind, StateT.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift, pure, StateT.pure, Except.pure,
        Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp
    · simp [readLevels, rule, bind, StateT.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, StateT.lift] at h
  | succ n ih =>
    intro context afterZero d e levels h
    rw [readLevels] at h
    simp only [bind, StateT.bind, Except.bind] at h
    cases hl : readLevel probs[coeffBands[15 - n]!]![context]! afterZero d with
    | error f => simp [hl] at h
    | ok r =>
      obtain ⟨x, m⟩ := r
      simp only [hl] at h
      cases x with
      | none =>
        simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by simp, fun _ => ?_, by simp⟩
        cases afterZero
        · rfl
        · exact (another hl).elim
      | some x =>
        simp only [StateT.bind, bind, Except.bind] at h
        cases hr : readLevels probs n (min x.natAbs 2) (decide (x = 0)) m with
        | error f => simp [hr] at h
        | ok r =>
          obtain ⟨others, o⟩ := r
          simp only [hr, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have next := ih hr
          refine ⟨by simp only [List.length_cons]; omega, by simp, fun _ => ?_⟩
          by_cases zero : x = 0
          · have more : others ≠ [] := fun none => by simpa [zero] using next.2.1 none
            obtain ⟨i, less, other⟩ := next.2.2 more
            exact ⟨i + 1, by simp only [List.length_cons]; omega, by simpa using other⟩
          · exact ⟨0, by simp, by simpa using zero⟩

/-- What drawing has to know about the levels of a macroblock -/
structure Complete (r : Residue) : Prop where
  y : r.y.size = 16
  u : r.u.size = 4
  v : r.v.size = 4
  y2 : r.y2.getD [] ≠ [] → ∃ i, i < 16 ∧ (r.y2.getD []).getD i 0 ≠ 0

theorem complete_empty (hasY2 : Bool) : Complete (.empty hasY2) := by
  constructor <;> cases hasY2 <;> simp [Residue.empty]

theorem plane_size {probs : Array (Array (Array Nat))} {first n : Nat} {above left : Option (Array Levels)} {d e : Decoder} {out : Array Levels}
    (h : readPlane probs first n above left d = .ok (out, e)) : out.size = n * n := by
  unfold readPlane at h
  generalize n * n = m at h
  induction m generalizing e out with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | succ m ih =>
    obtain ⟨a, o, first, last⟩ := reads_last h
    have old := ih first
    simp only [bind, StateT.bind, Except.bind] at last
    split at last
    · simp at last
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at last
    rw [← last.1, Array.size_push, old]

theorem data_complete {probs : Array (Array (Array (Array Nat)))} {hasY2 : Bool} {above left : Option Residue} {aboveY2 leftY2 : Levels} {d e : Decoder} {r : Residue}
    (h : residualData probs hasY2 above left aboveY2 leftY2 d = .ok (r, e)) : Complete r := by
  unfold residualData at h
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · simp at h
  next r0 h0 =>
  split at h
  · simp at h
  next r1 h1 =>
  split at h
  · simp at h
  next r2 h2 =>
  split at h
  · simp at h
  next r3 h3 =>
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, _⟩ := h
  refine ⟨plane_size h1, plane_size h2, plane_size h3, ?_⟩
  cases hasY2
  · simp only [given, Bool.false_eq_true, ite_false, pure, StateT.pure, Except.pure, Except.ok.injEq] at h0
    subst h0
    intro no
    exact absurd rfl no
  · simp only [given, ite_true, Functor.map, StateT.map, bind, Except.bind] at h0
    split at h0
    · simp at h0
    next l hl =>
    simp only [pure, Except.pure, Except.ok.injEq] at h0
    subst h0
    intro any
    have known := known_levels 16 hl
    obtain ⟨i, less, other⟩ := known.2.2 any
    exact ⟨i, by omega, other⟩

theorem residue_complete {header : Header} {w i : Nat} {mbs : Array MbHeader} {known out : Array Residue} {d e : Decoder} (old : ∀ r ∈ known, Complete r)
    (h : readResidue header w mbs known i d = .ok (out, e)) : ∀ r ∈ out, Complete r := by
  unfold readResidue at h
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · simp at h
  next r hr =>
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  rw [← h.1]
  intro x hx
  rcases Array.mem_push.mp hx with hx | rfl
  · exact old x hx
  · unfold given at hr
    split at hr
    · exact data_complete hr
    · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq] at hr
      rw [← hr]
      exact complete_empty _

theorem row_complete {header : Header} {w y : Nat} {mbs : Array MbHeader} {known : Array Residue} {d : Decoder} (old : ∀ r ∈ known, Complete r) :
    ∀ n, ∀ {out : Array Residue} {e : Decoder}, (List.range n).foldlM (fun known x => readResidue header w mbs known (y * w + x)) known d = .ok (out, e) → ∀ r ∈ out, Complete r := by
  intro n
  induction n with
  | zero =>
    intro out e h
    simp only [List.range_zero, List.foldlM_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
    exact old
  | succ n ih =>
    intro out e h
    obtain ⟨a, o, first, last⟩ := reads_last h
    exact residue_complete (ih first) last

theorem residues_complete {header : Header} {w : Nat} {mbs : Array MbHeader} {partitions : Array Decoder} :
    ∀ {h : Nat} {out : Array Residue}, readResidues header w h mbs partitions = .ok out → ∀ r ∈ out, Complete r := by
  intro h
  induction h with
  | zero =>
    intro out e
    simp only [readResidues, List.range_zero, List.foldlM_nil, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at e
    rw [← e]
    intro r hr
    simp at hr
  | succ h ih =>
    intro out e
    unfold readResidues at e
    simp only [bind, Except.bind] at e
    split at e
    · simp at e
    next all hall =>
    simp only [pure, Except.pure, Except.ok.injEq] at e
    obtain ⟨a, first, last⟩ := does_last hall
    have old : ∀ r ∈ a.1, Complete r := ih (by
      unfold readResidues
      simp only [bind, Except.bind]
      rw [first]
      rfl)
    simp only [StateT.run] at last
    split at last
    · simp at last
    next r hr =>
    simp only [pure, Except.pure, Except.ok.injEq] at last
    rw [← e, ← last]
    exact row_complete old w hr

theorem frame_complete {f : File} {t : Tag} {frame : Frame} (e : readFrame f t = .ok frame) (i : Nat) (hi : i < frame.residues.size) : Complete frame.residues[i]! := by
  have all : ∀ r ∈ frame.residues, Complete r := by
    unfold readFrame at e
    simp only [bind, Except.bind] at e
    repeat (first | (split at e; · simp at e))
    next out hout =>
    simp only [pure, Except.pure, Except.ok.injEq] at e
    subst e
    exact residues_complete hout
  rw [getElem!_pos frame.residues i hi]
  exact all _ (Array.getElem_mem hi)

end Kotsubu.Spec.Vp8.Drawn
