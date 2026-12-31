import Spec.JpegMeanObserved

/-! # The exact words returned by a call of mean_tokens

Index the physical token array with the group number and its
local block number. Each observed field occupies one position,
so the real slice is the concatenation of the recorded words.
The vector lanes past that slice are immaterial. -/

namespace Kotsubu.Spec.Jpeg.MeanBuffer
open SequentialPredict SequentialStrip MeanObserved

def linked (xs : List Block) (tokens : List Nat) :=
  ∀ k, k < xs.length → ∃ b t, xs[k]? = some b ∧ tokens[k]? = some t ∧ b.raw = [t]

variable {xs : List Block} {tokens : List Nat} {p : State} {r : Source} {per w x y n j i : Nat}

theorem slice (seen : linked xs tokens) : tokens.take xs.length = xs.flatMap Block.raw := by
  induction xs generalizing tokens with
  | nil => simp
  | cons b xs ih =>
    obtain ⟨first, t, here, headWord, raw⟩ := seen 0 (by simp)
    obtain rfl : b = first := Option.some.inj here
    cases tokens with
    | nil => contradiction
    | cons u tokens =>
      obtain rfl : u = t := Option.some.inj headWord
      have tail : linked xs tokens := fun k hk => seen (k + 1) (Nat.succ_lt_succ hk)
      rw [List.length_cons, List.take_succ_cons, List.flatMap_cons, raw, ih tail]
      rfl

theorem enough (seen : linked xs tokens) : xs.length ≤ tokens.length := by
  apply Nat.le_of_not_lt
  intro wrong
  obtain ⟨_, t, _, here, _⟩ := seen tokens.length wrong
  simp at here

theorem position (r : Source) (x y w : Nat) (group : j < n) (inside : i < per * per + 2) :
    (MeanChunk.row r per w x y n)[j * (per * per + 2) + i]? =
      some (sourceBlock r per w (x + j) y i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [MeanChunk.row]
    by_cases small : j < n
    · have bound := Nat.mul_le_mul_right (per * per + 2) small
      rw [Nat.succ_mul] at bound
      rw [List.getElem?_append_left (by rw [MeanChunk.count]; omega)]
      exact ih small
    · obtain rfl : j = n := by omega
      rw [List.getElem?_append_right (by rw [MeanChunk.count]; omega),
        MeanChunk.count, Nat.add_sub_cancel_left, emit, List.getElem?_map, List.getElem?_range inside]
      rfl

theorem links (size : per = 1 ∨ per = 2) (old : within p) (room : bounded r per w x y n)
    (seen : wrote p r per w x y n tokens) : linked (MeanChunk.row r per w x y n) tokens := by
  intro k bound
  rw [MeanChunk.count] at bound
  let width := per * per + 2
  have group : k / width < n := (Nat.div_lt_iff_lt_mul (by unfold width; omega)).mpr bound
  have inside : k % width < width := Nat.mod_lt _ (by unfold width; omega)
  have index : k / width * width + k % width = k := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  obtain ⟨t, here, raw⟩ := (field size old room seen group inside).2
  have block := position r x y w group (per := per) inside
  change tokens[k / width * width + k % width]? = some t at here
  change (MeanChunk.row r per w x y n)[k / width * width + k % width]? = _ at block
  rw [index] at here block
  exact ⟨_, t, block, here, raw⟩

theorem physical (size : per = 1 ∨ per = 2) (old : within p) (room : bounded r per w x y n)
    (seen : wrote p r per w x y n tokens) :
    n * (per * per + 2) ≤ tokens.length ∧
      tokens.take (n * (per * per + 2)) = (MeanChunk.row r per w x y n).flatMap Block.raw := by
  have rel := links size old room seen
  rw [← MeanChunk.count r per w x y n]
  exact ⟨enough rel, slice rel⟩
/-- info: 'Kotsubu.Spec.Jpeg.MeanBuffer.slice' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms slice

/-- info: 'Kotsubu.Spec.Jpeg.MeanBuffer.enough' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms enough

/-- info: 'Kotsubu.Spec.Jpeg.MeanBuffer.position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms position

/-- info: 'Kotsubu.Spec.Jpeg.MeanBuffer.links' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms links

/-- info: 'Kotsubu.Spec.Jpeg.MeanBuffer.physical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms physical

end Kotsubu.Spec.Jpeg.MeanBuffer
