import Spec.JpegFragments
import Spec.JpegSigned
import Spec.JpegEnds

/-! # Forming a JPEG scan from coefficients and end runs

Build the logical inputs to put_level, put_run and run_token.
Prove the layout requirements for every part, including the raw
token after an amplitude longer than the available field. The AC
tokens of a single-component first scan use the first table. -/

namespace Kotsubu.Spec.Jpeg.Events
open Writer HeaderNames Fragments

def fits (mode : Nat) (xs : List Input) : Prop :=
  ∀ t ∈ xs, t.payload < 2 ^ t.meaning.plain ∧
    (∃ n, Fields.Shape mode t.kind t.meaning n) ∧ (mode = 1 → t.kind < 256)

theorem append {mode xs ys} (a : fits mode xs) (b : fits mode ys) : fits mode (xs ++ ys) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (a t) (b t)

theorem parts {mode p k table symbol : Nat} {w : Word} (clean : w.Clean)
    (shape : Fields.Shape mode k ⟨table, symbol, min w.size p⟩ 0)
    (small : mode = 1 → k < 256)
    (more : p < w.size → (mode = 1 ∨ mode = 2 ∨ mode = 3) ∧
      w.size - p ≤ (if mode = 1 then 8 else if mode = 2 then 16 else 7)) :
    fits mode (put p k table symbol w) := by
  obtain ⟨one, two⟩ := Fragments.clean p clean
  intro t ht
  rcases List.mem_cons.mp ht with rfl | tail
  · exact ⟨one, ⟨0, shape⟩, small⟩
  split at tail
  next h =>
    obtain rfl := List.mem_singleton.mp tail
    obtain ⟨which, room⟩ := more h
    refine ⟨two, ⟨0, Fields.Shape.raw which (Nat.sub_pos_of_lt h) room⟩, ?_⟩
    intro single
    simp [single] at room
    simp [raw, last, Kinds.token]
    omega
  next => contradiction

def amplitude (v : Int) : Word := ⟨Signed.width v, Signed.masked v⟩

theorem clean {v : Int} (h : v.natAbs < 2048) : (amplitude v).Clean :=
  (Signed.read v (by omega)).1

def dc (mode side : Nat) (v : Int) :=
  if mode = 0 then put 11 (16 * side + Signed.width v) side (Signed.width v) (amplitude v)
  else put 7 (Kinds.token side (Signed.width v) 11) side (Signed.width v) (amplitude v)

theorem dc_fits {mode side : Nat} {v : Int} (which : mode = 0 ∨ mode = 3)
    (component : side < 2) (bound : v.natAbs < 2048) : fits mode (dc mode side v) := by
  have n := (Signed.category v 11).mpr bound
  rcases which with rfl | rfl
  · rw [dc, ite_eq_left rfl, Nat.mul_comm 16 side]
    apply parts (clean bound) _ (by omega) (by simp [amplitude, n])
    simp only [amplitude, Nat.min_eq_left n]
    exact .dc component n
  · rw [dc, ite_eq_right (by decide : 3 ≠ 0)]
    have tag {x : Nat} (h : x = 11) : Fields.Shape 3 (Kinds.token side (Signed.width v) x)
        ⟨side, Signed.width v, min (Signed.width v) 7⟩ 0 := by
      rw [h]
      exact .mean component n
    refine parts (clean bound) (tag ?_) (by omega) (by simp [amplitude]; omega)
    decide

def ac (mode side z : Nat) (v : Int) :=
  put (if mode = 1 then 8 else 7) (Kinds.token side z (Signed.width v))
    (2 + side) (16 * z + Signed.width v) (amplitude v)

theorem ac_fits {mode side z : Nat} {v : Int}
    (which : mode = 1 ∧ side = 0 ∨ mode = 3 ∧ side < 2)
    (zeros : z < 16) (nonzero : v ≠ 0) (bound : v.natAbs < 1024) :
    fits mode (ac mode side z v) := by
  have n := (Signed.category v 10).mpr bound
  have positive : 0 < Signed.width v := by simp [Signed.width, nonzero]
  have ok := clean (v := v) (by omega)
  rcases which with ⟨rfl, rfl⟩ | ⟨rfl, side⟩
  · exact parts ok (Fields.Shape.first (side := 0) (by decide) zeros positive n)
      (by simp [Kinds.token]; omega) (by simp [amplitude]; omega)
  · exact parts ok (.whole side zeros positive n) (by omega) (by simp [amplitude]; omega)

def run (mode blocks : Nat) :=
  put (if mode = 1 then 8 else 16) (Ends.symbol blocks) 2 (Ends.symbol blocks) (Ends.payload blocks)

theorem run_fits {mode blocks : Nat} (which : mode = 1 ∨ mode = 2)
    (positive : 0 < blocks) (bound : blocks ≤ 32767) : fits mode (run mode blocks) := by
  have n := (Ends.category (n := 15) positive).mpr (by omega)
  have low := (Ends.name positive bound).2.2
  have exactName : Ends.symbol blocks = 16 * Ends.size blocks := by
    simp [Ends.symbol, Nat.shiftLeft_eq, Nat.mul_comm]
  unfold run
  apply parts (Ends.restored positive).1 _ (by omega)
  · intro _
    rcases which with rfl | rfl <;> simp [Ends.payload] <;> omega
  · rw [exactName]
    simpa [Kinds.token, Ends.payload] using
      (Fields.Shape.run (side := 0) (scan := mode) (by decide) n (by omega))
/-- info: 'Kotsubu.Spec.Jpeg.Events.append' depends on axioms: [propext] -/
#guard_msgs in #print axioms append

/-- info: 'Kotsubu.Spec.Jpeg.Events.parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms parts

/-- info: 'Kotsubu.Spec.Jpeg.Events.clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clean

/-- info: 'Kotsubu.Spec.Jpeg.Events.dc_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dc_fits

/-- info: 'Kotsubu.Spec.Jpeg.Events.ac_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ac_fits

/-- info: 'Kotsubu.Spec.Jpeg.Events.run_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_fits

end Kotsubu.Spec.Jpeg.Events
