import Spec.JpegACUpdates

/-! # The one-token path for a run at the front of a JPEG block

An initial scan has room for eight extra bits. A refinement has
room for the entire run only when the provisional token is an end
with no corrections. Preserve an existing odd mark in either case. -/

namespace Kotsubu.Spec.Jpeg.ACRunUpdate

open ACNotes ACRecord ACUpdates RunToken

structure Cell where
  token : Nat
  odd : Bool

def code (m n : Nat) :=
  (Ends.size n <<< (Passes.shift m + 4)) ||| (n - (1 <<< Ends.size n))

def direct (m n t : Nat) :=
  decide (0 < n) && if m = 1 then decide (n ≤ 511) else decide (t / 2 ^ 23 = 256)

def change (m n : Nat) (v : Cell) : Cell :=
  if direct m n v.token then ⟨code m n, v.odd⟩ else ⟨v.token, true⟩

theorem size {m n} (nonzero : 0 < n) (fits : allowed m n) :
    Ends.size n < Passes.shift m + 1 ∧ Ends.size n ≤ 14 := by
  have small := (Ends.category (n := 15) nonzero).mpr (by unfold allowed at fits; omega)
  rcases fits with ⟨rfl, short⟩ | ⟨rfl, _⟩
  · have bound := (Ends.short nonzero).mpr short
    change Ends.size n ≤ 8 at bound
    change Ends.size n < 8 + 1 ∧ _
    omega
  · change Ends.size n < 23 + 1 ∧ _
    omega

theorem encoded {m n} (nonzero : 0 < n) (fits : allowed m n) : says m (code m n) n := by
  obtain ⟨small, bound⟩ := size nonzero fits
  obtain ⟨low, back⟩ := Ends.restored nonzero
  change (Ends.payload n).value < 2 ^ Ends.size n at low
  change 2 ^ Ends.size n + (Ends.payload n).value = n at back
  have room : (Ends.payload n).value < base m :=
    Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) (by omega))
  have val : code m n = Ends.size n * base m + (Ends.payload n).value := by
    change ((Ends.size n <<< (Passes.shift m + 4)) ||| (Ends.payload n).value) = _
    rw [← Nat.shiftLeft_add_eq_or_of_lt room, Nat.shiftLeft_eq]
    rfl
  have div : width m (code m n) = Ends.size n := by
    rw [width, val]
    rcases fits with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · rw [layouts.1] at room ⊢; omega
    · rw [layouts.2] at room ⊢; omega
  have modEq : tail m (code m n) = (Ends.payload n).value := by
    rw [tail, val, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt room]
  unfold says
  rw [div, modEq]
  exact ⟨by omega, low, back⟩

theorem initial (n t : Nat) : direct 1 n t = true ↔ 1 ≤ n ∧ n < 512 := by
  simp [direct]
  omega

theorem refinement (n t : Nat) :
    direct 2 n t = true ↔ 0 < n ∧ 256 * 2 ^ 23 ≤ t ∧ t < 257 * 2 ^ 23 := by
  simp [direct]
  omega

theorem mark (m n : Nat) (v : Cell) : (change m n v).odd = (v.odd || !direct m n v.token) := by
  cases h : direct m n v.token <;> simp [change, h]

theorem replaced {m n : Nat} {v : Cell} (ok : direct m n v.token)
    (mode : m = 1 ∨ m = 2) (bound : n ≤ 32767) :
    let t := (change m n v).token
    says m t n ∧ Events.fits m [input n] ∧ TokenBuffer.value m (input n) = t := by
  obtain ⟨positive, fits⟩ : 0 < n ∧ allowed m n := by
    rcases mode with rfl | rfl
    · have room := (initial _ _).mp ok
      exact ⟨by omega, .inl ⟨rfl, by omega⟩⟩
    · exact ⟨((refinement _ _).mp ok).1, .inr ⟨rfl, bound⟩⟩
  have h := encoded positive fits
  simp only [change, ok, ↓reduceIte]
  exact ⟨h, full h fits, packed h⟩

theorem atEnd (m : Nat) (v : Cell) (run : Nat)
    (left : List Block) (b : Block) (right : List Block)
    (has : 0 < b.signs) (few : (left ++ b :: right).length ≤ 32)
    (fit : ∀ a ∈ left ++ b :: right, a.signs ≤ 63) :
    let t := walk (beginAt run) left
    let records := notes (beginAt run) (left ++ b :: right)
    let after := visit (change m) t.index v records
    after.token = (if needed t && direct m t.pending v.token then code m t.pending else v.token) ∧
      after.odd = (v.odd || (needed t && !direct m t.pending v.token)) := by
  have result := effect (change m) v run left b right has few fit 0 (Nat.zero_le _)
  simp only [Nat.add_zero, eq_self, true_and] at result
  dsimp only
  rw [result]
  cases n : needed (walk (beginAt run) left)
  · simp
  · cases d : direct m (walk (beginAt run) left).pending v.token <;> simp [change, d]

/-- info: 'Kotsubu.Spec.Jpeg.ACRunUpdate.size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms size

/-- info: 'Kotsubu.Spec.Jpeg.ACRunUpdate.encoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms encoded

/-- info: 'Kotsubu.Spec.Jpeg.ACRunUpdate.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms initial

/-- info: 'Kotsubu.Spec.Jpeg.ACRunUpdate.refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refinement

/-- info: 'Kotsubu.Spec.Jpeg.ACRunUpdate.mark' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms mark

/-- info: 'Kotsubu.Spec.Jpeg.ACRunUpdate.replaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms replaced

/-- info: 'Kotsubu.Spec.Jpeg.ACRunUpdate.atEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms atEnd

end Kotsubu.Spec.Jpeg.ACRunUpdate
