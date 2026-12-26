import Spec.Basic

/-! # What a successful read in the definitions says about its parts -/

namespace Kotsubu.Spec.ReadFacts

theorem get_at {f : File} {i : Nat} (inside : i < f.size) : f.get! i = f[i] := by
  change f.data[i]! = _
  rw [getElem!_pos _ _ (by simpa using inside)]
  rfl

theorem bind_ok {m : Read α} {next : α → Read β} {b : β} :
    (m >>= next) = .ok b ↔ ∃ a, m = .ok a ∧ next a = .ok b := by
  cases m <;> simp [Bind.bind, Except.bind]

theorem rule_ok {name : String} {b : Bool} {next : Unit → Read α} {x : α} :
    (rule name b >>= next) = .ok x ↔ b ∧ next () = .ok x := by
  cases b <;> simp [rule, Bind.bind, Except.bind]

theorem supported_ok {name : String} {b : Bool} {next : Unit → Read α} {x : α} :
    (supported name b >>= next) = .ok x ↔ b ∧ next () = .ok x := by
  cases b <;> simp [supported, Bind.bind, Except.bind]

theorem pure_ok {a b : α} : (pure a : Read α) = .ok b ↔ a = b := by
  exact Except.ok.injEq a b |>.to_iff

theorem byte_ok {f : File} {i : Nat} {next : Nat → Read α} {x : α} :
    (byte f i >>= next) = .ok x ↔ i < f.size ∧ next (f.get! i).toNat = .ok x := by
  by_cases h : i < f.size
  · simp [byte, h, get_at h, Bind.bind, Except.bind]
  · simp [byte, h, Bind.bind, Except.bind]

theorem part_ok {f : File} {i n : Nat} {next : File → Read α} {x : α} :
    (part f i n >>= next) = .ok x ↔ i + n ≤ f.size ∧ next (f.extract i (i + n)) = .ok x := by
  simp [part, rule_ok]

end Kotsubu.Spec.ReadFacts
