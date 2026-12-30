/-! # What native/proofs/memory/webp-cost.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Webp.CostFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- webp_cost_exact() -/
def webpCostExact (any : Any) (s : State) (offset : Nat) (size : Nat) (total : Nat) : Nat :=
  ((if (decide (((offset + size) % 2 ^ 64) ≤ total)) then size else 0) : Nat)

/-- webp_cost_frame() -/
def webpCostFrame (any : Any) (s : State) (written : Nat) (size : Nat) (profile : Nat) : Nat :=
  ((((((written + 24) % 2 ^ 64) + size) % 2 ^ 64) + profile) % 2 ^ 64)

end Kotsubu.Spec.Webp.CostFollowed
