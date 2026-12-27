/-! # What native/proofs/memory/webp-written.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Webp.WrittenFollowed

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- webp_writes_canvas() -/
def webpWritesCanvas (any : Any) (s : State) (i : Nat) (size : Nat) (flags : Nat) (w : Nat) (h : Nat) : Nat :=
  ((if (decide (i < 4)) then ((if (i == 0) then 82 else ((if (i == 1) then 73 else ((if (i == 2) then 70 else 70) : Nat)) : Nat)) : Nat) else ((if (decide (i < 8)) then ((((size + (2 ^ 32 - 8)) % 2 ^ 32) >>> ((8 * ((i + (2 ^ 32 - 4)) % 2 ^ 32)) % 2 ^ 32)) &&& 255) else ((if (decide (i < 12)) then ((if (((i + (2 ^ 32 - 8)) % 2 ^ 32) == 0) then 87 else ((if (((i + (2 ^ 32 - 8)) % 2 ^ 32) == 1) then 69 else ((if (((i + (2 ^ 32 - 8)) % 2 ^ 32) == 2) then 66 else 80) : Nat)) : Nat)) : Nat) else ((if (decide (i < 16)) then ((if (((i + (2 ^ 32 - 12)) % 2 ^ 32) == 0) then 86 else ((if (((i + (2 ^ 32 - 12)) % 2 ^ 32) == 1) then 80 else ((if (((i + (2 ^ 32 - 12)) % 2 ^ 32) == 2) then 56 else 88) : Nat)) : Nat)) : Nat) else ((if (decide (i < 20)) then ((10 >>> ((8 * ((i + (2 ^ 32 - 16)) % 2 ^ 32)) % 2 ^ 32)) &&& 255) else ((if (decide (i < 24)) then ((flags >>> ((8 * ((i + (2 ^ 32 - 20)) % 2 ^ 32)) % 2 ^ 32)) &&& 255) else ((if (decide (i < 27)) then ((((w + (2 ^ 32 - 1)) % 2 ^ 32) >>> ((8 * ((i + (2 ^ 32 - 24)) % 2 ^ 32)) % 2 ^ 32)) &&& 255) else ((((h + (2 ^ 32 - 1)) % 2 ^ 32) >>> ((8 * ((i + (2 ^ 32 - 27)) % 2 ^ 32)) % 2 ^ 32)) &&& 255)) : Nat)) : Nat)) : Nat)) : Nat)) : Nat)) : Nat)) : Nat)

/-- webp_writes_profile() -/
def webpWritesProfile (any : Any) (s : State) (i : Nat) (size : Nat) : Nat :=
  ((if (decide (i < 4)) then ((if (i == 0) then 73 else ((if (i == 1) then 67 else ((if (i == 2) then 67 else 80) : Nat)) : Nat)) : Nat) else ((size >>> ((8 * ((i + (2 ^ 32 - 4)) % 2 ^ 32)) % 2 ^ 32)) &&& 255)) : Nat)

/-- webp_writes_plays() -/
def webpWritesPlays (any : Any) (s : State) (i : Nat) (background : Nat) (loops : Nat) : Nat :=
  ((if (decide (i < 4)) then ((if (i == 0) then 65 else ((if (i == 1) then 78 else ((if (i == 2) then 73 else 77) : Nat)) : Nat)) : Nat) else ((if (decide (i < 8)) then ((6 >>> ((8 * ((i + (2 ^ 32 - 4)) % 2 ^ 32)) % 2 ^ 32)) &&& 255) else ((if (decide (i < 12)) then ((background >>> ((8 * ((i + (2 ^ 32 - 8)) % 2 ^ 32)) % 2 ^ 32)) &&& 255) else ((loops >>> ((8 * ((i + (2 ^ 32 - 12)) % 2 ^ 32)) % 2 ^ 32)) &&& 255)) : Nat)) : Nat)) : Nat)

/-- webp_writes_frame() -/
def webpWritesFrame (any : Any) (s : State) (i : Nat) (x : Nat) (y : Nat) (w : Nat) (h : Nat) (time : Nat) (over : Nat) (size : Nat) : Nat :=
  ((if (decide (i < 4)) then ((if (i == 0) then 65 else ((if (i == 1) then 78 else ((if (i == 2) then 77 else 70) : Nat)) : Nat)) : Nat) else ((if (decide (i < 8)) then ((((16 + size) % 2 ^ 32) >>> ((8 * ((i + (2 ^ 32 - 4)) % 2 ^ 32)) % 2 ^ 32)) &&& 255) else ((if (decide (i < 11)) then (((x / 2) >>> ((8 * ((i + (2 ^ 32 - 8)) % 2 ^ 32)) % 2 ^ 32)) &&& 255) else ((if (decide (i < 14)) then (((y / 2) >>> ((8 * ((i + (2 ^ 32 - 11)) % 2 ^ 32)) % 2 ^ 32)) &&& 255) else ((if (decide (i < 17)) then ((((w + (2 ^ 32 - 1)) % 2 ^ 32) >>> ((8 * ((i + (2 ^ 32 - 14)) % 2 ^ 32)) % 2 ^ 32)) &&& 255) else ((if (decide (i < 20)) then ((((h + (2 ^ 32 - 1)) % 2 ^ 32) >>> ((8 * ((i + (2 ^ 32 - 17)) % 2 ^ 32)) % 2 ^ 32)) &&& 255) else ((if (decide (i < 23)) then ((time >>> ((8 * ((i + (2 ^ 32 - 20)) % 2 ^ 32)) % 2 ^ 32)) &&& 255) else ((if (over != 0) then 0 else 2) : Nat)) : Nat)) : Nat)) : Nat)) : Nat)) : Nat)) : Nat)) : Nat)

end Kotsubu.Spec.Webp.WrittenFollowed
