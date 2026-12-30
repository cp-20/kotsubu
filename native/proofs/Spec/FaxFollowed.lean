/-! # What native/proofs/memory/fax-words.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Fax.Followed

def codes : Array (Array Nat) := #[#[309, 71, 23, 24, 27, 28, 30, 31, 51, 52, 39, 40, 72, 67, 116, 117, 106, 107, 167, 140, 136, 151, 131, 132, 168, 171, 147, 164, 152, 258, 259, 282, 283, 274, 275, 276, 277, 278, 279, 296, 297, 298, 299, 300, 301, 260, 261, 266, 267, 338, 339, 340, 341, 292, 293, 344, 345, 346, 347, 330, 331, 306, 307, 308, 59, 50, 87, 183, 310, 311, 356, 357, 360, 359, 716, 717, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731, 664, 665, 666, 88, 667], #[1079, 10, 7, 6, 11, 19, 18, 35, 69, 68, 132, 133, 135, 260, 263, 536, 1047, 1048, 1032, 2151, 2152, 2156, 2103, 2088, 2071, 2072, 4298, 4299, 4300, 4301, 4200, 4201, 4202, 4203, 4306, 4307, 4308, 4309, 4310, 4311, 4204, 4205, 4314, 4315, 4180, 4181, 4182, 4183, 4196, 4197, 4178, 4179, 4132, 4151, 4152, 4135, 4136, 4184, 4185, 4139, 4140, 4186, 4198, 4199, 1039, 4296, 4297, 4187, 4147, 4148, 4149, 8300, 8301, 8266, 8267, 8268, 8269, 8306, 8307, 8308, 8309, 8310, 8311, 8274, 8275, 8276, 8277, 8282, 8283, 8292, 8293]]

def longCodes : Array Nat := #[2056, 2060, 2061, 4114, 4115, 4116, 4117, 4118, 4119, 4124, 4125, 4126, 4127]

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- fax_word() -/
def faxWord (any : Any) (s : State) (color : Nat) (i : Nat) : Nat :=
  ((if (decide (i < 91)) then codes[color]![i]! else longCodes[((i + (2 ^ 32 - 91)) % 2 ^ 32)]!) : Nat)

/-- fax_run() -/
def faxRun (any : Any) (s : State) (i : Nat) : Nat :=
  ((if (decide (i < 64)) then i else ((((i + (2 ^ 32 - 63)) % 2 ^ 32) * 64) % 2 ^ 32)) : Nat)

/-- fax_entry() -/
def faxEntry (any : Any) (s : State) (run : Nat) (n : Nat) : Nat :=
  ((((16 * run) % 2 ^ 32) + n) % 2 ^ 32)

/-- fax_prefix() -/
def faxPrefix (any : Any) (s : State) (key : Nat) (n : Nat) : Nat :=
  ((((1 <<< n) % 2 ^ 32) + (key >>> ((13 + (2 ^ 32 - n)) % 2 ^ 32))) % 2 ^ 32)

/-- fax_action() -/
def faxAction (any : Any) (s : State) (key : Nat) : Nat :=
  ((if (decide (key ≥ 64)) then 49 else ((if (decide (key ≥ 48)) then 67 else ((if (decide (key ≥ 32)) then 35 else ((if (decide (key ≥ 16)) then 115 else ((if (decide (key ≥ 8)) then 132 else ((if (decide (key ≥ 6)) then 86 else ((if (decide (key ≥ 4)) then 22 else ((if (key == 3) then 103 else ((if (key == 2) then 7 else 0) : Nat)) : Nat)) : Nat)) : Nat)) : Nat)) : Nat)) : Nat)) : Nat)) : Nat)

end Kotsubu.Spec.Fax.Followed
