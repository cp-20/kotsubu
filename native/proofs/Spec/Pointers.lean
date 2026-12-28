import Spec.Loop

/-! # Pointers and vectors of C functions

What lean.mjs makes of pointers that are more than the name of an array. The proofs of the same functions with CBMC show that
each one stays inside of its array, so it doesn't matter what is outside. -/

namespace Kotsubu.Spec

/-- The bytes of the arrays to which pointers in structures point. Each such array has a number, and the memory that comes from
functions which only have a promise is number 0. -/
abbrev Memory := Nat → Int → Nat

/-- A place in one of these arrays -/
structure Pointer where
  block : Nat
  place : Int
  null : Bool := false
  deriving Repr, DecidableEq, Inhabited

namespace Pointer

def nowhere : Pointer := ⟨0, 0, true⟩

def move (p : Pointer) (n : Int) : Pointer := { p with place := p.place + n }

def read (p : Pointer) (memory : Memory) (n : Int) : Nat := memory p.block (p.place + n)

/-- Write a number with so many bytes. The lowest one comes first. -/
def store (p : Pointer) (memory : Memory) (bytes x : Nat) : Memory := fun block i =>
  if block = p.block ∧ p.place ≤ i ∧ i < p.place + bytes then x >>> (8 * (i - p.place).toNat) % 256 else memory block i

end Pointer

/-- An array of zeros -/
def Memory.clear (memory : Memory) (block : Nat) : Memory := fun b i => if b = block then 0 else memory b i

/-- A place in an array that nobody changes. A function can look at places in front of it. -/
structure View where
  numbers : Nat → Nat
  place : Int
  deriving Inhabited

namespace View

def move (v : View) (n : Int) : View := { v with place := v.place + n }

def get (v : View) (n : Int) : Nat := v.numbers (v.place + n).toNat

end View

/-! ## Vectors of four numbers with 32 bits -/

abbrev Four := Nat → Nat

namespace Four

/-- wasm_i32x4_ne -/
def differ (a b : Four) : Four := fun i => if a i = b i then 0 else 2 ^ 32 - 1

/-- wasm_i32x4_bitmask -/
def mask (a : Four) : Nat := a 0 >>> 31 + 2 * (a 1 >>> 31) + 4 * (a 2 >>> 31) + 8 * (a 3 >>> 31)

end Four

/-- The number of zeros below the lowest one of so many bits. In C, x isn't 0. -/
def trailingZeros (bits x : Nat) : Nat := Nat.log2 (x &&& (2 ^ bits - x))

/-- A number with so many bits whose upper n bits became the lowest ones -/
def rolled (bits x n : Nat) : Nat := (x <<< n) % 2 ^ bits ||| x >>> (bits - n)

/-- Some numbers of an array as one, as memcpy() makes it. The first one is the lowest part. -/
def partsOf (bits : Nat) : (count : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | count + 1, a => a 0 % 2 ^ bits + 2 ^ bits * partsOf bits count (fun i => a (i + 1))

/-- The number that begins with byte n of an array, if one does -/
def atByte (size : Nat) (a : Nat → Nat) (n : Nat) : Nat := if n % size = 0 then a (n / size) else unknown "a number between two others"

end Kotsubu.Spec
