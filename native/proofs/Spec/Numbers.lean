import Spec.Basic

/-! # Numbers with fractions

All values are rational numbers. Irrational ones, like cosines, are rounded to
64 bits behind the point, and right up to the last ones. Compared to the
tolerances in these definitions, that is nothing. -/

namespace Kotsubu.Spec

/-- The nearest multiple of 2^-64. It keeps the results of long calculations
    short. -/
def short (x : Rat) : Rat := mkRat (x * 2 ^ 64 + 1 / 2).floor (2 ^ 64)

def distance (a b : Rat) : Rat := if a ≤ b then b - a else a - b

def clamp (low high x : Rat) : Rat := max low (min high x)

def total (values : List Rat) : Rat := values.foldl (· + ·) 0

/-- The nearest one of the levels from 0 to 255, and the larger one of two -/
def nearest (x : Rat) : UInt8 := .ofNat (clamp 0 255 x + 1 / 2).floor.toNat

def pi : Rat := 3.14159265358979323846264338327950288420

/-- first + first · f(1) + first · f(1) · f(2) + ..., with n + 1 terms -/
def series (first : Rat) (f : Nat → Rat) (n : Nat) : Rat :=
  let rec go : Nat → Nat → Rat → Rat → Rat
    | 0, _, term, sum => sum + term
    | n + 1, k, term, sum => go n (k + 1) (short (term * f k)) (sum + term)
  go n 1 first 0

/-- x - x³ / 3! + x⁵ / 5! - ..., after leaving out whole turns -/
def sine (x : Rat) : Rat :=
  let x := short (x - 2 * pi * (x / (2 * pi) + 1 / 2).floor)
  series x (fun k => -x * x / (2 * k * (2 * k + 1))) 16

def cosine (x : Rat) : Rat := sine (x + pi / 2)

/-- eˣ: 2ⁿ · (1 + r + r² / 2! + ...) for r = x - n · ln 2, which is at most 0.35 -/
def exponential (x : Rat) : Rat :=
  let half : Rat := 0.6931471805599453094172321214581765680755
  let n := (x / half + 1 / 2).floor
  short ((2 : Rat) ^ n * series 1 (fun k => (x - n * half) / k) 20)

/-- ln x for x > 0: 2 (z + z³ / 3 + z⁵ / 5 + ...) for z = (x - 1) / (x + 1),
    after dividing by a power of two -/
def logarithm (x : Rat) : Rat :=
  let half (x : Rat) : Rat :=
    let z := short ((x - 1) / (x + 1))
    2 * total ((List.range 40).map fun (k : Nat) => short (z ^ (2 * k + 1) / (2 * k + 1)))
  let n : Int := Nat.log2 x.num.toNat - Nat.log2 x.den
  short (half (x / (2 : Rat) ^ n) + n * half 2)

/-- xʸ for x ≥ 0 -/
def power (x y : Rat) : Rat := if x ≤ 0 then 0 else exponential (y * logarithm x)

#guard distance (sine (pi / 6)) (1 / 2) < 1 / 10 ^ 18
#guard distance (sine (-9 * pi / 2)) (-1) < 1 / 10 ^ 18
#guard distance (cosine (pi / 3)) (1 / 2) < 1 / 10 ^ 18
#guard distance (cosine (100 * pi)) 1 < 1 / 10 ^ 17
#guard distance (exponential 1) 2.718281828459045235360 < 1 / 10 ^ 17
#guard distance (exponential 10) 22026.465794806716516958 < 1 / 10 ^ 13
#guard distance (exponential (-2048)) 0 < 1 / 10 ^ 18
#guard distance (logarithm 10) 2.302585092994045684017 < 1 / 10 ^ 17
#guard distance (power (1 / 9) (1 / 2)) (1 / 3) < 1 / 10 ^ 17
#guard distance (power (1 / 255) 2.2) 0.000005077051900661759 < 1 / 10 ^ 17

end Kotsubu.Spec
