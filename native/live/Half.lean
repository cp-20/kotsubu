import Std

/- Equalities used in the Wasm SIMD path in half_area_row.
   All components are nonnegative integers. The bound on the sum is
   independent of image content and of the two channel positions. -/
namespace Proxy.Half

def scalar (s : Nat) := (255 * s + 4) / 8
def pair (s : Nat) := 32 * s - (s + 3) / 8
def rounded (p q : Nat) := (pair p + pair q + 1) / 2
def plusOne (p q : Nat) := 4 * rounded p q + 128
def simd (p q : Nat) := (plusOne p q + plusOne p q / 256) / 256

theorem pair_eq (s : Nat) : pair s = scalar s := by
  unfold pair scalar
  omega

theorem small_pair (s : Nat) (h : s ≤ 510) :
    (s + 3) / 8 ≤ 32 * s ∧ 32 * s < 65536 ∧
    s + 3 < 65536 ∧ pair s ≤ 16256 := by
  unfold pair
  omega

theorem exact_division (n : Nat) (lo : 0 < n) (hi : n ≤ 65152) :
    (n + n / 256) / 256 = (n - 1) / 255 := by
  omega

theorem bounds (p q : Nat) (hp : p ≤ 510) (hq : q ≤ 510) :
    0 < plusOne p q ∧ plusOne p q ≤ 65152 ∧
    plusOne p q + plusOne p q / 256 < 65536 ∧ simd p q ≤ 255 := by
  have a := small_pair p hp
  have b := small_pair q hq
  unfold simd plusOne rounded
  omega

theorem same_channel (p q : Nat) (hp : p ≤ 510) (hq : q ≤ 510) :
    simd p q = (4 * ((scalar p + scalar q + 1) / 2) + 127) / 255 := by
  have h := bounds p q hp hq
  unfold simd
  rw [exact_division _ h.1 h.2.1]
  unfold plusOne rounded
  rw [pair_eq, pair_eq]
  omega

-- A transparent block has no visible color and the original path fills zero.
-- For the opaque block the new code also computes the alpha lane this way.
theorem opaqueAlpha : simd 510 510 = 255 := by decide

end Proxy.Half
