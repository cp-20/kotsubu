import Spec.JpegScans
import Spec.JpegWavesFollowed

/-! # Where the coefficients of a JPEG file belong in memory

native/proofs/memory/jpeg-waves.h has the order of the levels in a file for the proofs of the reader.
Here, it's the one of the definition, and each level has a place of its own. CBMC proves that the
tables of the reader have the same places, for the squares of all sizes. -/

namespace Kotsubu.Spec.Jpeg.WavesFollowed

/-- The figure in C is figure A.6. -/
theorem same_order : jpegWaves = zigzag := rfl

theorem levels_right (any : Any) (s : State) (wave : Nat) : jpegSaysLevel any s wave = (zigzag[wave]! : Nat) := by
  simp [jpegSaysLevel, same_order]

/-- Each level belongs to a wave. So what holds for any wave holds for all levels. -/
theorem each_level : ∀ k, k < 64 → ∃ wave, wave < 64 ∧ zigzag[wave]! = k := by decide +kernel

/-- For a square with 1, 2, 4 or 8 rows, the coefficient in this row and column is at this byte. The others get 0. -/
theorem places_right (any : Any) (s : State) : ∀ scale, scale < 4 → ∀ row, row < 8 → ∀ column, column < 8 →
    jpegSaysPlace any s ((2 ^ scale : Nat) : Int) ((8 * row + column : Nat) : Int) =
      ((if row < 2 ^ scale ∧ column < 2 ^ scale then 2 * (2 ^ scale * column + row) else 0 : Nat) : Int) :=
  (by decide +kernel : ∀ scale, scale < 4 → ∀ row, row < 8 → ∀ column, column < 8 →
    jpegSaysPlace default default ((2 ^ scale : Nat) : Int) ((8 * row + column : Nat) : Int) =
      ((if row < 2 ^ scale ∧ column < 2 ^ scale then 2 * (2 ^ scale * column + row) else 0 : Nat) : Int))

end Kotsubu.Spec.Jpeg.WavesFollowed
