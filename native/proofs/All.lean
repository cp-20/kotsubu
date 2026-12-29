import Others
import Pieces

/- Everything in Claims.lean is proven. Lean would accept a proof with a gap, but
   tell its name here, together with the axioms that it uses. -/
theorem Kotsubu.proven : Claims.All where
  sizes := Proofs.sizes
  exact := Proofs.exact
  allocation := Proofs.allocation
  memories := Proofs.memories
  weights := Proofs.weights
  movies := Proofs.movies
  smaller := Proofs.smaller
  dictionary := Proofs.dictionary
  pieces := Proofs.pieces

/-- info: 'Kotsubu.proven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kotsubu.proven
