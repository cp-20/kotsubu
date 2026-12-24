import Others

/- Everything in Claims.lean is proven. Lean would accept a proof with a gap, but
   tell its name here, together with the axioms that it uses. -/
theorem Kotsubu.proven : Claims.All where
  sizes := Proofs.sizes
  exact := Proofs.exact
  inPlace := Proofs.in_place
  allocation := Proofs.allocation
  memories := Proofs.memories
  movies := Proofs.movies
  smaller := Proofs.smaller
  dictionary := Proofs.dictionary

/-- info: 'Kotsubu.proven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Kotsubu.proven
