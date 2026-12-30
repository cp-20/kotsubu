import Spec.JpegTerms

/-- Print the definitions that `native/test/definitions.mjs` compares with the formulas for z3. -/
def main : IO Unit :=
  for (name, text) in Kotsubu.Spec.Terms.jpeg ++ Kotsubu.Spec.Terms.all do
    IO.println s!"{name}\n{text}\n"
