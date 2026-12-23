import Geometry
import Memory

/- Writes rules from the other files as code. See scripts/test-native.sh, which
   also checks that the files in the repository are not older. -/
def main : List String → IO Unit
  | ["geometry.h"] => IO.print Proxy.Geometry.header
  | ["geometry.mjs"] => IO.print Proxy.Geometry.script
  | ["memory-plans.mjs"] => IO.print Proxy.Memory.script
  | _ => throw (IO.userError "Expected the name of a file")
