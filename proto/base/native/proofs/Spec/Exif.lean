import Spec.Basic

/-! # The orientation in EXIF data

A camera doesn't turn the pixels when somebody holds it on its side. It writes
down how to turn the picture instead (Exif 2.32, 4.6.4, tag 274). JPEG, PNG and
WebP files can all have this data, which is a small TIFF file. -/

namespace Kotsubu.Spec

/-- The orientation, from 1 to 8. Data that has none, or that nobody can read,
    doesn't damage a picture: then it is 1, which means that it isn't turned. -/
def exifOrientation (f : File) : Nat :=
  let found : Read (Option Nat) := do
    -- TIFF 6.0, section 2: the order of the bytes in all numbers, then 42
    let number ← if hasAt f 0 (ascii "MM" ++ [0, 42]) then pure (big f)
      else if hasAt f 0 (ascii "II" ++ [42, 0]) then pure (little f)
      else .error (.damaged "EXIF data is a TIFF file")
    -- The first directory has entries of 12 bytes: tag, type, count and value.
    let directory ← number 4 4
    let count ← number directory 2
    (List.range count).findSomeM? fun k => do
      let entry := directory + 2 + 12 * k
      let _ ← part f entry 12
      -- Type 3 is a number with 16 bits.
      if (← number entry 2) = 274 ∧ (← number (entry + 2) 2) = 3 ∧ (← number (entry + 4) 4) = 1
      then return some (← number (entry + 8) 2)
      else return none
  match found with
  | .ok (some n) => if 1 ≤ n ∧ n ≤ 8 then n else 1
  | _ => 1

end Kotsubu.Spec
