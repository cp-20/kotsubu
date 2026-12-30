/-! # What native/proofs/memory/jpeg-tables.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Jpeg.TablesFollowed

def jpegTypical : Array Nat := #[0, 0, 1, 5, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 16, 0, 2, 1, 3, 3, 2, 4, 3, 5, 5, 4, 4, 0, 0, 1, 125, 1, 2, 3, 0, 4, 17, 5, 18, 33, 49, 65, 6, 19, 81, 97, 7, 34, 113, 20, 50, 129, 145, 161, 8, 35, 66, 177, 193, 21, 82, 209, 240, 36, 51, 98, 114, 130, 9, 10, 22, 23, 24, 25, 26, 37, 38, 39, 40, 41, 42, 52, 53, 54, 55, 56, 57, 58, 67, 68, 69, 70, 71, 72, 73, 74, 83, 84, 85, 86, 87, 88, 89, 90, 99, 100, 101, 102, 103, 104, 105, 106, 115, 116, 117, 118, 119, 120, 121, 122, 131, 132, 133, 134, 135, 136, 137, 138, 146, 147, 148, 149, 150, 151, 152, 153, 154, 162, 163, 164, 165, 166, 167, 168, 169, 170, 178, 179, 180, 181, 182, 183, 184, 185, 186, 194, 195, 196, 197, 198, 199, 200, 201, 202, 210, 211, 212, 213, 214, 215, 216, 217, 218, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 1, 0, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 17, 0, 2, 1, 2, 4, 4, 3, 4, 7, 5, 4, 4, 0, 1, 2, 119, 0, 1, 2, 3, 17, 4, 5, 33, 49, 6, 18, 65, 81, 7, 97, 113, 19, 34, 50, 129, 8, 20, 66, 145, 161, 177, 193, 9, 35, 51, 82, 240, 21, 98, 114, 209, 10, 22, 36, 52, 225, 37, 241, 23, 24, 25, 26, 38, 39, 40, 41, 42, 53, 54, 55, 56, 57, 58, 67, 68, 69, 70, 71, 72, 73, 74, 83, 84, 85, 86, 87, 88, 89, 90, 99, 100, 101, 102, 103, 104, 105, 106, 115, 116, 117, 118, 119, 120, 121, 122, 130, 131, 132, 133, 134, 135, 136, 137, 138, 146, 147, 148, 149, 150, 151, 152, 153, 154, 162, 163, 164, 165, 166, 167, 168, 169, 170, 178, 179, 180, 181, 182, 183, 184, 185, 186, 194, 195, 196, 197, 198, 199, 200, 201, 202, 210, 211, 212, 213, 214, 215, 216, 217, 218, 226, 227, 228, 229, 230, 231, 232, 233, 234, 242, 243, 244, 245, 246, 247, 248, 249, 250]

structure SaidDqt where
  «at» : Nat
  known : Int
  step : Int
  begun : Int
  kept : Int
  first : Int
  low : Int
  wrong : Int
  deriving Repr, DecidableEq, Inhabited

structure SaidDht where
  «at» : Nat
  known : Int
  count : Int
  all : Int
  value : Int
  wrong : Int
  deriving Repr, DecidableEq, Inhabited

structure State where
  saidDqt : SaidDqt
  saidDht : SaidDht
  deriving Inhabited

structure Any where
  steps : Int
  level : Int
  component : Int
  codes : Int
  bits : Int
  value : Int
  deriving Inhabited

/-- jpeg_says_tables() -/
def jpegSaysTables (any : Any) (s : State) : State :=
  let s := { s with saidDqt.«at» := 0 }
  s

/-- jpeg_says_table() -/
def jpegSaysTable (any : Any) (s : State) (data : Nat → Nat) (n : Nat) : State :=
  if (s.saidDqt.wrong != 0) then
    s
  else
    let size : Nat := (((((data s.saidDqt.«at») : Nat) : Int) >>> 4) % 2 ^ 32).toNat
    let number : Nat := ((Int.bmod (((((((data s.saidDqt.«at») : Nat) : Int) % 2 ^ 32).toNat &&& 15) : Nat) : Int) (2 ^ 32)) % 2 ^ 32).toNat
    let «from» : Nat := ((s.saidDqt.«at» + 1) % 2 ^ 32)
    let left : Nat := ((n + (2 ^ 32 - «from»)) % 2 ^ 32)
    if (((decide (size > 1)) || (decide (number > 3))) || (decide (left < (((if (size != 0) then 128 else 64) : Int) % 2 ^ 32).toNat))) then
      let s := { s with saidDqt.wrong := 1 }
      s
    else
      let s := if ((number == (any.steps % 2 ^ 32).toNat) && (decide ((any.level % 2 ^ 32).toNat < 64))) then
          let s := { s with saidDqt.known := 1 }
          let s := { s with saidDqt.step := ((if (size != 0) then (((((data ((«from» + ((2 * (any.level % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32)) : Nat) : Int) * 256) + (((data ((((«from» + ((2 * (any.level % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32) + 1) % 2 ^ 32)) : Nat) : Int)) else (((data ((«from» + (any.level % 2 ^ 32).toNat) % 2 ^ 32)) : Nat) : Int)) : Int) }
          s
        else
          s
      let s := { s with saidDqt.«at» := ((«from» + (((if (size != 0) then 128 else 64) : Int) % 2 ^ 32).toNat) % 2 ^ 32) }
      s

/-- jpeg_says_frame() -/
def jpegSaysFrame (any : Any) (s : State) : State :=
  let s := { s with saidDqt.begun := 0 }
  let s := { s with saidDqt.low := (-1) }
  let s := { s with saidDqt.first := s.saidDqt.low }
  s

/-- jpeg_says_component() -/
def jpegSaysComponent (any : Any) (s : State) (component : Int) (table : Int) (first : Int) (last : Int) (high : Int) (low : Int) : State :=
  if ((s.saidDqt.wrong != 0) || (component != any.component)) then
    s
  else
    if (table == any.steps) then
      if ((!(s.saidDqt.known != 0)) || ((s.saidDqt.begun != 0) && (s.saidDqt.kept != s.saidDqt.step))) then
        let s := { s with saidDqt.wrong := 1 }
        s
      else
        let s := { s with saidDqt.kept := s.saidDqt.step }
        let s := { s with saidDqt.begun := 1 }
        if ((first != 0) && (decide (s.saidDqt.first < 0))) then
          let s := { s with saidDqt.wrong := 1 }
          s
        else
          if ((decide (first ≤ any.level)) && (decide (any.level ≤ last))) then
            if (s.saidDqt.low != ((if (high != 0) then high else (-1)) : Int)) then
              let s := { s with saidDqt.wrong := 1 }
              s
            else
              let s := { s with saidDqt.low := low }
              let s := if (!(first != 0)) then
                  let s := { s with saidDqt.first := low }
                  s
                else
                  s
              s
          else
            let s := if (!(first != 0)) then
                let s := { s with saidDqt.first := low }
                s
              else
                s
            s
    else
      let s := { s with saidDqt.begun := 1 }
      if ((first != 0) && (decide (s.saidDqt.first < 0))) then
        let s := { s with saidDqt.wrong := 1 }
        s
      else
        if ((decide (first ≤ any.level)) && (decide (any.level ≤ last))) then
          if (s.saidDqt.low != ((if (high != 0) then high else (-1)) : Int)) then
            let s := { s with saidDqt.wrong := 1 }
            s
          else
            let s := { s with saidDqt.low := low }
            let s := if (!(first != 0)) then
                let s := { s with saidDqt.first := low }
                s
              else
                s
            s
        else
          let s := if (!(first != 0)) then
              let s := { s with saidDqt.first := low }
              s
            else
              s
          s

/-- jpeg_says_segment_codes() -/
def jpegSaysSegmentCodes (any : Any) (s : State) : State :=
  let s := { s with saidDht.«at» := 0 }
  s

/-- jpeg_says_codes() -/
def jpegSaysCodes (any : Any) (s : State) (data : Nat → Nat) (n : Nat) (typical : Int) : State :=
  if (s.saidDht.wrong != 0) then
    s
  else
    let head : Nat := (data s.saidDht.«at»)
    let «from» : Nat := ((s.saidDht.«at» + 1) % 2 ^ 32)
    let left : Nat := ((n + (2 ^ 32 - «from»)) % 2 ^ 32)
    if (((decide ((head / 16) > 1)) || (decide ((head % 16) > 3))) || (decide (left < 16))) then
      let s := { s with saidDht.wrong := 1 }
      s
    else
      let all : Nat := (((((((((((((((((((data «from») : Nat) : Int) + (((data ((«from» + 1) % 2 ^ 32)) : Nat) : Int)) + (((data ((«from» + 2) % 2 ^ 32)) : Nat) : Int)) + (((data ((«from» + 3) % 2 ^ 32)) : Nat) : Int)) + (((data ((«from» + 4) % 2 ^ 32)) : Nat) : Int)) + (((data ((«from» + 5) % 2 ^ 32)) : Nat) : Int)) + (((data ((«from» + 6) % 2 ^ 32)) : Nat) : Int)) + (((data ((«from» + 7) % 2 ^ 32)) : Nat) : Int)) + (((data ((«from» + 8) % 2 ^ 32)) : Nat) : Int)) + (((data ((«from» + 9) % 2 ^ 32)) : Nat) : Int)) + (((data ((«from» + 10) % 2 ^ 32)) : Nat) : Int)) + (((data ((«from» + 11) % 2 ^ 32)) : Nat) : Int)) + (((data ((«from» + 12) % 2 ^ 32)) : Nat) : Int)) + (((data ((«from» + 13) % 2 ^ 32)) : Nat) : Int)) + (((data ((«from» + 14) % 2 ^ 32)) : Nat) : Int)) + (((data ((«from» + 15) % 2 ^ 32)) : Nat) : Int)) % 2 ^ 32).toNat
      if ((decide (all > 256)) || (decide (((left + (2 ^ 32 - 16)) % 2 ^ 32) < all))) then
        let s := { s with saidDht.wrong := 1 }
        s
      else
        let s := if (((((((head / 16) * 4) % 2 ^ 32) + (head % 16)) % 2 ^ 32) == (any.codes % 2 ^ 32).toNat) && (decide ((((any.bits % 2 ^ 32).toNat + (2 ^ 32 - 1)) % 2 ^ 32) < 16))) then
            let s := { s with saidDht.known := ((if (typical != 0) then 2 else 1) : Int) }
            let s := { s with saidDht.count := (((data ((((«from» + (any.bits % 2 ^ 32).toNat) % 2 ^ 32) + (2 ^ 32 - 1)) % 2 ^ 32)) : Nat) : Int) }
            let s := { s with saidDht.all := (Int.bmod ((all : Nat) : Int) (2 ^ 32)) }
            let s := if (decide ((any.value % 2 ^ 32).toNat < all)) then
                let s := { s with saidDht.value := (((data ((((«from» + 16) % 2 ^ 32) + (any.value % 2 ^ 32).toNat) % 2 ^ 32)) : Nat) : Int) }
                s
              else
                s
            s
          else
            s
        let s := { s with saidDht.«at» := ((((«from» + 16) % 2 ^ 32) + all) % 2 ^ 32) }
        s

/-- jpeg_says_typical() -/
def jpegSaysTypical (any : Any) (s : State) (data : Nat → Nat) : State :=
  if (s.saidDht.known != 0) then
    s
  else
    let s := { s with saidDht.«at» := 0 }
    let s := (jpegSaysCodes any s data 416 1)
    let s := (jpegSaysCodes any s data 416 1)
    let s := (jpegSaysCodes any s data 416 1)
    let s := (jpegSaysCodes any s data 416 1)
    s

/-- jpeg_says_file() -/
def jpegSaysFile (any : Any) (s : State) : State :=
  let s := { s with saidDqt.«at» := 0 }
  let s := { s with saidDqt.wrong := 0 }
  let s := { s with saidDqt.kept := s.saidDqt.wrong }
  let s := { s with saidDqt.begun := s.saidDqt.kept }
  let s := { s with saidDqt.step := s.saidDqt.begun }
  let s := { s with saidDqt.known := s.saidDqt.step }
  let s := { s with saidDqt.low := (-1) }
  let s := { s with saidDqt.first := s.saidDqt.low }
  let s := { s with saidDht.«at» := 0 }
  let s := { s with saidDht.wrong := 0 }
  let s := { s with saidDht.value := s.saidDht.wrong }
  let s := { s with saidDht.all := s.saidDht.value }
  let s := { s with saidDht.count := s.saidDht.all }
  let s := { s with saidDht.known := s.saidDht.count }
  s

/-- jpeg_says_again() -/
def jpegSaysAgain (any : Any) (s : State) (known : Int) (step : Int) : State :=
  let s := (jpegSaysFile any s)
  let s := { s with saidDqt.known := known }
  let s := { s with saidDqt.step := step }
  s

/-- jpeg_says_same_codes() -/
def jpegSaysSameCodes (any : Any) (s : State) (known : Int) (count : Int) (all : Int) (value : Int) : State :=
  let s := { s with saidDht.«at» := 0 }
  let s := { s with saidDht.wrong := 0 }
  let s := { s with saidDht.known := known }
  let s := { s with saidDht.count := count }
  let s := { s with saidDht.all := all }
  let s := { s with saidDht.value := value }
  s

/-- jpeg_says_typical_byte() -/
def jpegSaysTypicalByte (any : Any) (s : State) (i : Int) : Int :=
  ((jpegTypical[i.toNat]! : Nat) : Int)

end Kotsubu.Spec.Jpeg.TablesFollowed
