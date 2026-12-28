/-! # What native/proofs/memory/jpeg-scan.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Jpeg.ScanFollowed

structure SaidScan where
  «at» : Nat
  passed : Nat
  first : Nat
  marks : Nat
  marked : Nat
  value : Int
  status : Int
  deriving Repr, DecidableEq, Inhabited

structure State where
  saidScan : SaidScan
  deriving Inhabited

structure Any where
  scanByte : Int
  mark : Int
  deriving Inhabited

/-- jpeg_says_scan() -/
def jpegSaysScan (any : Any) (s : State) («at» : Nat) : State :=
  let s := { s with saidScan.«at» := «at» }
  let s := { s with saidScan.passed := 0 }
  let s := { s with saidScan.first := 0 }
  let s := { s with saidScan.marks := 0 }
  let s := { s with saidScan.marked := 0 }
  let s := { s with saidScan.value := 0 }
  let s := { s with saidScan.status := 0 }
  s

/-- jpeg_says_run() -/
def jpegSaysRun (any : Any) (s : State) (data : Nat → Nat) (size : Nat) (n : Nat) : State :=
  if (s.saidScan.status == 3) then
    s
  else
    let s := if (decide ((((any.scanByte % 2 ^ 32).toNat + (2 ^ 32 - s.saidScan.passed)) % 2 ^ 32) < n)) then
        let s := { s with saidScan.value := (((data ((s.saidScan.«at» + (((any.scanByte % 2 ^ 32).toNat + (2 ^ 32 - s.saidScan.passed)) % 2 ^ 32)) % 2 ^ 32)) : Nat) : Int) }
        s
      else
        s
    let s := { s with saidScan.«at» := ((s.saidScan.«at» + n) % 2 ^ 32) }
    let s := { s with saidScan.passed := ((s.saidScan.passed + n) % 2 ^ 32) }
    s

/-- jpeg_says_end() -/
def jpegSaysEnd (any : Any) (s : State) (data : Nat → Nat) (size : Nat) (next : Nat) : State :=
  if (s.saidScan.status == 3) then
    s
  else
    let s := if ((data next) != 0) then
        let s := { s with saidScan.«at» := next }
        let s := { s with saidScan.status := 1 }
        s
      else
        let s := if (next != ((s.saidScan.«at» + 1) % 2 ^ 32)) then
            let s := { s with saidScan.status := 3 }
            s
          else
            let s := if (s.saidScan.passed == (any.scanByte % 2 ^ 32).toNat) then
                let s := { s with saidScan.value := 255 }
                s
              else
                s
            let s := { s with saidScan.«at» := ((next + 1) % 2 ^ 32) }
            let s := { s with saidScan.passed := ((s.saidScan.passed + 1) % 2 ^ 32) }
            s
        s
    s

/-- jpeg_says_segment() -/
def jpegSaysSegment (any : Any) (s : State) (data : Nat → Nat) (size : Nat) : State :=
  if (s.saidScan.status == 3) then
    s
  else
    let code : Nat := (data s.saidScan.«at»)
    let s := if ((decide (((code : Nat) : Int) < 208)) || (decide (((code : Nat) : Int) > 215))) then
        let s := { s with saidScan.status := 2 }
        s
      else
        let s := if (code != ((208 + (s.saidScan.marks % 8)) % 2 ^ 32)) then
            let s := { s with saidScan.status := 3 }
            s
          else
            let s := if (s.saidScan.marks == (any.mark % 2 ^ 32).toNat) then
                let s := { s with saidScan.marked := s.saidScan.passed }
                s
              else
                s
            let s := { s with saidScan.marks := ((s.saidScan.marks + 1) % 2 ^ 32) }
            let s := { s with saidScan.«at» := ((s.saidScan.«at» + 1) % 2 ^ 32) }
            let s := { s with saidScan.first := s.saidScan.passed }
            let s := { s with saidScan.status := 0 }
            s
        s
    s

end Kotsubu.Spec.Jpeg.ScanFollowed
