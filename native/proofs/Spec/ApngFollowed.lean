/-! # What native/proofs/memory/apng-walk.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Png.FramesFollowed

structure ApngWalk where
  «at» : Nat
  ended : Nat
  control : Nat
  frames : Nat
  frame : Nat
  deriving Repr, DecidableEq, Inhabited

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- apng_says_begin() -/
def apngSaysBegin (any : Any) (s : State) : ApngWalk :=
  ({ «at» := 8, ended := 0, control := 0, frames := 0, frame := 0 } : ApngWalk)

/-- apng_says_end() -/
def apngSaysEnd (any : Any) (s : State) (now : ApngWalk) : ApngWalk :=
  ({ «at» := now.«at», ended := 1, control := now.control, frames := now.frames, frame := now.frame } : ApngWalk)

/-- apng_says_chunk() -/
def apngSaysChunk (any : Any) (s : State) (now : ApngWalk) (data : Nat → Nat) (size : Nat) : ApngWalk :=
  if ((now.ended != 0) || (decide (((size + (2 ^ 32 - now.«at»)) % 2 ^ 32) < 12))) then
    (apngSaysEnd any s now)
  else
    let length : Nat := ((((((((16777216 * (data now.«at»)) % 2 ^ 32) + ((65536 * (data ((now.«at» + 1) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + ((256 * (data ((now.«at» + 2) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + (data ((now.«at» + 3) % 2 ^ 32))) % 2 ^ 32)
    let name : Nat := ((((((((16777216 * (data ((now.«at» + 4) % 2 ^ 32))) % 2 ^ 32) + ((65536 * (data ((((now.«at» + 4) % 2 ^ 32) + 1) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + ((256 * (data ((((now.«at» + 4) % 2 ^ 32) + 2) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + (data ((((now.«at» + 4) % 2 ^ 32) + 3) % 2 ^ 32))) % 2 ^ 32)
    if ((decide (length > ((((size + (2 ^ 32 - now.«at»)) % 2 ^ 32) + (2 ^ 32 - 12)) % 2 ^ 32))) || (name == 1229278788)) then
      (apngSaysEnd any s now)
    else
      ({ «at» := ((((now.«at» + 12) % 2 ^ 32) + length) % 2 ^ 32), ended := 0, control := ((if (name == 1633899596) then now.«at» else now.control) : Nat), frames := ((if (name == 1717785676) then ((now.frames + 1) % 2 ^ 32) else now.frames) : Nat), frame := ((if (name == 1717785676) then now.«at» else now.frame) : Nat) } : ApngWalk)

/-- apng_says_canvas() -/
def apngSaysCanvas (any : Any) (s : State) (data : Nat → Nat) (w : Int) (h : Int) : Int :=
  (((w == (Int.bmod ((((((((((16777216 * (data 16)) % 2 ^ 32) + ((65536 * (data 17)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (data 18)) % 2 ^ 32)) % 2 ^ 32) + (data 19)) % 2 ^ 32) : Nat) : Int) (2 ^ 32))) && (h == (Int.bmod ((((((((((16777216 * (data 20)) % 2 ^ 32) + ((65536 * (data 21)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (data 22)) % 2 ^ 32)) % 2 ^ 32) + (data 23)) % 2 ^ 32) : Nat) : Int) (2 ^ 32)))).toNat : Int)

/-- apng_says_frames() -/
def apngSaysFrames (any : Any) (s : State) (data : Nat → Nat) (chunk : Nat) (frames : Nat) : Int :=
  let all : Nat := ((((((((16777216 * (data ((chunk + 8) % 2 ^ 32))) % 2 ^ 32) + ((65536 * (data ((((chunk + 8) % 2 ^ 32) + 1) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + ((256 * (data ((((chunk + 8) % 2 ^ 32) + 2) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + (data ((((chunk + 8) % 2 ^ 32) + 3) % 2 ^ 32))) % 2 ^ 32)
  ((frames == ((if (decide (all < 1073741824)) then all else 1073741824) : Nat)).toNat : Int)

/-- apng_says_counts() -/
def apngSaysCounts (any : Any) (s : State) (chunk : Nat → Nat) (x : Int) (y : Int) (w : Int) (h : Int) (gone : Int) : Int :=
  ((((((w == (Int.bmod ((((((((((16777216 * (chunk 12)) % 2 ^ 32) + ((65536 * (chunk 13)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (chunk 14)) % 2 ^ 32)) % 2 ^ 32) + (chunk 15)) % 2 ^ 32) : Nat) : Int) (2 ^ 32))) && (h == (Int.bmod ((((((((((16777216 * (chunk 16)) % 2 ^ 32) + ((65536 * (chunk 17)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (chunk 18)) % 2 ^ 32)) % 2 ^ 32) + (chunk 19)) % 2 ^ 32) : Nat) : Int) (2 ^ 32)))) && (x == (Int.bmod ((((((((((16777216 * (chunk 20)) % 2 ^ 32) + ((65536 * (chunk 21)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (chunk 22)) % 2 ^ 32)) % 2 ^ 32) + (chunk 23)) % 2 ^ 32) : Nat) : Int) (2 ^ 32)))) && (y == (Int.bmod ((((((((((16777216 * (chunk 24)) % 2 ^ 32) + ((65536 * (chunk 25)) % 2 ^ 32)) % 2 ^ 32) + ((256 * (chunk 26)) % 2 ^ 32)) % 2 ^ 32) + (chunk 27)) % 2 ^ 32) : Nat) : Int) (2 ^ 32)))) && ((gone == 0) == ((((chunk 32) : Nat) : Int) == 0))).toNat : Int)

/-- apng_says_display() -/
def apngSaysDisplay (any : Any) (s : State) (chunk : Nat → Nat) (time : Nat) (parts : Nat) (blend : Int) (gone : Int) : Int :=
  let unit : Nat := ((((256 * (chunk 30)) % 2 ^ 32) + (chunk 31)) % 2 ^ 32)
  (((((time == ((((256 * (chunk 28)) % 2 ^ 32) + (chunk 29)) % 2 ^ 32)) && (parts == ((if (unit != 0) then unit else 100) : Nat))) && (blend == (((chunk 33) : Nat) : Int))) && (gone == (((chunk 32) : Nat) : Int))).toNat : Int)

end Kotsubu.Spec.Png.FramesFollowed
