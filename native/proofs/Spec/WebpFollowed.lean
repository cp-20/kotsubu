/-! # What native/proofs/memory/webp-walk.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Webp.Followed

structure WebpWalk where
  «at» : Nat
  «end» : Nat
  ended : Nat
  canvas : Nat
  frames : Nat
  frame : Nat
  picture : Nat
  deriving Repr, DecidableEq, Inhabited

structure State where

  deriving Inhabited

structure Any where

  deriving Inhabited

/-- webp_says_file() -/
def webpSaysFile (any : Any) (s : State) (data : Nat → Nat) (size : Nat) : WebpWalk :=
  let length : Nat := (((((((data 4) + ((256 * (data 5)) % 2 ^ 32)) % 2 ^ 32) + ((65536 * (data 6)) % 2 ^ 32)) % 2 ^ 32) + ((16777216 * (data 7)) % 2 ^ 32)) % 2 ^ 32)
  ({ «at» := 12, «end» := ((if (decide (length < ((size + (2 ^ 32 - 8)) % 2 ^ 32))) then ((length + 8) % 2 ^ 32) else size) : Nat), ended := 0, canvas := 0, frames := 0, frame := 0, picture := 0 } : WebpWalk)

/-- webp_says_inside() -/
def webpSaysInside (any : Any) (s : State) (data : Nat → Nat) (frame : Nat) : WebpWalk :=
  ({ «at» := ((frame + 24) % 2 ^ 32), «end» := ((((frame + 8) % 2 ^ 32) + (((((((data ((frame + 4) % 2 ^ 32)) + ((256 * (data ((((frame + 4) % 2 ^ 32) + 1) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + ((65536 * (data ((((frame + 4) % 2 ^ 32) + 2) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + ((16777216 * (data ((((frame + 4) % 2 ^ 32) + 3) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32)) % 2 ^ 32), ended := 0, canvas := 0, frames := 0, frame := 0, picture := 0 } : WebpWalk)

/-- webp_says_end() -/
def webpSaysEnd (any : Any) (s : State) (now : WebpWalk) : WebpWalk :=
  ({ «at» := now.«at», «end» := now.«end», ended := 1, canvas := now.canvas, frames := now.frames, frame := now.frame, picture := now.picture } : WebpWalk)

/-- webp_says_chunk() -/
def webpSaysChunk (any : Any) (s : State) (now : WebpWalk) (data : Nat → Nat) : WebpWalk :=
  if ((now.ended != 0) || (decide (((now.«end» + (2 ^ 32 - now.«at»)) % 2 ^ 32) < 8))) then
    (webpSaysEnd any s now)
  else
    let name : Nat := (((((((data now.«at») + ((256 * (data ((now.«at» + 1) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + ((65536 * (data ((now.«at» + 2) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + ((16777216 * (data ((now.«at» + 3) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32)
    let size : Nat := (((((((data ((now.«at» + 4) % 2 ^ 32)) + ((256 * (data ((((now.«at» + 4) % 2 ^ 32) + 1) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + ((65536 * (data ((((now.«at» + 4) % 2 ^ 32) + 2) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + ((16777216 * (data ((((now.«at» + 4) % 2 ^ 32) + 3) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32)
    if (decide (size > ((((now.«end» + (2 ^ 32 - now.«at»)) % 2 ^ 32) + (2 ^ 32 - 8)) % 2 ^ 32))) then
      (webpSaysEnd any s now)
    else
      ({ «at» := ((((((now.«at» + 8) % 2 ^ 32) + size) % 2 ^ 32) + ((if (((size % 2) != 0) && (decide (size < ((((now.«end» + (2 ^ 32 - now.«at»)) % 2 ^ 32) + (2 ^ 32 - 8)) % 2 ^ 32)))) then 1 else 0) : Nat)) % 2 ^ 32), «end» := now.«end», ended := 0, canvas := ((if ((now.canvas == 0) && (name == 1480085590)) then now.«at» else now.canvas) : Nat), frames := ((if (name == 1179471425) then ((now.frames + 1) % 2 ^ 32) else now.frames) : Nat), frame := ((if (name == 1179471425) then now.«at» else now.frame) : Nat), picture := ((if ((now.picture == 0) && ((name == 540561494) || (name == 1278758998))) then now.«at» else now.picture) : Nat) } : WebpWalk)

/-- webp_says_canvas() -/
def webpSaysCanvas (any : Any) (s : State) (chunk : Nat → Nat) (w : Int) (h : Int) : Int :=
  (((w == (Int.bmod ((((1 + (((((chunk 12) + ((256 * (chunk 13)) % 2 ^ 32)) % 2 ^ 32) + ((65536 * (chunk 14)) % 2 ^ 32)) % 2 ^ 32)) % 2 ^ 32) : Nat) : Int) (2 ^ 32))) && (h == (Int.bmod ((((1 + (((((chunk 15) + ((256 * (chunk 16)) % 2 ^ 32)) % 2 ^ 32) + ((65536 * (chunk 17)) % 2 ^ 32)) % 2 ^ 32)) % 2 ^ 32) : Nat) : Int) (2 ^ 32)))).toNat : Int)

/-- webp_says_size() -/
def webpSaysSize (any : Any) (s : State) (chunk : Nat → Nat) (w : Int) (h : Int) : Int :=
  if ((((((((chunk 0) + ((256 * (chunk 1)) % 2 ^ 32)) % 2 ^ 32) + ((65536 * (chunk 2)) % 2 ^ 32)) % 2 ^ 32) + ((16777216 * (chunk 3)) % 2 ^ 32)) % 2 ^ 32) == 1278758998) then
    let sides : Nat := (((((((chunk 9) + ((256 * (chunk 10)) % 2 ^ 32)) % 2 ^ 32) + ((65536 * (chunk 11)) % 2 ^ 32)) % 2 ^ 32) + ((16777216 * (chunk 12)) % 2 ^ 32)) % 2 ^ 32)
    (((w == (Int.bmod ((((1 + (sides % 16384)) % 2 ^ 32) : Nat) : Int) (2 ^ 32))) && (h == (Int.bmod ((((1 + ((sides / 16384) % 16384)) % 2 ^ 32) : Nat) : Int) (2 ^ 32)))).toNat : Int)
  else
    (((w == (Int.bmod ((((((chunk 14) + ((256 * (chunk 15)) % 2 ^ 32)) % 2 ^ 32) % 16384) : Nat) : Int) (2 ^ 32))) && (h == (Int.bmod ((((((chunk 16) + ((256 * (chunk 17)) % 2 ^ 32)) % 2 ^ 32) % 16384) : Nat) : Int) (2 ^ 32)))).toNat : Int)

/-- webp_says_place() -/
def webpSaysPlace (any : Any) (s : State) (chunk : Nat → Nat) (x : Int) (y : Int) (gone : Int) : Int :=
  ((((x == (Int.bmod ((((2 * (((((chunk 8) + ((256 * (chunk 9)) % 2 ^ 32)) % 2 ^ 32) + ((65536 * (chunk 10)) % 2 ^ 32)) % 2 ^ 32)) % 2 ^ 32) : Nat) : Int) (2 ^ 32))) && (y == (Int.bmod ((((2 * (((((chunk 11) + ((256 * (chunk 12)) % 2 ^ 32)) % 2 ^ 32) + ((65536 * (chunk 13)) % 2 ^ 32)) % 2 ^ 32)) % 2 ^ 32) : Nat) : Int) (2 ^ 32)))) && ((gone == 0) == ((Int.tmod (((chunk 23) : Nat) : Int) 2) == 0))).toNat : Int)

/-- webp_says_display() -/
def webpSaysDisplay (any : Any) (s : State) (chunk : Nat → Nat) (time : Int) (blend : Int) (gone : Int) : Int :=
  ((((time == (Int.bmod (((((((chunk 20) + ((256 * (chunk 21)) % 2 ^ 32)) % 2 ^ 32) + ((65536 * (chunk 22)) % 2 ^ 32)) % 2 ^ 32) : Nat) : Int) (2 ^ 32))) && (blend == (((Int.tmod ((((chunk 23) : Nat) : Int).tdiv 2) 2) == 0).toNat : Int))) && (gone == (Int.tmod (((chunk 23) : Nat) : Int) 2))).toNat : Int)

end Kotsubu.Spec.Webp.Followed
