/-! # What native/proofs/memory/vp8-modes.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Vp8.ModeFollowed

def vp8ModeProbs : Array (Array (Array Nat)) := #[#[#[231, 120, 48, 89, 115, 113, 120, 152, 112], #[152, 179, 64, 126, 170, 118, 46, 70, 95], #[175, 69, 143, 80, 85, 82, 72, 155, 103], #[56, 58, 10, 171, 218, 189, 17, 13, 152], #[114, 26, 17, 163, 44, 195, 21, 10, 173], #[121, 24, 80, 195, 26, 62, 44, 64, 85], #[144, 71, 10, 38, 171, 213, 144, 34, 26], #[170, 46, 55, 19, 136, 160, 33, 206, 71], #[63, 20, 8, 114, 114, 208, 12, 9, 226], #[81, 40, 11, 96, 182, 84, 29, 16, 36], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[134, 183, 89, 137, 98, 101, 106, 165, 148], #[72, 187, 100, 130, 157, 111, 32, 75, 80], #[66, 102, 167, 99, 74, 62, 40, 234, 128], #[41, 53, 9, 178, 241, 141, 26, 8, 107], #[74, 43, 26, 146, 73, 166, 49, 23, 157], #[65, 38, 105, 160, 51, 52, 31, 115, 128], #[104, 79, 12, 27, 217, 255, 87, 17, 7], #[87, 68, 71, 44, 114, 51, 15, 186, 23], #[47, 41, 14, 110, 182, 183, 21, 17, 194], #[66, 45, 25, 102, 197, 189, 23, 18, 22], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[88, 88, 147, 150, 42, 46, 45, 196, 205], #[43, 97, 183, 117, 85, 38, 35, 179, 61], #[39, 53, 200, 87, 26, 21, 43, 232, 171], #[56, 34, 51, 104, 114, 102, 29, 93, 77], #[39, 28, 85, 171, 58, 165, 90, 98, 64], #[34, 22, 116, 206, 23, 34, 43, 166, 73], #[107, 54, 32, 26, 51, 1, 81, 43, 31], #[68, 25, 106, 22, 64, 171, 36, 225, 114], #[34, 19, 21, 102, 132, 188, 16, 76, 124], #[62, 18, 78, 95, 85, 57, 50, 48, 51], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[193, 101, 35, 159, 215, 111, 89, 46, 111], #[60, 148, 31, 172, 219, 228, 21, 18, 111], #[112, 113, 77, 85, 179, 255, 38, 120, 114], #[40, 42, 1, 196, 245, 209, 10, 25, 109], #[88, 43, 29, 140, 166, 213, 37, 43, 154], #[61, 63, 30, 155, 67, 45, 68, 1, 209], #[100, 80, 8, 43, 154, 1, 51, 26, 71], #[142, 78, 78, 16, 255, 128, 34, 197, 171], #[41, 40, 5, 102, 211, 183, 4, 1, 221], #[51, 50, 17, 168, 209, 192, 23, 25, 82], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[138, 31, 36, 171, 27, 166, 38, 44, 229], #[67, 87, 58, 169, 82, 115, 26, 59, 179], #[63, 59, 90, 180, 59, 166, 93, 73, 154], #[40, 40, 21, 116, 143, 209, 34, 39, 175], #[47, 15, 16, 183, 34, 223, 49, 45, 183], #[46, 17, 33, 183, 6, 98, 15, 32, 183], #[57, 46, 22, 24, 128, 1, 54, 17, 37], #[65, 32, 73, 115, 28, 128, 23, 128, 205], #[40, 3, 9, 115, 51, 192, 18, 6, 223], #[87, 37, 9, 115, 59, 77, 64, 21, 47], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[104, 55, 44, 218, 9, 54, 53, 130, 226], #[64, 90, 70, 205, 40, 41, 23, 26, 57], #[54, 57, 112, 184, 5, 41, 38, 166, 213], #[30, 34, 26, 133, 152, 116, 10, 32, 134], #[39, 19, 53, 221, 26, 114, 32, 73, 255], #[31, 9, 65, 234, 2, 15, 1, 118, 73], #[75, 32, 12, 51, 192, 255, 160, 43, 51], #[88, 31, 35, 67, 102, 85, 55, 186, 85], #[56, 21, 23, 111, 59, 205, 45, 37, 192], #[55, 38, 70, 124, 73, 102, 1, 34, 98], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[125, 98, 42, 88, 104, 85, 117, 175, 82], #[95, 84, 53, 89, 128, 100, 113, 101, 45], #[75, 79, 123, 47, 51, 128, 81, 171, 1], #[57, 17, 5, 71, 102, 57, 53, 41, 49], #[38, 33, 13, 121, 57, 73, 26, 1, 85], #[41, 10, 67, 138, 77, 110, 90, 47, 114], #[115, 21, 2, 10, 102, 255, 166, 23, 6], #[101, 29, 16, 10, 85, 128, 101, 196, 26], #[57, 18, 10, 102, 102, 213, 34, 20, 43], #[117, 20, 15, 36, 163, 128, 68, 1, 26], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[102, 61, 71, 37, 34, 53, 31, 243, 192], #[69, 60, 71, 38, 73, 119, 28, 222, 37], #[68, 45, 128, 34, 1, 47, 11, 245, 171], #[62, 17, 19, 70, 146, 85, 55, 62, 70], #[37, 43, 37, 154, 100, 163, 85, 160, 1], #[63, 9, 92, 136, 28, 64, 32, 201, 85], #[75, 15, 9, 9, 64, 255, 184, 119, 16], #[86, 6, 28, 5, 64, 255, 25, 248, 1], #[56, 8, 17, 132, 137, 255, 55, 116, 128], #[58, 15, 20, 82, 135, 57, 26, 121, 40], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[164, 50, 31, 137, 154, 133, 25, 35, 218], #[51, 103, 44, 131, 131, 123, 31, 6, 158], #[86, 40, 64, 135, 148, 224, 45, 183, 128], #[22, 26, 17, 131, 240, 154, 14, 1, 209], #[45, 16, 21, 91, 64, 222, 7, 1, 197], #[56, 21, 39, 155, 60, 138, 23, 102, 213], #[83, 12, 13, 54, 192, 255, 68, 47, 28], #[85, 26, 85, 85, 128, 128, 32, 146, 171], #[18, 11, 7, 63, 144, 171, 4, 4, 246], #[35, 27, 10, 146, 174, 171, 12, 26, 128], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[190, 80, 35, 99, 180, 80, 126, 54, 45], #[85, 126, 47, 87, 176, 51, 41, 20, 32], #[101, 75, 128, 139, 118, 146, 116, 128, 85], #[56, 41, 15, 176, 236, 85, 37, 9, 62], #[71, 30, 17, 119, 118, 255, 17, 18, 138], #[101, 38, 60, 138, 55, 70, 43, 26, 142], #[146, 36, 19, 30, 171, 255, 97, 27, 20], #[138, 45, 61, 62, 219, 1, 81, 188, 64], #[32, 41, 20, 117, 151, 142, 20, 21, 163], #[112, 19, 12, 61, 195, 128, 48, 4, 24], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0]], #[#[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0]]]

structure Vp8Small where
  question : Int
  answer : Int
  loaded : Int
  deriving Inhabited

structure SaidSquares where
  up : (Nat → Nat)
  side : (Nat → Nat)
  small : (Nat → Nat)
  count : Int
  deriving Inhabited

structure SaidProbs where
  map : Int
  skips : Int
  segment : (Nat → Nat)
  skip : Nat
  deriving Inhabited

structure SaidModes where
  question : Int
  segment : Int
  skipped : Int
  brightness : Int
  color : Int
  deriving Inhabited

structure SavedModeBools where
  «at» : Nat
  range : Nat
  value : Nat
  missing : Int
  deriving Inhabited

structure SaidBools where
  «at» : Nat
  range : Nat
  value : Nat
  missing : Int
  deriving Inhabited

structure SaidWord where
  kind : Int
  count : Int
  value : Int
  deriving Inhabited

structure SaidRow where
  across : Int
  «at» : Int
  y : Int
  top : (Nat → Nat)
  side : (Nat → Nat)
  segment : Int
  skipped : Int
  brightness : Int
  color : Int
  small : Int
  deriving Inhabited

structure State where
  saidSquares : SaidSquares
  saidProbs : SaidProbs
  saidModes : SaidModes
  savedModeBools : SavedModeBools
  saidBools : SaidBools
  saidWord : SaidWord
  saidRow : SaidRow
  deriving Inhabited

structure Any where
  column : Int
  modeSquare : Int
  deriving Inhabited

/-- vp8_small_answer() -/
def vp8SmallAnswer (any : Any) (s : State) (q : Int) (one : Int) : Vp8Small :=
  if (q == 3) then
    ({ question := ((if (one != 0) then 6 else 4) : Int), answer := 0, loaded := 0 } : Vp8Small)
  else
    if (((one != 0) && (q != 5)) && (q != 8)) then
      ({ question := (q + 1), answer := 0, loaded := 0 } : Vp8Small)
    else
      ({ question := 9, answer := ((q - (((q == 4) || (q == 5)).toNat : Int)) + one), loaded := 0 } : Vp8Small)

/-- vp8_square_above() -/
def vp8SquareAbove (any : Any) (s : State) : Nat :=
  ((s.saidSquares.up (Int.tmod s.saidSquares.count 4).toNat) % 16)

/-- vp8_square_left() -/
def vp8SquareLeft (any : Any) (s : State) : Nat :=
  ((s.saidSquares.side (s.saidSquares.count.tdiv 4).toNat) % 16)

/-- vp8_small_chance() -/
def vp8SmallChance (any : Any) (s : State) (q : Nat) : Nat :=
  vp8ModeProbs[(vp8SquareAbove any s)]![(vp8SquareLeft any s)]![q]!

/-- vp8_says_square() -/
def vp8SaysSquare (any : Any) (s : State) (mode : Int) : State :=
  let i : Int := s.saidSquares.count
  let s := { s with saidSquares.count := (s.saidSquares.count + 1) }
  let s := { s with saidSquares.up := fun «array index» => if «array index» = (Int.tmod i 4).toNat then (mode % 2 ^ 8).toNat else s.saidSquares.up «array index» }
  let s := { s with saidSquares.side := fun «array index» => if «array index» = (i.tdiv 4).toNat then (mode % 2 ^ 8).toNat else s.saidSquares.side «array index» }
  let s := { s with saidSquares.small := fun «array index» => if «array index» = i.toNat then (mode % 2 ^ 8).toNat else s.saidSquares.small «array index» }
  s

/-- vp8_load_here() -/
def vp8LoadHere (any : Any) (s : State) (q : Int) : Int :=
  ((((q == 0) || (q == 4)) || (q == 6)).toNat : Int)

/-- vp8_says_modes() -/
def vp8SaysModes (any : Any) (s : State) : State :=
  let s := { s with saidModes.question := ((if (s.saidProbs.map != 0) then 0 else ((if (s.saidProbs.skips != 0) then 3 else 4) : Int)) : Int) }
  let s := { s with saidModes.skipped := 0 }
  let s := { s with saidModes.segment := s.saidModes.skipped }
  let s := { s with saidModes.color := (-1) }
  let s := { s with saidModes.brightness := s.saidModes.color }
  s

/-- vp8_mode_chance() -/
def vp8ModeChance (any : Any) (s : State) : Int :=
  let q : Int := s.saidModes.question
  ((if (decide (q ≤ 2)) then (((s.saidProbs.segment q.toNat) : Nat) : Int) else ((if (q == 3) then ((s.saidProbs.skip : Nat) : Int) else ((if (q == 4) then 145 else ((if (q == 5) then 156 else ((if (q == 6) then 163 else ((if (q == 7) then 128 else ((if (q == 8) then 142 else ((if (q == 9) then 114 else 183) : Int)) : Int)) : Int)) : Int)) : Int)) : Int)) : Int)) : Int)

/-- vp8_says_segment_number() -/
def vp8SaysSegmentNumber (any : Any) (s : State) (number : Int) : State :=
  let s := { s with saidModes.segment := number }
  let s := { s with saidModes.question := ((if (s.saidProbs.skips != 0) then 3 else 4) : Int) }
  s

/-- vp8_says_large_mode() -/
def vp8SaysLargeMode (any : Any) (s : State) (mode : Int) : State :=
  let s := { s with saidModes.brightness := mode }
  let s := { s with saidSquares.up := fun «array index» => if «array index» = 3 then (mode % 2 ^ 8).toNat else s.saidSquares.up «array index» }
  let s := { s with saidSquares.up := fun «array index» => if «array index» = 2 then (s.saidSquares.up 3) else s.saidSquares.up «array index» }
  let s := { s with saidSquares.up := fun «array index» => if «array index» = 1 then (s.saidSquares.up 2) else s.saidSquares.up «array index» }
  let s := { s with saidSquares.up := fun «array index» => if «array index» = 0 then (s.saidSquares.up 1) else s.saidSquares.up «array index» }
  let s := { s with saidSquares.side := fun «array index» => if «array index» = 3 then (mode % 2 ^ 8).toNat else s.saidSquares.side «array index» }
  let s := { s with saidSquares.side := fun «array index» => if «array index» = 2 then (s.saidSquares.side 3) else s.saidSquares.side «array index» }
  let s := { s with saidSquares.side := fun «array index» => if «array index» = 1 then (s.saidSquares.side 2) else s.saidSquares.side «array index» }
  let s := { s with saidSquares.side := fun «array index» => if «array index» = 0 then (s.saidSquares.side 1) else s.saidSquares.side «array index» }
  let s := { s with saidModes.question := 8 }
  s

/-- vp8_mode_answer() -/
def vp8ModeAnswer (any : Any) (s : State) (one : Int) : State :=
  let q : Int := s.saidModes.question
  let question := q
  if question == 0 then
    let s := { s with saidModes.question := ((if (one != 0) then 2 else 1) : Int) }
    s
  else if question == 1 then
    let s := (vp8SaysSegmentNumber any s one)
    s
  else if question == 2 then
    let s := (vp8SaysSegmentNumber any s (2 + one))
    s
  else if question == 3 then
    let s := { s with saidModes.skipped := one }
    let s := { s with saidModes.question := 4 }
    s
  else if question == 4 then
    let s := if (!(one != 0)) then
        let s := { s with saidModes.brightness := 10 }
        s
      else
        s
    let s := { s with saidModes.question := ((if (one != 0) then 5 else 8) : Int) }
    s
  else if question == 5 then
    let s := { s with saidModes.question := ((if (one != 0) then 7 else 6) : Int) }
    s
  else if question == 6 then
    let s := (vp8SaysLargeMode any s (2 * one))
    s
  else if question == 7 then
    let s := (vp8SaysLargeMode any s (3 - (2 * one)))
    s
  else
    let s := if ((one != 0) && (decide (q < 10))) then
        let s := { s with saidModes.question := (s.saidModes.question + 1) }
        s
      else
        let s := { s with saidModes.color := ((if (q == 8) then 0 else ((if (q == 9) then 2 else ((if (one != 0) then 1 else 3) : Int)) : Int)) : Int) }
        let s := { s with saidModes.question := 11 }
        s
    s

/-- vp8_resume_modes() -/
def vp8ResumeModes (any : Any) (s : State) : State :=
  let s := { s with saidBools.«at» := s.savedModeBools.«at» }
  let s := { s with saidBools.value := s.savedModeBools.value }
  let s := { s with saidBools.range := s.savedModeBools.range }
  let s := { s with saidBools.missing := s.savedModeBools.missing }
  let s := { s with saidWord.kind := 0 }
  s

/-- vp8_save_modes() -/
def vp8SaveModes (any : Any) (s : State) : State :=
  let s := { s with savedModeBools.«at» := s.saidBools.«at» }
  let s := { s with savedModeBools.value := s.saidBools.value }
  let s := { s with savedModeBools.range := s.saidBools.range }
  let s := { s with savedModeBools.missing := s.saidBools.missing }
  s

/-- vp8_begin_modes() -/
def vp8BeginModes (any : Any) (s : State) (width : Int) : State :=
  let s := { s with saidRow.y := 0 }
  let s := { s with saidRow.across := ((width + 15).tdiv 16) }
  let s := { s with saidRow.top := fun «array index» => if «array index» = 3 then 0 else s.saidRow.top «array index» }
  let s := { s with saidRow.top := fun «array index» => if «array index» = 2 then (s.saidRow.top 3) else s.saidRow.top «array index» }
  let s := { s with saidRow.top := fun «array index» => if «array index» = 1 then (s.saidRow.top 2) else s.saidRow.top «array index» }
  let s := { s with saidRow.top := fun «array index» => if «array index» = 0 then (s.saidRow.top 1) else s.saidRow.top «array index» }
  let s := (vp8SaveModes any s)
  s

/-- vp8_says_mode_row_end() -/
def vp8SaysModeRowEnd (any : Any) (s : State) : State :=
  let s := (vp8SaveModes any s)
  let s := { s with saidRow.y := (s.saidRow.y + 1) }
  s

/-- vp8_says_row_start() -/
def vp8SaysRowStart (any : Any) (s : State) : State :=
  let s := { s with saidRow.«at» := 0 }
  let s := { s with saidRow.side := fun «array index» => if «array index» = 3 then 0 else s.saidRow.side «array index» }
  let s := { s with saidRow.side := fun «array index» => if «array index» = 2 then (s.saidRow.side 3) else s.saidRow.side «array index» }
  let s := { s with saidRow.side := fun «array index» => if «array index» = 1 then (s.saidRow.side 2) else s.saidRow.side «array index» }
  let s := { s with saidRow.side := fun «array index» => if «array index» = 0 then (s.saidRow.side 1) else s.saidRow.side «array index» }
  s

/-- vp8_says_column() -/
def vp8SaysColumn (any : Any) (s : State) (up : Nat → Nat) : State :=
  let x : Int := s.saidRow.«at»
  let s := if (x == any.column) then
      let s := { s with saidSquares.up := fun «array index» => if «array index» = 0 then (s.saidRow.top 0) else s.saidSquares.up «array index» }
      let s := { s with saidSquares.up := fun «array index» => if «array index» = 1 then (s.saidRow.top 1) else s.saidSquares.up «array index» }
      let s := { s with saidSquares.up := fun «array index» => if «array index» = 2 then (s.saidRow.top 2) else s.saidSquares.up «array index» }
      let s := { s with saidSquares.up := fun «array index» => if «array index» = 3 then (s.saidRow.top 3) else s.saidSquares.up «array index» }
      s
    else
      let s := { s with saidSquares.up := fun «array index» => if «array index» = 0 then (up 0) else s.saidSquares.up «array index» }
      let s := { s with saidSquares.up := fun «array index» => if «array index» = 1 then (up 1) else s.saidSquares.up «array index» }
      let s := { s with saidSquares.up := fun «array index» => if «array index» = 2 then (up 2) else s.saidSquares.up «array index» }
      let s := { s with saidSquares.up := fun «array index» => if «array index» = 3 then (up 3) else s.saidSquares.up «array index» }
      s
  let s := { s with saidSquares.side := fun «array index» => if «array index» = 0 then (s.saidRow.side 0) else s.saidSquares.side «array index» }
  let s := { s with saidSquares.side := fun «array index» => if «array index» = 1 then (s.saidRow.side 1) else s.saidSquares.side «array index» }
  let s := { s with saidSquares.side := fun «array index» => if «array index» = 2 then (s.saidRow.side 2) else s.saidSquares.side «array index» }
  let s := { s with saidSquares.side := fun «array index» => if «array index» = 3 then (s.saidRow.side 3) else s.saidSquares.side «array index» }
  let s := { s with saidSquares.count := 0 }
  s

/-- vp8_says_column_end() -/
def vp8SaysColumnEnd (any : Any) (s : State) : State :=
  let s := { s with saidRow.side := fun «array index» => if «array index» = 0 then (s.saidSquares.side 0) else s.saidRow.side «array index» }
  let s := { s with saidRow.side := fun «array index» => if «array index» = 1 then (s.saidSquares.side 1) else s.saidRow.side «array index» }
  let s := { s with saidRow.side := fun «array index» => if «array index» = 2 then (s.saidSquares.side 2) else s.saidRow.side «array index» }
  let s := { s with saidRow.side := fun «array index» => if «array index» = 3 then (s.saidSquares.side 3) else s.saidRow.side «array index» }
  let s := if (s.saidRow.«at» == any.column) then
      let s := { s with saidRow.top := fun «array index» => if «array index» = 0 then (s.saidSquares.up 0) else s.saidRow.top «array index» }
      let s := { s with saidRow.top := fun «array index» => if «array index» = 1 then (s.saidSquares.up 1) else s.saidRow.top «array index» }
      let s := { s with saidRow.top := fun «array index» => if «array index» = 2 then (s.saidSquares.up 2) else s.saidRow.top «array index» }
      let s := { s with saidRow.top := fun «array index» => if «array index» = 3 then (s.saidSquares.up 3) else s.saidRow.top «array index» }
      let s := { s with saidRow.segment := s.saidModes.segment }
      let s := { s with saidRow.skipped := s.saidModes.skipped }
      let s := { s with saidRow.brightness := s.saidModes.brightness }
      let s := { s with saidRow.color := s.saidModes.color }
      let s := if (s.saidModes.brightness == 10) then
          let s := { s with saidRow.small := (((s.saidSquares.small (Int.bmod ((((any.modeSquare % 2 ^ 32).toNat &&& 15) : Nat) : Int) (2 ^ 32)).toNat) : Nat) : Int) }
          s
        else
          s
      s
    else
      s
  let s := { s with saidRow.«at» := (s.saidRow.«at» + 1) }
  s

end Kotsubu.Spec.Vp8.ModeFollowed
