/-! # What native/proofs/memory/vp8-header.h does

native/proofs/memory/lean.mjs has written this file from the C code, and explains it there. Don't change it by hand. -/

set_option linter.unusedVariables false

namespace Kotsubu.Spec.Vp8.HeaderFollowed

def vp8UpdateProbs : Array (Array (Array (Array Nat))) := #[#[#[#[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[176, 246, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[223, 241, 252, 255, 255, 255, 255, 255, 255, 255, 255], #[249, 253, 253, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 244, 252, 255, 255, 255, 255, 255, 255, 255, 255], #[234, 254, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[253, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 246, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[239, 253, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[254, 255, 254, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 248, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[251, 255, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 253, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[251, 254, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[254, 255, 254, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 254, 253, 255, 254, 255, 255, 255, 255, 255, 255], #[250, 255, 254, 255, 254, 255, 255, 255, 255, 255, 255], #[254, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]]], #[#[#[217, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[225, 252, 241, 253, 255, 255, 254, 255, 255, 255, 255], #[234, 250, 241, 250, 253, 255, 253, 254, 255, 255, 255]], #[#[255, 254, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[223, 254, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[238, 253, 254, 254, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 248, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[249, 254, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 253, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[247, 254, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 253, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[252, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 254, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[253, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 254, 253, 255, 255, 255, 255, 255, 255, 255, 255], #[250, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[254, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]]], #[#[#[186, 251, 250, 255, 255, 255, 255, 255, 255, 255, 255], #[234, 251, 244, 254, 255, 255, 255, 255, 255, 255, 255], #[251, 251, 243, 253, 254, 255, 254, 255, 255, 255, 255]], #[#[255, 253, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[236, 253, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[251, 253, 253, 254, 254, 255, 255, 255, 255, 255, 255]], #[#[255, 254, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[254, 254, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 254, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[254, 254, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[254, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[254, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]]], #[#[#[248, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[250, 254, 252, 254, 255, 255, 255, 255, 255, 255, 255], #[248, 254, 249, 253, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 253, 253, 255, 255, 255, 255, 255, 255, 255, 255], #[246, 253, 253, 255, 255, 255, 255, 255, 255, 255, 255], #[252, 254, 251, 254, 254, 255, 255, 255, 255, 255, 255]], #[#[255, 254, 252, 255, 255, 255, 255, 255, 255, 255, 255], #[248, 254, 253, 255, 255, 255, 255, 255, 255, 255, 255], #[253, 255, 254, 254, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 251, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[245, 251, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[253, 253, 254, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 251, 253, 255, 255, 255, 255, 255, 255, 255, 255], #[252, 253, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 254, 255, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 252, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[249, 255, 254, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 254, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 255, 253, 255, 255, 255, 255, 255, 255, 255, 255], #[250, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]], #[#[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[254, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255], #[255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]]]]

def vp8TokenProbs : Array (Array (Array (Array Nat))) := #[#[#[#[128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128], #[128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128], #[128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128]], #[#[253, 136, 254, 255, 228, 219, 128, 128, 128, 128, 128], #[189, 129, 242, 255, 227, 213, 255, 219, 128, 128, 128], #[106, 126, 227, 252, 214, 209, 255, 255, 128, 128, 128]], #[#[1, 98, 248, 255, 236, 226, 255, 255, 128, 128, 128], #[181, 133, 238, 254, 221, 234, 255, 154, 128, 128, 128], #[78, 134, 202, 247, 198, 180, 255, 219, 128, 128, 128]], #[#[1, 185, 249, 255, 243, 255, 128, 128, 128, 128, 128], #[184, 150, 247, 255, 236, 224, 128, 128, 128, 128, 128], #[77, 110, 216, 255, 236, 230, 128, 128, 128, 128, 128]], #[#[1, 101, 251, 255, 241, 255, 128, 128, 128, 128, 128], #[170, 139, 241, 252, 236, 209, 255, 255, 128, 128, 128], #[37, 116, 196, 243, 228, 255, 255, 255, 128, 128, 128]], #[#[1, 204, 254, 255, 245, 255, 128, 128, 128, 128, 128], #[207, 160, 250, 255, 238, 128, 128, 128, 128, 128, 128], #[102, 103, 231, 255, 211, 171, 128, 128, 128, 128, 128]], #[#[1, 152, 252, 255, 240, 255, 128, 128, 128, 128, 128], #[177, 135, 243, 255, 234, 225, 128, 128, 128, 128, 128], #[80, 129, 211, 255, 194, 224, 128, 128, 128, 128, 128]], #[#[1, 1, 255, 128, 128, 128, 128, 128, 128, 128, 128], #[246, 1, 255, 128, 128, 128, 128, 128, 128, 128, 128], #[255, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128]]], #[#[#[198, 35, 237, 223, 193, 187, 162, 160, 145, 155, 62], #[131, 45, 198, 221, 172, 176, 220, 157, 252, 221, 1], #[68, 47, 146, 208, 149, 167, 221, 162, 255, 223, 128]], #[#[1, 149, 241, 255, 221, 224, 255, 255, 128, 128, 128], #[184, 141, 234, 253, 222, 220, 255, 199, 128, 128, 128], #[81, 99, 181, 242, 176, 190, 249, 202, 255, 255, 128]], #[#[1, 129, 232, 253, 214, 197, 242, 196, 255, 255, 128], #[99, 121, 210, 250, 201, 198, 255, 202, 128, 128, 128], #[23, 91, 163, 242, 170, 187, 247, 210, 255, 255, 128]], #[#[1, 200, 246, 255, 234, 255, 128, 128, 128, 128, 128], #[109, 178, 241, 255, 231, 245, 255, 255, 128, 128, 128], #[44, 130, 201, 253, 205, 192, 255, 255, 128, 128, 128]], #[#[1, 132, 239, 251, 219, 209, 255, 165, 128, 128, 128], #[94, 136, 225, 251, 218, 190, 255, 255, 128, 128, 128], #[22, 100, 174, 245, 186, 161, 255, 199, 128, 128, 128]], #[#[1, 182, 249, 255, 232, 235, 128, 128, 128, 128, 128], #[124, 143, 241, 255, 227, 234, 128, 128, 128, 128, 128], #[35, 77, 181, 251, 193, 211, 255, 205, 128, 128, 128]], #[#[1, 157, 247, 255, 236, 231, 255, 255, 128, 128, 128], #[121, 141, 235, 255, 225, 227, 255, 255, 128, 128, 128], #[45, 99, 188, 251, 195, 217, 255, 224, 128, 128, 128]], #[#[1, 1, 251, 255, 213, 255, 128, 128, 128, 128, 128], #[203, 1, 248, 255, 255, 128, 128, 128, 128, 128, 128], #[137, 1, 177, 255, 224, 255, 128, 128, 128, 128, 128]]], #[#[#[253, 9, 248, 251, 207, 208, 255, 192, 128, 128, 128], #[175, 13, 224, 243, 193, 185, 249, 198, 255, 255, 128], #[73, 17, 171, 221, 161, 179, 236, 167, 255, 234, 128]], #[#[1, 95, 247, 253, 212, 183, 255, 255, 128, 128, 128], #[239, 90, 244, 250, 211, 209, 255, 255, 128, 128, 128], #[155, 77, 195, 248, 188, 195, 255, 255, 128, 128, 128]], #[#[1, 24, 239, 251, 218, 219, 255, 205, 128, 128, 128], #[201, 51, 219, 255, 196, 186, 128, 128, 128, 128, 128], #[69, 46, 190, 239, 201, 218, 255, 228, 128, 128, 128]], #[#[1, 191, 251, 255, 255, 128, 128, 128, 128, 128, 128], #[223, 165, 249, 255, 213, 255, 128, 128, 128, 128, 128], #[141, 124, 248, 255, 255, 128, 128, 128, 128, 128, 128]], #[#[1, 16, 248, 255, 255, 128, 128, 128, 128, 128, 128], #[190, 36, 230, 255, 236, 255, 128, 128, 128, 128, 128], #[149, 1, 255, 128, 128, 128, 128, 128, 128, 128, 128]], #[#[1, 226, 255, 128, 128, 128, 128, 128, 128, 128, 128], #[247, 192, 255, 128, 128, 128, 128, 128, 128, 128, 128], #[240, 128, 255, 128, 128, 128, 128, 128, 128, 128, 128]], #[#[1, 134, 252, 255, 255, 128, 128, 128, 128, 128, 128], #[213, 62, 250, 255, 255, 128, 128, 128, 128, 128, 128], #[55, 93, 255, 128, 128, 128, 128, 128, 128, 128, 128]], #[#[128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128], #[128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128], #[128, 128, 128, 128, 128, 128, 128, 128, 128, 128, 128]]], #[#[#[202, 24, 213, 235, 186, 191, 220, 160, 240, 175, 255], #[126, 38, 182, 232, 169, 184, 228, 174, 255, 187, 128], #[61, 46, 138, 219, 151, 178, 240, 170, 255, 216, 128]], #[#[1, 112, 230, 250, 199, 191, 247, 159, 255, 255, 128], #[166, 109, 228, 252, 211, 215, 255, 174, 128, 128, 128], #[39, 77, 162, 232, 172, 180, 245, 178, 255, 255, 128]], #[#[1, 52, 220, 246, 198, 199, 249, 220, 255, 255, 128], #[124, 74, 191, 243, 183, 193, 250, 221, 255, 255, 128], #[24, 71, 130, 219, 154, 170, 243, 182, 255, 255, 128]], #[#[1, 182, 225, 249, 219, 240, 255, 224, 128, 128, 128], #[149, 150, 226, 252, 216, 205, 255, 171, 128, 128, 128], #[28, 108, 170, 242, 183, 194, 254, 223, 255, 255, 128]], #[#[1, 81, 230, 252, 204, 203, 255, 192, 128, 128, 128], #[123, 102, 209, 247, 188, 196, 255, 233, 128, 128, 128], #[20, 95, 153, 243, 164, 173, 255, 203, 128, 128, 128]], #[#[1, 222, 248, 255, 216, 213, 128, 128, 128, 128, 128], #[168, 175, 246, 252, 235, 205, 255, 255, 128, 128, 128], #[47, 116, 215, 255, 211, 212, 255, 255, 128, 128, 128]], #[#[1, 121, 236, 253, 212, 214, 255, 255, 128, 128, 128], #[141, 84, 213, 252, 201, 202, 255, 219, 128, 128, 128], #[42, 80, 160, 240, 162, 185, 255, 205, 128, 128, 128]], #[#[1, 1, 255, 128, 128, 128, 128, 128, 128, 128, 128], #[244, 1, 255, 128, 128, 128, 128, 128, 128, 128, 128], #[238, 1, 255, 128, 128, 128, 128, 128, 128, 128, 128]]]]

def vp8AcSteps : Array Nat := #[4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 119, 122, 125, 128, 131, 134, 137, 140, 143, 146, 149, 152, 155, 158, 161, 164, 167, 170, 173, 177, 181, 185, 189, 193, 197, 201, 205, 209, 213, 217, 221, 225, 229, 234, 239, 245, 249, 254, 259, 264, 269, 274, 279, 284]

def vp8DcSteps : Array Nat := #[4, 5, 6, 7, 8, 9, 10, 10, 11, 12, 13, 14, 15, 16, 17, 17, 18, 19, 20, 20, 21, 21, 22, 22, 23, 23, 24, 25, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 91, 93, 95, 96, 98, 100, 101, 102, 104, 106, 108, 110, 112, 114, 116, 118, 122, 124, 126, 128, 130, 132, 134, 136, 138, 140, 143, 145, 148, 151, 154, 157]

structure SaidSegments where
  question : Int
  index : Int
  used : Int
  absolute : Int
  step : (Nat → Int)
  level : (Nat → Int)
  deriving Inhabited

structure SaidProbs where
  map : Int
  skips : Int
  segment : (Nat → Nat)
  skip : Nat
  deriving Inhabited

structure SaidChanges where
  index : Int
  replace : Int
  values : (Nat → Nat)
  deriving Inhabited

structure SaidChances where
  row : Int
  value : Int
  deriving Inhabited

structure SaidFilter where
  index : Int
  simple : Int
  level : Int
  sharpness : Int
  changes : (Nat → Int)
  selected : Int
  deriving Inhabited

structure SaidQuant where
  base : Int
  count : Int
  changes : (Nat → Int)
  selected : Int
  deriving Inhabited

structure SaidParts where
  first : (Nat → Nat)
  stop : (Nat → Nat)
  «at» : Nat
  bytes : Nat
  count : Int
  last : Int
  deriving Inhabited

structure SaidSource where
  «end» : Nat
  deriving Inhabited

structure SaidFile where
  size : Nat
  width : Int
  height : Int
  kept : Int
  deriving Inhabited

structure SaidBools where
  «at» : Nat
  range : Nat
  value : Nat
  missing : Int
  deriving Inhabited

structure State where
  saidSegments : SaidSegments
  saidProbs : SaidProbs
  saidChanges : SaidChanges
  saidChances : SaidChances
  saidFilter : SaidFilter
  saidQuant : SaidQuant
  saidParts : SaidParts
  saidSource : SaidSource
  saidFile : SaidFile
  saidPhase : Int
  saidFirst : Int
  saidBools : SaidBools
  deriving Inhabited

structure Any where
  chance : Int
  vp8Limit : Int
  vp8Step : Int
  deriving Inhabited

/-- vp8_first_part() -/
def vp8FirstPart (any : Any) (s : State) (p : Nat → Nat) (n : Nat) (w : Int) (h : Int) : Int :=
  ((if ((((((((decide (n < 10)) || ((Int.bmod (((((((p 0) : Nat) : Int) % 2 ^ 32).toNat &&& 25) : Nat) : Int) (2 ^ 32)) != 16)) || ((((p 3) : Nat) : Int) != 157)) || ((((p 4) : Nat) : Int) != 1)) || ((((p 5) : Nat) : Int) != 42)) || (((((p 6) : Nat) : Int) + (256 * (Int.tmod (((p 7) : Nat) : Int) 64))) != w)) || (((((p 8) : Nat) : Int) + (256 * (Int.tmod (((p 9) : Nat) : Int) 64))) != h)) || (decide ((((((((p 0) : Nat) : Int).tdiv 32) + (8 * (((p 1) : Nat) : Int))) + (2048 * (((p 2) : Nat) : Int))) % 2 ^ 32).toNat > ((n + (2 ^ 32 - 10)) % 2 ^ 32)))) then (-1) else ((((((p 0) : Nat) : Int).tdiv 32) + (8 * (((p 1) : Nat) : Int))) + (2048 * (((p 2) : Nat) : Int)))) : Int)

/-- vp8_says_segments() -/
def vp8SaysSegments (any : Any) (s : State) : State :=
  let s := { s with saidSegments.absolute := 0 }
  let s := { s with saidSegments.used := s.saidSegments.absolute }
  let s := { s with saidSegments.index := s.saidSegments.used }
  let s := { s with saidSegments.question := s.saidSegments.index }
  let s := { s with saidSegments.step := fun «array index» => if «array index» = 3 then 0 else s.saidSegments.step «array index» }
  let s := { s with saidSegments.step := fun «array index» => if «array index» = 2 then (s.saidSegments.step 3) else s.saidSegments.step «array index» }
  let s := { s with saidSegments.step := fun «array index» => if «array index» = 1 then (s.saidSegments.step 2) else s.saidSegments.step «array index» }
  let s := { s with saidSegments.step := fun «array index» => if «array index» = 0 then (s.saidSegments.step 1) else s.saidSegments.step «array index» }
  let s := { s with saidSegments.level := fun «array index» => if «array index» = 3 then 0 else s.saidSegments.level «array index» }
  let s := { s with saidSegments.level := fun «array index» => if «array index» = 2 then (s.saidSegments.level 3) else s.saidSegments.level «array index» }
  let s := { s with saidSegments.level := fun «array index» => if «array index» = 1 then (s.saidSegments.level 2) else s.saidSegments.level «array index» }
  let s := { s with saidSegments.level := fun «array index» => if «array index» = 0 then (s.saidSegments.level 1) else s.saidSegments.level «array index» }
  let s := { s with saidProbs.map := 0 }
  let s := { s with saidProbs.segment := fun «array index» => if «array index» = 2 then 0 else s.saidProbs.segment «array index» }
  let s := { s with saidProbs.segment := fun «array index» => if «array index» = 1 then (s.saidProbs.segment 2) else s.saidProbs.segment «array index» }
  let s := { s with saidProbs.segment := fun «array index» => if «array index» = 0 then (s.saidProbs.segment 1) else s.saidProbs.segment «array index» }
  s

/-- vp8_segment_bits() -/
def vp8SegmentBits (any : Any) (s : State) : Int :=
  let q : Int := s.saidSegments.question
  ((if (q == 4) then 7 else ((if (q == 5) then 6 else ((if (q == 7) then 8 else 1) : Int)) : Int)) : Int)

/-- vp8_segment_signed() -/
def vp8SegmentSigned (any : Any) (s : State) : Int :=
  (((s.saidSegments.question == 4) || (s.saidSegments.question == 5)).toNat : Int)

/-- vp8_says_map() -/
def vp8SaysMap (any : Any) (s : State) : State :=
  let s := { s with saidSegments.index := 0 }
  let s := { s with saidSegments.question := ((if (s.saidProbs.map != 0) then 6 else 8) : Int) }
  s

/-- vp8_segment_next() -/
def vp8SegmentNext (any : Any) (s : State) : State :=
  let s := { s with saidSegments.index := (s.saidSegments.index + 1) }
  let s := { s with saidSegments.question := ((if (s.saidSegments.index == 3) then 8 else 6) : Int) }
  s

/-- vp8_segment_answer() -/
def vp8SegmentAnswer (any : Any) (s : State) (v : Int) : State :=
  let i : Int := s.saidSegments.index
  let question := s.saidSegments.question
  if question == 0 then
    let s := { s with saidSegments.used := v }
    let s := { s with saidSegments.question := ((if (v != 0) then 1 else 8) : Int) }
    let s := if (v != 0) then
        let s := { s with saidProbs.segment := fun «array index» => if «array index» = 2 then 255 else s.saidProbs.segment «array index» }
        let s := { s with saidProbs.segment := fun «array index» => if «array index» = 1 then (s.saidProbs.segment 2) else s.saidProbs.segment «array index» }
        let s := { s with saidProbs.segment := fun «array index» => if «array index» = 0 then (s.saidProbs.segment 1) else s.saidProbs.segment «array index» }
        s
      else
        s
    s
  else if question == 1 then
    let s := { s with saidProbs.map := v }
    let s := { s with saidSegments.question := 2 }
    s
  else if question == 2 then
    let s := if (v != 0) then
        let s := { s with saidSegments.question := 3 }
        s
      else
        let s := (vp8SaysMap any s)
        s
    s
  else if question == 3 then
    let s := { s with saidSegments.absolute := v }
    let s := { s with saidSegments.question := 4 }
    s
  else if question == 4 then
    let s := { s with saidSegments.step := fun «array index» => if «array index» = i.toNat then v else s.saidSegments.step «array index» }
    let s := { s with saidSegments.index := ((if (i == 3) then 0 else (i + 1)) : Int) }
    let s := { s with saidSegments.question := ((if (i == 3) then 5 else 4) : Int) }
    s
  else if question == 5 then
    let s := { s with saidSegments.level := fun «array index» => if «array index» = i.toNat then v else s.saidSegments.level «array index» }
    let s := { s with saidSegments.index := (s.saidSegments.index + 1) }
    let s := if (s.saidSegments.index == 4) then
        let s := (vp8SaysMap any s)
        s
      else
        s
    s
  else if question == 6 then
    let s := if (v != 0) then
        let s := { s with saidSegments.question := 7 }
        s
      else
        let s := (vp8SegmentNext any s)
        s
    s
  else
    let s := { s with saidProbs.segment := fun «array index» => if «array index» = i.toNat then (v % 2 ^ 8).toNat else s.saidProbs.segment «array index» }
    let s := (vp8SegmentNext any s)
    s

/-- vp8_says_changes() -/
def vp8SaysChanges (any : Any) (s : State) : State :=
  let s := { s with saidChanges.index := 0 }
  s

/-- vp8_update_chance() -/
def vp8UpdateChance (any : Any) (s : State) : Int :=
  ((vp8UpdateProbs[(s.saidChances.row.tdiv 24).toNat]![(Int.tmod (s.saidChances.row.tdiv 3) 8).toNat]![(Int.tmod s.saidChances.row 3).toNat]![s.saidChanges.index.toNat]! : Nat) : Int)

/-- vp8_usual_chance() -/
def vp8UsualChance (any : Any) (s : State) : Int :=
  ((vp8TokenProbs[(s.saidChances.row.tdiv 24).toNat]![(Int.tmod (s.saidChances.row.tdiv 3) 8).toNat]![(Int.tmod s.saidChances.row 3).toNat]![s.saidChanges.index.toNat]! : Nat) : Int)

/-- vp8_change_answer() -/
def vp8ChangeAnswer (any : Any) (s : State) (v : Int) : State :=
  let i : Int := s.saidChanges.index
  let s := { s with saidChanges.values := fun «array index» => if «array index» = i.toNat then (v % 2 ^ 8).toNat else s.saidChanges.values «array index» }
  let s := { s with saidChanges.index := (s.saidChanges.index + 1) }
  s

/-- vp8_says_chances() -/
def vp8SaysChances (any : Any) (s : State) : State :=
  let s := { s with saidChances.row := 0 }
  s

/-- vp8_says_context_end() -/
def vp8SaysContextEnd (any : Any) (s : State) : State :=
  let s := if (((((decide (any.chance ≥ 0)) && (decide (any.chance < 2048))) && (decide ((Int.tmod (any.chance.tdiv 16) 4) < 3))) && (decide ((Int.tmod any.chance 16) < 11))) && ((((any.chance.tdiv 64) * 3) + (Int.tmod (any.chance.tdiv 16) 4)) == s.saidChances.row)) then
      let s := { s with saidChances.value := (((s.saidChanges.values (Int.tmod any.chance 16).toNat) : Nat) : Int) }
      s
    else
      s
  let s := { s with saidChances.row := (s.saidChances.row + 1) }
  s

/-- vp8_says_smoothing() -/
def vp8SaysSmoothing (any : Any) (s : State) : State :=
  let s := { s with saidFilter.selected := 0 }
  let s := { s with saidFilter.sharpness := s.saidFilter.selected }
  let s := { s with saidFilter.level := s.saidFilter.sharpness }
  let s := { s with saidFilter.simple := s.saidFilter.level }
  let s := { s with saidFilter.index := s.saidFilter.simple }
  let s := { s with saidFilter.changes := fun «array index» => if «array index» = 3 then 0 else s.saidFilter.changes «array index» }
  let s := { s with saidFilter.changes := fun «array index» => if «array index» = 2 then (s.saidFilter.changes 3) else s.saidFilter.changes «array index» }
  let s := { s with saidFilter.changes := fun «array index» => if «array index» = 1 then (s.saidFilter.changes 2) else s.saidFilter.changes «array index» }
  let s := { s with saidFilter.changes := fun «array index» => if «array index» = 0 then (s.saidFilter.changes 1) else s.saidFilter.changes «array index» }
  let s := { s with saidFilter.changes := fun «array index» => if «array index» = 7 then 0 else s.saidFilter.changes «array index» }
  let s := { s with saidFilter.changes := fun «array index» => if «array index» = 6 then (s.saidFilter.changes 7) else s.saidFilter.changes «array index» }
  let s := { s with saidFilter.changes := fun «array index» => if «array index» = 5 then (s.saidFilter.changes 6) else s.saidFilter.changes «array index» }
  let s := { s with saidFilter.changes := fun «array index» => if «array index» = 4 then (s.saidFilter.changes 5) else s.saidFilter.changes «array index» }
  s

/-- vp8_filter_bits() -/
def vp8FilterBits (any : Any) (s : State) : Int :=
  let i : Int := s.saidFilter.index
  ((if (i == 1) then 6 else ((if (i == 2) then 3 else ((if (decide (i < 5)) then 1 else 6) : Int)) : Int)) : Int)

/-- vp8_filter_signed() -/
def vp8FilterSigned (any : Any) (s : State) : Int :=
  ((decide (s.saidFilter.index ≥ 5)).toNat : Int)

/-- vp8_filter_answer() -/
def vp8FilterAnswer (any : Any) (s : State) (v : Int) : State :=
  let i : Int := s.saidFilter.index
  let s := { s with saidFilter.index := (s.saidFilter.index + 1) }
  let s := if (i == 0) then
      let s := { s with saidFilter.simple := v }
      s
    else
      let s := if (i == 1) then
          let s := { s with saidFilter.level := v }
          s
        else
          let s := if (i == 2) then
              let s := { s with saidFilter.sharpness := v }
              s
            else
              let s := if (decide (i ≥ 5)) then
                  let s := { s with saidFilter.changes := fun «array index» => if «array index» = (i - 5).toNat then v else s.saidFilter.changes «array index» }
                  s
                else
                  let s := if (!(v != 0)) then
                      let s := { s with saidFilter.index := 13 }
                      s
                    else
                      s
                  s
              s
          s
      s
  s

/-- vp8_filter_level() -/
def vp8FilterLevel (any : Any) (s : State) : State :=
  let level : Int := s.saidFilter.level
  let index : Int := ((s.saidSegments.level (((any.vp8Limit % 2 ^ 32).toNat % 8) / 2)) + ((if (s.saidSegments.absolute != 0) then 0 else level) : Int))
  let base : Int := (((if (decide (index ≤ 0)) then 0 else ((if (decide (index < 63)) then index else 63) : Int)) : Int) + (s.saidFilter.changes 0))
  let v : Int := (base + ((if ((((any.vp8Limit % 2 ^ 32).toNat % 8) % 2) != 0) then (s.saidFilter.changes 4) else 0) : Int))
  let s := { s with saidFilter.selected := ((if (decide (v ≤ 0)) then 0 else ((if (decide (v < ((if (level != 0) then 63 else 0) : Int))) then v else ((if (level != 0) then 63 else 0) : Int)) : Int)) : Int) }
  s

/-- vp8_outer() -/
def vp8Outer (any : Any) (s : State) : Int :=
  (((2 * s.saidFilter.selected) + ((if (((if ((s.saidFilter.sharpness != 0) && (decide ((s.saidFilter.selected.tdiv ((if (decide (s.saidFilter.sharpness > 4)) then 4 else ((if (s.saidFilter.sharpness != 0) then 2 else 1) : Int)) : Int)) > (9 - s.saidFilter.sharpness)))) then (9 - s.saidFilter.sharpness) else (s.saidFilter.selected.tdiv ((if (decide (s.saidFilter.sharpness > 4)) then 4 else ((if (s.saidFilter.sharpness != 0) then 2 else 1) : Int)) : Int))) : Int) != 0) then ((if ((s.saidFilter.sharpness != 0) && (decide ((s.saidFilter.selected.tdiv ((if (decide (s.saidFilter.sharpness > 4)) then 4 else ((if (s.saidFilter.sharpness != 0) then 2 else 1) : Int)) : Int)) > (9 - s.saidFilter.sharpness)))) then (9 - s.saidFilter.sharpness) else (s.saidFilter.selected.tdiv ((if (decide (s.saidFilter.sharpness > 4)) then 4 else ((if (s.saidFilter.sharpness != 0) then 2 else 1) : Int)) : Int))) : Int) else 1) : Int)) + 4)

/-- vp8_inner() -/
def vp8Inner (any : Any) (s : State) : Int :=
  ((2 * s.saidFilter.selected) + ((if (((if ((s.saidFilter.sharpness != 0) && (decide ((s.saidFilter.selected.tdiv ((if (decide (s.saidFilter.sharpness > 4)) then 4 else ((if (s.saidFilter.sharpness != 0) then 2 else 1) : Int)) : Int)) > (9 - s.saidFilter.sharpness)))) then (9 - s.saidFilter.sharpness) else (s.saidFilter.selected.tdiv ((if (decide (s.saidFilter.sharpness > 4)) then 4 else ((if (s.saidFilter.sharpness != 0) then 2 else 1) : Int)) : Int))) : Int) != 0) then ((if ((s.saidFilter.sharpness != 0) && (decide ((s.saidFilter.selected.tdiv ((if (decide (s.saidFilter.sharpness > 4)) then 4 else ((if (s.saidFilter.sharpness != 0) then 2 else 1) : Int)) : Int)) > (9 - s.saidFilter.sharpness)))) then (9 - s.saidFilter.sharpness) else (s.saidFilter.selected.tdiv ((if (decide (s.saidFilter.sharpness > 4)) then 4 else ((if (s.saidFilter.sharpness != 0) then 2 else 1) : Int)) : Int))) : Int) else 1) : Int))

/-- vp8_interior() -/
def vp8Interior (any : Any) (s : State) : Int :=
  ((if (s.saidFilter.simple != 0) then 255 else ((if (((if ((s.saidFilter.sharpness != 0) && (decide ((s.saidFilter.selected.tdiv ((if (decide (s.saidFilter.sharpness > 4)) then 4 else ((if (s.saidFilter.sharpness != 0) then 2 else 1) : Int)) : Int)) > (9 - s.saidFilter.sharpness)))) then (9 - s.saidFilter.sharpness) else (s.saidFilter.selected.tdiv ((if (decide (s.saidFilter.sharpness > 4)) then 4 else ((if (s.saidFilter.sharpness != 0) then 2 else 1) : Int)) : Int))) : Int) != 0) then ((if ((s.saidFilter.sharpness != 0) && (decide ((s.saidFilter.selected.tdiv ((if (decide (s.saidFilter.sharpness > 4)) then 4 else ((if (s.saidFilter.sharpness != 0) then 2 else 1) : Int)) : Int)) > (9 - s.saidFilter.sharpness)))) then (9 - s.saidFilter.sharpness) else (s.saidFilter.selected.tdiv ((if (decide (s.saidFilter.sharpness > 4)) then 4 else ((if (s.saidFilter.sharpness != 0) then 2 else 1) : Int)) : Int))) : Int) else 1) : Int)) : Int)

/-- vp8_rough() -/
def vp8Rough (any : Any) (s : State) : Int :=
  ((if (s.saidFilter.simple != 0) then 0 else ((if (decide (s.saidFilter.selected ≥ 40)) then 3 else ((if (decide (s.saidFilter.selected ≥ 15)) then 2 else 1) : Int)) : Int)) : Int)

/-- vp8_quant_base() -/
def vp8QuantBase (any : Any) (s : State) (v : Int) : State :=
  let s := { s with saidQuant.base := v }
  let s := { s with saidQuant.count := 0 }
  s

/-- vp8_quant_answer() -/
def vp8QuantAnswer (any : Any) (s : State) (v : Int) : State :=
  let i : Int := s.saidQuant.count
  let s := { s with saidQuant.changes := fun «array index» => if «array index» = i.toNat then v else s.saidQuant.changes «array index» }
  let s := { s with saidQuant.count := (s.saidQuant.count + 1) }
  s

/-- vp8_step_of() -/
def vp8StepOf (any : Any) (s : State) (index : Int) : Int :=
  let second : Int := ((((vp8AcSteps[((if (decide ((index + (s.saidQuant.changes 2)) ≤ 0)) then 0 else ((if (decide ((index + (s.saidQuant.changes 2)) < 127)) then (index + (s.saidQuant.changes 2)) else 127) : Int)) : Int).toNat]! : Nat) : Int) * 155).tdiv 100)
  let k : Int := (Int.bmod (((((any.vp8Step % 2 ^ 32).toNat % 32) % 8) : Nat) : Int) (2 ^ 32))
  ((if (k == 0) then 1 else ((if (k == 2) then (2 * ((vp8DcSteps[((if (decide ((index + (s.saidQuant.changes 1)) ≤ 0)) then 0 else ((if (decide ((index + (s.saidQuant.changes 1)) < 127)) then (index + (s.saidQuant.changes 1)) else 127) : Int)) : Int).toNat]! : Nat) : Int)) else ((if (k == 3) then ((if (decide (second < 8)) then 8 else second) : Int) else ((if (k == 4) then ((vp8DcSteps[((if (decide ((index + (s.saidQuant.changes 3)) ≤ 0)) then 0 else ((if (decide ((index + (s.saidQuant.changes 3)) < 117)) then (index + (s.saidQuant.changes 3)) else 117) : Int)) : Int).toNat]! : Nat) : Int) else ((if (k == 5) then ((vp8AcSteps[((if (decide ((index + (s.saidQuant.changes 4)) ≤ 0)) then 0 else ((if (decide ((index + (s.saidQuant.changes 4)) < 127)) then (index + (s.saidQuant.changes 4)) else 127) : Int)) : Int).toNat]! : Nat) : Int) else ((if (k == 6) then ((vp8DcSteps[((if (decide ((index + (s.saidQuant.changes 0)) ≤ 0)) then 0 else ((if (decide ((index + (s.saidQuant.changes 0)) < 127)) then (index + (s.saidQuant.changes 0)) else 127) : Int)) : Int).toNat]! : Nat) : Int) else ((vp8AcSteps[((if (decide (index ≤ 0)) then 0 else ((if (decide (index < 127)) then index else 127) : Int)) : Int).toNat]! : Nat) : Int)) : Int)) : Int)) : Int)) : Int)) : Int)) : Int)

/-- vp8_quant_step() -/
def vp8QuantStep (any : Any) (s : State) : State :=
  let s := { s with saidQuant.selected := (vp8StepOf any s ((s.saidSegments.step (((any.vp8Step % 2 ^ 32).toNat % 32) / 8)) + ((if (s.saidSegments.absolute != 0) then 0 else s.saidQuant.base) : Int))) }
  s

/-- vp8_parts_answer() -/
def vp8PartsAnswer (any : Any) (s : State) (v : Int) : State :=
  let s := { s with saidParts.last := ((1 * 2 ^ v.toNat) - 1) }
  let s := { s with saidParts.«at» := ((s.saidSource.«end» + ((3 * s.saidParts.last) % 2 ^ 32).toNat) % 2 ^ 32) }
  let s := { s with saidParts.count := 0 }
  let s := if (decide (s.saidParts.«at» ≥ s.saidFile.size)) then
      let s := { s with saidPhase := 8 }
      s
    else
      let s := { s with saidParts.bytes := ((s.saidFile.size + (2 ^ 32 - s.saidParts.«at»)) % 2 ^ 32) }
      s
  s

/-- vp8_part_bytes() -/
def vp8PartBytes (any : Any) (s : State) (data : Nat → Nat) (i : Int) : Nat :=
  let «at» : Nat := ((s.saidSource.«end» + ((3 * i) % 2 ^ 32).toNat) % 2 ^ 32)
  let length : Nat := ((((((data «at») : Nat) : Int) + (256 * (((data ((«at» + 1) % 2 ^ 32)) : Nat) : Int))) + (65536 * (((data ((«at» + 2) % 2 ^ 32)) : Nat) : Int))) % 2 ^ 32).toNat
  let left : Nat := ((s.saidFile.size + (2 ^ 32 - s.saidParts.«at»)) % 2 ^ 32)
  ((if (decide (length < left)) then length else left) : Nat)

/-- vp8_part_answer() -/
def vp8PartAnswer (any : Any) (s : State) (data : Nat → Nat) : State :=
  let i : Int := s.saidParts.count
  let n : Nat := ((if (decide (i < s.saidParts.last)) then (vp8PartBytes any s data i) else ((s.saidFile.size + (2 ^ 32 - s.saidParts.«at»)) % 2 ^ 32)) : Nat)
  let s := if ((i == s.saidParts.last) && (!(n != 0))) then
      let s := { s with saidPhase := 8 }
      s
    else
      let s := { s with saidParts.first := fun «array index» => if «array index» = i.toNat then s.saidParts.«at» else s.saidParts.first «array index» }
      let s := { s with saidParts.«at» := ((s.saidParts.«at» + n) % 2 ^ 32) }
      let s := { s with saidParts.stop := fun «array index» => if «array index» = i.toNat then s.saidParts.«at» else s.saidParts.stop «array index» }
      let s := { s with saidParts.count := (s.saidParts.count + 1) }
      s
  s

/-- vp8_begin_file() -/
def vp8BeginFile (any : Any) (s : State) (first : Int) : State :=
  let s := { s with saidFirst := first }
  let s := { s with saidSource.«end» := (((if (decide (first < 0)) then 0 else (10 + first)) : Int) % 2 ^ 32).toNat }
  let s := { s with saidBools.«at» := 10 }
  let s := { s with saidBools.value := 9223372036854775808 }
  let s := { s with saidBools.range := 255 }
  let s := { s with saidBools.missing := ((first == 0).toNat : Int) }
  s

end Kotsubu.Spec.Vp8.HeaderFollowed
