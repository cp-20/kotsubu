import Spec.MovieRight
import Spec.Origin
import Spec.WebpWritten

/-! # Two small animations, so that the theorems aren't about nothing

If a premise of `movie_right` or `written_strict` could never be true, the theorem would still be right, and useless. The same if somebody
makes premises and conclusion stronger together by mistake. So here are files that the package has made, and Lean calculates that all premises are
true for them. It runs the definitions as compiled programs for that (`native_decide`). Nothing else depends on this file. -/

namespace Kotsubu.Spec.MovieExample

open MovieRight Webp.Written

/- ---- Files ---- -/

/-- One red pixel for 100 ms, and then another one -/
def gif : File := ⟨#[
  71, 73, 70, 56, 57, 97, 1, 0, 1, 0, 128, 0, 0, 255, 0, 0, 0, 0, 255, 33, 249, 4, 4, 10, 0, 1, 0, 44, 0, 0, 0, 0, 1, 0, 1, 0, 0,
  2, 2, 68, 1, 0, 33, 249, 4, 4, 10, 0, 1, 0, 44, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 68, 1, 0, 59]⟩

/-- What convert() gives for it at quality 100 -/
def webp : File := ⟨#[
  82, 73, 70, 70, 128, 0, 0, 0, 87, 69, 66, 80, 86, 80, 56, 88, 10, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65, 78, 73, 77, 6, 0,
  0, 0, 0, 0, 0, 0, 1, 0, 65, 78, 77, 70, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 2, 86, 80, 56, 76, 20, 0,
  0, 0, 47, 0, 0, 0, 0, 135, 16, 243, 31, 243, 31, 3, 0, 0, 0, 32, 34, 98, 2, 0, 65, 78, 77, 70, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 86, 80, 56, 76, 8, 0, 0, 0, 47, 0, 0, 0, 16, 136, 136, 8]⟩

/-- The same as PNG -/
def png : File := ⟨#[
  137, 80, 78, 71, 13, 10, 26, 10, 0, 0, 0, 13, 73, 72, 68, 82, 0, 0, 0, 1, 0, 0, 0, 1, 8, 6, 0, 0, 0, 31, 21, 196, 137, 0, 0, 0,
  8, 97, 99, 84, 76, 0, 0, 0, 2, 0, 0, 0, 1, 132, 138, 163, 230, 0, 0, 0, 26, 102, 99, 84, 76, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 3, 232, 0, 0, 179, 126, 99, 205, 0, 0, 0, 13, 73, 68, 65, 84, 120, 94, 99, 248, 207, 192,
  240, 31, 0, 5, 0, 1, 255, 53, 6, 123, 146, 0, 0, 0, 26, 102, 99, 84, 76, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 100, 3, 232, 0, 0, 40, 13, 137, 25, 0, 0, 0, 17, 102, 100, 65, 84, 0, 0, 0, 2, 120, 94, 99, 248, 207, 192, 240, 31, 0,
  5, 0, 1, 255, 38, 10, 213, 235, 0, 0, 0, 0, 73, 69, 78, 68, 174, 66, 96, 130]⟩

/-- The second pixel is transparent, so the first one stays there. -/
def holeGif : File := ⟨#[
  71, 73, 70, 56, 57, 97, 1, 0, 1, 0, 128, 0, 0, 255, 0, 0, 0, 0, 255, 33, 249, 4, 4, 10, 0, 1, 0, 44, 0, 0, 0, 0, 1, 0, 1, 0, 0,
  2, 2, 68, 1, 0, 33, 249, 4, 5, 10, 0, 1, 0, 44, 0, 0, 0, 0, 1, 0, 1, 0, 0, 2, 2, 76, 1, 0, 59]⟩

/-- What convert() gives for that -/
def holeWebp : File := ⟨#[
  82, 73, 70, 70, 128, 0, 0, 0, 87, 69, 66, 80, 86, 80, 56, 88, 10, 0, 0, 0, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 65, 78, 73, 77, 6, 0,
  0, 0, 0, 0, 0, 0, 1, 0, 65, 78, 77, 70, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 100, 0, 0, 2, 86, 80, 56, 76, 20, 0,
  0, 0, 47, 0, 0, 0, 0, 135, 16, 243, 31, 243, 31, 3, 0, 0, 0, 32, 34, 98, 2, 0, 65, 78, 77, 70, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 100, 0, 0, 0, 86, 80, 56, 76, 8, 0, 0, 0, 47, 0, 0, 0, 16, 136, 136, 8]⟩

/- ---- What Lean calculates ---- -/

/-- What a reader has read, if it has -/
def value {α : Type} (x : Read α) (ok : x.toOption.isSome = true) : α := x.toOption.get ok

theorem value_ok {α : Type} {x : Read α} (ok : x.toOption.isSome = true) : x = .ok (value x ok) := by
  cases x with
  | ok _ => rfl
  | error _ => simp [Except.toOption] at ok

instance (claims : Claims) : Decidable (All claims) := inferInstanceAs (Decidable (∀ claim ∈ claims, claim.2 = true))

/-- These files only have kinds that the definition reads itself. -/
def nobody : Trusted where
  read _ := .error (.unsupported "nothing")
  svg _ := false
  measure _ := .error (.unsupported "nothing")
  strict _ := false
  close _ _ _ := false

def red : Picture := .make 1 1 fun _ _ => ⟨255, 0, 0, 255⟩
def hole : Picture := .make 1 1 fun _ _ => default

/-- The list between both files: what each frame of the source has, and what each screen shows -/
def between (second : Picture) : Between := { frames := [red, second], reduced := [red, red] }

def resultOf (f : Format) (file : File) : Result := { file, format := f.kind.name, contentType := f.kind.type, w := 1, h := 1, frames := 2 }

/-- All premises of `movie_right` for one of these conversions, and so its conclusion -/
macro "example_right" source:ident target:ident b:term : term => `(
  movie_right (b := $b) (ms := [100, 100]) (plays := some 1) (profile := none) (by decide) (value_ok $source) (by native_decide) (value_ok $target)
    { allowed := by native_decide, together := by native_decide, holds := by native_decide, box := by native_decide }
    { size := by native_decide, frames := by native_decide, format := by native_decide, type := by native_decide }
    { sound := by native_decide, kind := by native_decide, parts := rfl, reduced := by native_decide, times := by native_decide,
      plays := by native_decide, profile := by native_decide }
    { strict := by native_decide, small := by native_decide, sound := by native_decide, fits := by native_decide, size := by native_decide,
      moves := by native_decide, keeps := by native_decide, times := by native_decide, plays := by native_decide, profile := by native_decide,
      quality := by native_decide, exact := fun _ => by native_decide, close := fun lossy => absurd lossy.1 (by native_decide) })

def webpJob : Job := { file := gif, format := .webp, quality := 100 }
theorem gifReads : (webpJob.source nobody).toOption.isSome = true := by native_decide
theorem webpReads : (({ file := webp } : Request).source nobody).toOption.isSome = true := by native_decide
theorem webp_right : Correct nobody webpJob (resultOf .webp webp) := example_right gifReads webpReads (between red)

def pngJob : Job := { file := gif, format := .png, quality := 100 }
theorem gifReadsToo : (pngJob.source nobody).toOption.isSome = true := by native_decide
theorem pngReads : (({ file := png } : Request).source nobody).toOption.isSome = true := by native_decide
theorem png_right : Correct nobody pngJob (resultOf .png png) := example_right gifReadsToo pngReads (between red)

def holeJob : Job := { file := holeGif, format := .webp, quality := 100 }
theorem holeReads : (holeJob.source nobody).toOption.isSome = true := by native_decide
theorem holeWebpReads : (({ file := holeWebp } : Request).source nobody).toOption.isSome = true := by native_decide
theorem hole_right : Correct nobody holeJob (resultOf .webp holeWebp) := example_right holeReads holeWebpReads (between hole)

/- ---- The bytes of the first WebP file ---- -/

instance hasDecidable (f : File) : ∀ (p : Nat) (l : List Nat), Decidable (Has f p l)
  | p, [] => inferInstanceAs (Decidable (p ≤ f.size))
  | p, b :: more => @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (hasDecidable f (p + 1) more))

theorem done {x : Read Unit} (ok : x.toOption.isSome = true) : x = .ok () := value_ok ok

/-- What a payload shows, as the reader of the definition says -/
def parts (from' size : Nat) : Read (List Webp.Chunk × Nat × Nat × Image) := do
  let payload := webp.extract from' (from' + size)
  let chunks ← Webp.readChunks payload payload.size 0
  return (chunks, ← Webp.readFrame chunks)

theorem firstReads : (parts 68 28).toOption.isSome = true := by native_decide
theorem secondReads : (parts 120 16).toOption.isSome = true := by native_decide

/-- The two frames that the writer wanted: red in place of everything, and then something transparent that changes nothing -/
def first : Frame := { place := ⟨0, 0, 1, 1⟩, time := 100, front := false, image := (value _ firstReads).2.2.2, size := 28 }
def second : Frame := { place := ⟨0, 0, 1, 1⟩, time := 100, front := true, image := (value _ secondReads).2.2.2, size := 16 }

theorem shows_of {from' size : Nat} (ok : (parts from' size).toOption.isSome = true) (one : (value _ ok).2.1 = 1 ∧ (value _ ok).2.2.1 = 1)
    (only : ((value _ ok).1.all fun c => c.is "ALPH" || c.is "VP8 " || c.is "VP8L" || c.place.isNone) = true) :
    Shows (webp.extract from' (from' + size)) 1 1 (value _ ok).2.2.2 := by
  have all := value_ok ok
  generalize value _ ok = v at all one only
  obtain ⟨chunks, w, h, image⟩ := v
  obtain ⟨rfl, rfl⟩ := one
  simp only [parts, bind, Except.bind, pure, Except.pure] at all
  split at all
  · simp at all
  · rename_i c read
    split at all
    · simp at all
    · rename_i p picture
      simp only [Except.ok.injEq, Prod.mk.injEq] at all
      obtain ⟨rfl, rfl⟩ := all
      exact ⟨_, read, only, picture⟩

theorem strictly_of {from' size : Nat} (ok : (Webp.strictChunks (webp.extract from' (from' + size)) 0).toOption.isSome = true)
    (picture : (Webp.strictPicture 1 1 (value _ ok)).toOption.isSome = true) : Strictly (webp.extract from' (from' + size)) 1 1 :=
  ⟨value _ ok, value_ok ok, done picture⟩

-- Lean would write out all of its bytes when it compares two places.
attribute [local irreducible] webp

theorem holds : Holds webp 1 1 18 0 1 none 30 [first, second] where
  sides := by decide
  small := by native_decide
  numbers := by decide
  riff := by native_decide
  canvas := by native_decide
  profile := rfl
  plays := by native_decide
  some := by simp
  frames := ⟨{ good := { corner := by decide, sides := by decide, inside := by decide, time := by decide, size := by decide }
               head := by native_decide, inside := by native_decide, payload := shows_of firstReads (by native_decide) (by native_decide) },
             { good := { corner := by decide, sides := by decide, inside := by decide, time := by decide, size := by decide }
               head := by native_decide, inside := by native_decide, payload := shows_of secondReads (by native_decide) (by native_decide) },
             show 30 + 14 + 24 + first.size + 24 + second.size = webp.size by native_decide⟩

theorem clean : Clean webp 1 1 18 0 none 30 [first, second] where
  bits := by decide
  alpha := .inl (by decide)
  background := rfl
  fits := by simp
  padded := by simp
  payloads := ⟨strictly_of (by native_decide) (by native_decide), strictly_of (by native_decide) (by native_decide), trivial⟩

example : readWebp webp = .ok (movieOf 1 1 1 none [first, second]) := written holds
example : Webp.strict webp = .ok () := written_strict holds clean

end Kotsubu.Spec.MovieExample
