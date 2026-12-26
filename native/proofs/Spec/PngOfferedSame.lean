import Spec.PngFollowed
import Spec.PngOffered

/-! # The numbers of the PNG reader in C are those of the chunks

The proofs of png-reader.c only have numbers for the data that it offers: the place of the chunk, how much of
it the decompressor has, and which number its first byte has in the stream (`stream` in png-reader.h, from
png_says_stream() in native/proofs/memory/png-says.h). Before each call of zlib_read() they show that as many
bytes have arrived as `stream + fed`, and that the next ones come from place `at + 8 + fed` of the file. Here
follows that these are the steps of `Offers`. -/

namespace Kotsubu.Spec.Png.Places

open Followed (Any pngSaysStream)

/-- What the reader in C does with the chunks. `any` and `s` don't matter: this function only has numbers. -/
inductive Walks (any : Any) (s : Followed.State) (f : File) : (at' fed stream : Nat) → (got : File) → Prop where
  | start : Walks any s f 8 0 0 .empty
  | data {at' fed stream got} (size : Nat) (before : Walks any s f at' fed stream got) (image : typeAt f at' "IDAT" = true)
      (new : fed ≤ size) (inside : size ≤ lengthAt f at') (there : at' + 8 + size ≤ f.size) :
    Walks any s f at' size stream (got ++ f.extract (at' + 8 + fed) (at' + 8 + size))
  | next {at' fed stream got} (before : Walks any s f at' fed stream got) (goes : typeAt f at' "IEND" = false)
      (all : typeAt f at' "IDAT" = true → fed = lengthAt f at') (there : at' + 12 + lengthAt f at' ≤ f.size) :
    Walks any s f (at' + 12 + lengthAt f at') 0
      (pngSaysStream any s stream (lengthAt f at') (if typeAt f at' "IDAT" then 1 else 0) fed) got

/-- These are steps of `Offers`, and as many bytes have arrived as the numbers say. No number is too large. -/
theorem Walks.offers {any : Any} {s : Followed.State} {f got : File} {at' fed stream : Nat} (small : f.size < 2 ^ 32)
    (walks : Walks any s f at' fed stream got) :
    Offers f at' fed got ∧ got.size = stream + fed ∧ stream ≤ at' ∧ (typeAt f at' "IDAT" = false → fed = 0) := by
  induction walks with
  | start => exact ⟨.start, rfl, Nat.zero_le _, fun _ => rfl⟩
  | @data at' fed stream got size _ image new inside there ih =>
    obtain ⟨offers, count, before, _⟩ := ih
    refine ⟨.data size offers image new inside, ?_, before, fun no => by rw [image] at no; cases no⟩
    rw [ByteArray.size_append, ByteArray.size_extract, count]; omega
  | @next at' fed stream got _ goes all there ih =>
    obtain ⟨offers, count, before, other⟩ := ih
    have number : pngSaysStream any s stream (lengthAt f at') (if typeAt f at' "IDAT" then 1 else 0) fed = stream + fed := by
      by_cases image : typeAt f at' "IDAT" = true
      · rw [all image]; simp [pngSaysStream, image]; omega
      · rw [other (by simpa using image)]; simp [pngSaysStream, image]; omega
    rw [number]
    refine ⟨.next offers goes all, by omega, ?_, fun _ => rfl⟩
    by_cases image : typeAt f at' "IDAT" = true
    · have := all image; omega
    · have := other (by simpa using image); omega

/-- info: 'Kotsubu.Spec.Png.Places.Walks.offers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Walks.offers

end Kotsubu.Spec.Png.Places
