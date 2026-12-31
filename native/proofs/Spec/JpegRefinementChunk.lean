import Spec.JpegRefinementList
import Spec.JpegACTailWords

/-! # A complete JPEG refinement chunk

An old level still in the queue implies that a block end is
pending. Thus a final flush always writes a positive run, and
the join retains room for both that run and its correction bits. -/

namespace Kotsubu.Spec.Jpeg.RefinementChunk
open ACNotes RefinementList

def records (run : Nat) (xs : List Square) := ACRecord.notes (beginAt run) (xs.map describe)

def ends (run : Nat) (xs : List Square) := (walk (beginAt run) (xs.map describe)).pending

theorem guard {scan : Scan} {xs : List Square} {left right : List ACJoined.Slot}
    (parts : left ++ right = slots [] xs)
    (few : xs.length ≤ 32) (bound : scan.last < 64) (ok : ∀ x ∈ xs, live scan x) (run : Nat) :
    ACReserve.check (records run xs) left right ≤ 2392 - 2 * 140 := by
  have size := RefinementList.total ok bound [] (records run xs) 0
  have notes : (records run xs).length ≤ xs.length := by
    simpa only [records, List.length_map] using ACRecord.capacity (beginAt run) (xs.map describe)
  have split := ACJoined.atSplit (records run xs) left right
  rw [parts] at split
  simp only [List.length_nil] at size
  simp only [ACReserve.check, List.length_append]
  omega

theorem pending (s : State) (bs : List Bool) (x : Square) :
    (step s (describe x)).pending = 0 → carry bs x = [] := by
  by_cases empty : x.signs.length = 0
  · simp [step, describe, empty]
  · cases tail : x.tail <;> simp [step, describe, empty, carry, tail, Refine.bits]

theorem none (s : State) (bs : List Bool) (xs : List Square)
    (start : s.pending = 0 → bs = []) (stop : (walk s (xs.map describe)).pending = 0) :
    remaining bs xs = [] := by
  induction xs generalizing s bs with
  | nil => exact start stop
  | cons x xs ih => exact ih _ _ (pending s bs x) stop

theorem run {scan : Scan} {xs : List Square} {before : Nat}
    (few : xs.length ≤ 32) (bound : scan.last < 64) (ok : ∀ x ∈ xs, live scan x)
    (start : before ≤ 32735) (finalBits : remaining [] xs ≠ []) :
    0 < ends before xs ∧ ends before xs ≤ 32767 := by
  have valid : ∀ b ∈ xs.map describe, b.signs ≤ 63 := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact number (ok x hx) bound
  have max := (bounds (beginAt before) (xs.map describe) valid).2
  rw [List.length_map, show (beginAt before).pending = before from rfl] at max
  constructor
  · exact Nat.pos_of_ne_zero fun h => finalBits (none (beginAt before) [] xs (fun _ => rfl) h)
  · unfold ends
    omega

attribute [local irreducible] ACTailWords.send ACTailWords.wanted

theorem tail {scan : Scan} {xs : List Square} {before : Nat} {cells string t n}
    (few : xs.length ≤ 32) (bound : scan.last < 64) (ok : ∀ x ∈ xs, live scan x)
    (start : before ≤ 32735) (finalBits : remaining [] xs ≠ [])
    (small : n ≤ 2048) (known : ACTailWords.saved cells string t n)
    (same : ACTailWords.corrections cells n = remaining [] xs) :
    ACTailWords.send (ACWindow.flags cells) n (ends before xs) t =
      ((ACTailWords.wanted 2 (ends before xs) (remaining [] xs)).map (TokenBuffer.value 2), 0) := by
  have valid := run few bound ok start finalBits
  have sent := ACTailWords.sent small known (by rwa [same]) valid.1 valid.2
  rw [sent, same]
/-- info: 'Kotsubu.Spec.Jpeg.RefinementChunk.guard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms guard

/-- info: 'Kotsubu.Spec.Jpeg.RefinementChunk.pending' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms pending

/-- info: 'Kotsubu.Spec.Jpeg.RefinementChunk.none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms none

/-- info: 'Kotsubu.Spec.Jpeg.RefinementChunk.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run

/-- info: 'Kotsubu.Spec.Jpeg.RefinementChunk.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tail

end Kotsubu.Spec.Jpeg.RefinementChunk
