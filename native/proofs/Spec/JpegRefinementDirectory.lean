import Spec.JpegRefinementVector
import Spec.JpegPhysicalInverse
import Spec.JpegPhysicalWords

/-! # The directory used by a full JPEG refinement scan

Count actual 32-bit words, including plain suffixes. A word
looks up its high part. Every directory entry has at least one
such use, and that use fixes its meaning and its whole payload.
No copy of the input list is needed to invert the byte buffer. -/

namespace Kotsubu.Spec.Jpeg.RefinementDirectory
open RefinementPayload RefinementVector PhysicalSlot

structure Sent (s : HeaderNames.Scan) (scan : Scan) (ps : List Packet) : Prop where
  mode : s.mode = 2
  ac : ACBytes.later scan
  checked : ∀ p ∈ ps, RefinementPayload.checked scan p
  header : SquareBytes.Tables s (fields s scan [] ps)

def packed (scan : Scan) (ps : List Packet) :=
  (written scan 0 ps).flatMap (TokenBuffer.put 2)

def slot (s : HeaderNames.Scan) (x j : Nat) := j < s.n ∧ s.kind j = high 2 x

def value (s : HeaderNames.Scan) (x j : Nat) : HeaderNames.Input :=
  ⟨high 2 x, s.value j, low 2 x⟩

variable {s : HeaderNames.Scan} {scan : Scan} {ps : List Packet} {i x j : Nat}

theorem fit (given : Sent s scan ps) : Events.fits s.mode (fields s scan [] ps) :=
  (scanWords given.mode given.ac given.checked).2

theorem bytes (given : Sent s scan ps) :
    packed scan ps = TokenBuffer.buffer s.mode (fields s scan [] ps) := by
  rw [packed, (scanWords given.mode given.ac given.checked).1, ← given.mode, ACFinish.bytes]

theorem recover (given : Sent s scan ps) (tail : List UInt8) :
    PhysicalInverse.recover s (packed scan ps) tail = (fields s scan [] ps).map some := by
  rw [bytes given, PhysicalInverse.all given.header (fit given)]

attribute [local irreducible] written fields PhysicalInverse.recover TokenBuffer.value

theorem word (given : Sent s scan ps) (here : (written scan 0 ps)[i]? = some x) :
    PhysicalWords.atWord s (fields s scan [] ps) i x := by
  have same := (scanWords given.mode given.ac given.checked).1.symm
  have header := given.header
  have valid := fit given
  rw [← List.nil_append (fields s scan [] ps), ← List.append_nil ([] ++ fields s scan [] ps)]
    at header valid
  exact ((PhysicalWords.all header valid same).2 i x here).1

theorem unique (given : Sent s scan ps) (here : (written scan 0 ps)[i]? = some x) :
    ∃ j, slot s x j ∧ (fields s scan [] ps)[i]? = some (value s x j) ∧
      ∀ k, slot s x k → k = j := by
  obtain ⟨t, atI, raw, _⟩ := word given here
  obtain ⟨j, point, got, one⟩ := PhysicalIndex.unique given.header (fit given) [] atI
  have eq := (PhysicalSlot.read given.header (fit given) [] atI).1.trans raw
  unfold PhysicalIndex.targets at point one
  unfold PhysicalIndex.unpack at got
  rw [eq, given.mode] at point one got
  exact ⟨j, point, atI.trans (congrArg some got.symm), one⟩

theorem used (given : Sent s scan ps) (inside : j < s.n) :
    ∃ i x : Nat, (written scan 0 ps)[i]? = some x ∧ slot s x j ∧
      (fields s scan [] ps)[i]? = some (value s x j) := by
  obtain ⟨i, _, target, here⟩ := PhysicalIndex.every given.header (fit given) [] inside
  let x := wordAt s.mode (fields s scan [] ps) [] i
  have eq := (PhysicalSlot.read given.header (fit given) [] here).1
  have raw : (written scan 0 ps)[i]? = some x := by
    rw [(scanWords given.mode given.ac given.checked).1, List.getElem?_map, here, Option.map_some,
      ← eq]
  refine ⟨i, x, raw, ?_, ?_⟩
  · unfold slot
    rw [← given.mode]
    exact target
  · unfold value
    rw [← given.mode]
    exact here

theorem issued (given : Sent s scan ps) (here : (written scan 0 ps)[i]? = some x)
    (uses : slot s x j) :
    let t := value s x j
    (fields s scan [] ps)[i]? = some t ∧ Entries.issued s (s.item t) ∧
      Passes.load s.bits s.mode x = Issued.word s.output (s.item t) := by
  obtain ⟨k, _, atI, only⟩ := unique given here
  rw [only j uses]
  obtain ⟨t, found, _, _, issued, got, _⟩ := word given here
  have eq := Option.some.inj (found.symm.trans atI)
  exact ⟨atI, eq ▸ issued, eq ▸ got⟩
/-- info: 'Kotsubu.Spec.Jpeg.RefinementDirectory.fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fit

/-- info: 'Kotsubu.Spec.Jpeg.RefinementDirectory.bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bytes

/-- info: 'Kotsubu.Spec.Jpeg.RefinementDirectory.recover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recover

/-- info: 'Kotsubu.Spec.Jpeg.RefinementDirectory.word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms word

/-- info: 'Kotsubu.Spec.Jpeg.RefinementDirectory.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique

/-- info: 'Kotsubu.Spec.Jpeg.RefinementDirectory.used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms used

/-- info: 'Kotsubu.Spec.Jpeg.RefinementDirectory.issued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms issued

end Kotsubu.Spec.Jpeg.RefinementDirectory
