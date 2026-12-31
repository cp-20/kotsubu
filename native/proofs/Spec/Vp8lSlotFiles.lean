import Spec.Vp8lSlotVisits

/-! # Bytes of a group read again at its recorded bit position

A table builder can use any fixed byte layout. If it reads a
group from the recorded start, its argument is the same group as
on the initial pass. Only directory keys needed on this tile line
have to refer to a recorded group. -/

namespace Kotsubu.Spec.Vp8l.SlotFiles
open Tiles SlotBytes SlotVisits

abbrev Build := Group → Nat → UInt8

def original (build : Build) (groups : List Group) (index : Nat → Nat) : Bank :=
  fun k => build groups[index k]!

def reread (build : Build) (f : File) (bits : Nat) (atBit : Nat → Nat) : Bank :=
  fun k => match readGroup bits f (atBit k) with
    | .ok (g, _) => build g
    | .error _ => fun _ => 0

variable {slots bits n begin stop k : Nat} {groups : List Group} {f : File}
  {ks xs : List Nat} {start atBit index : Nat → Nat}

def saved (ks : List Nat) (n : Nat) (start index atBit : Nat → Nat) :=
  ∀ k ∈ ks, index k < n ∧ atBit k = start (index k)

theorem again (build : Build) (located : Located f bits groups start)
    (old : saved ks groups.length start index atBit) (needed : k ∈ ks) :
    readGroup bits f (atBit k) = .ok (groups[index k]!, start (index k + 1)) ∧
    reread build f bits atBit k = original build groups index k := by
  obtain ⟨inside, recorded⟩ := old k needed
  have read := located (index k) inside
  rw [recorded]
  refine ⟨read, ?_⟩
  simp only [reread, original, recorded, read]

theorem restored (build : Build)
    (read : ((List.range n).mapM fun _ => readGroup bits) f begin = .ok (groups, stop)) :
    ∃ start : Nat → Nat, start 0 = begin ∧ start n = stop ∧
      ∀ ks index atBit, saved ks n start index atBit →
        ∀ k ∈ ks, reread build f bits atBit k = original build groups index k := by
  obtain ⟨start, located, first, last, count⟩ := locations _ read
  rw [List.length_range] at count
  rw [count] at last
  refine ⟨start, first, last, ?_⟩
  intro ks index atBit old k needed
  rw [← count] at old
  exact (again build located old needed).2

theorem visit {old : List Nat} {before : SlotLine.State slots old}
    (build : Build) (located : Located f bits groups start)
    (savedAt : saved ks groups.length start index atBit)
    (cache : correct before.dir before.bank (original build groups index))
    (hand : before.hand < slots) (cap : (names ks).length ≤ slots)
    (requested : ∀ k ∈ xs, k ∈ ks) :
    ∃ t, Visits (reread build f bits atBit) (SlotLine.clear before ks) xs t ∧
      Requests slots ks t.dir t.misses ∧ correct t.dir t.bank (original build groups index) ∧
      t.hand < slots ∧ ∀ k ∈ xs, t.dir.hit k ∧
        t.bank (t.dir.slot k) = build groups[index k]! ∧ SlotLine.charge t k = t.misses := by
  exact line (before := before) cache hand cap
    (fun _ needed => (again build located savedAt needed).2) requested
/-- info: 'Kotsubu.Spec.Vp8l.SlotFiles.again' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms again

/-- info: 'Kotsubu.Spec.Vp8l.SlotFiles.restored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms restored

/-- info: 'Kotsubu.Spec.Vp8l.SlotFiles.visit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms visit

end Kotsubu.Spec.Vp8l.SlotFiles
