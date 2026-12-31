import Spec.JpegACOneEnd

/-! # Which end words the JPEG writer copies or regenerates

For the leading slot of a block with signs, follow the update list
and the odd bitmap. The joiner can suppress the end, put back one,
or split a long initial run. When a plain refinement is copied with
no recorded run it keeps kind 256. This slot has no corrections. -/

namespace Kotsubu.Spec.Jpeg.ACEndSlot
open ACNotes ACRecord ACUpdates ACRunUpdate ACOneEnd RunToken

def portion (m n : Nat) := if n = 0 then [] else Events.run m n

def wanted (m : Nat) (marked : Bool) (s : State) :=
  if m = 2 ∧ marked = false ∧ needed s = false then [bare] else portion m s.pending

def output (m : Nat) (v : Cell) (n : Nat) :=
  if v.odd then (portion m n).map (TokenBuffer.value m) else [v.token]

def write (m : Nat) (marked : Bool) (k : Nat) (records : List Nat) :=
  let v := visit (change m) k ⟨provisional m, marked⟩ records
  output m v (query k records).1

theorem copied {m t n} (mode : m = 1 ∨ m = 2) (fit : n ≤ 32767) (ok : direct m n t) :
    (portion m n).map (TokenBuffer.value m) = [code m n] := by
  obtain ⟨nz, room⟩ : 0 < n ∧ allowed m n := by
    rcases mode with rfl | rfl
    · have a := (ACRunUpdate.initial _ _).mp ok
      exact ⟨by omega, .inl ⟨rfl, by omega⟩⟩
    · exact ⟨((refinement _ _).mp ok).1, .inr ⟨rfl, fit⟩⟩
  have h := encoded nz room
  rw [portion, ite_eq_right (Nat.ne_of_gt nz), single h room]
  simp only [List.map_cons, List.map_nil, packed h]

theorem original {m : Nat} (mode : m = 1 ∨ m = 2) (marked : Bool) (s : State)
    (good : ok s) (implicitEnd : needed s = false) :
    output m ⟨provisional m, marked⟩ s.pending =
      (wanted m marked s).map (TokenBuffer.value m) := by
  have one := omitted good implicitEnd
  rcases mode with rfl | rfl <;> cases marked <;>
    simp only [output, wanted, implicitEnd, one] <;> rfl

theorem recorded {m : Nat} (mode : m = 1 ∨ m = 2) (marked : Bool) (s : State)
    (fit : s.pending ≤ 32767) (written : needed s = true) :
    output m (change m s.pending ⟨provisional m, marked⟩) s.pending =
      (wanted m marked s).map (TokenBuffer.value m) := by
  unfold wanted
  rw [ite_eq_right (by simp [written])]
  by_cases yes : direct m s.pending (provisional m) = true
  · rw [change, ite_eq_left yes]
    cases marked
    · exact (copied mode fit yes).symm
    · rfl
  · rw [change, ite_eq_right yes]
    rfl

theorem select {m : Nat} (mode : m = 1 ∨ m = 2) (marked : Bool) (run : Nat)
    (left : List Block) (b : Block) (right : List Block)
    (has : 0 < b.signs) (few : (left ++ b :: right).length ≤ 32)
    (fit : ∀ a ∈ left ++ b :: right, a.signs ≤ 63) (start : run ≤ 32735) :
    let s := walk (beginAt run) left
    let records := notes (beginAt run) (left ++ b :: right)
    write m marked s.index records = (wanted m marked s).map (TokenBuffer.value m) := by
  have small : left.length < 32 := by simp only [List.length_append, List.length_cons] at few; omega
  have prior : ∀ a ∈ left, a.signs ≤ 63 := fun a ha => fit a (by simp [ha])
  have bound := (room small prior start has).2.1
  have changeAt := agrees (change m) ⟨provisional m, marked⟩ run left b right has few fit start
  have found := (lookup run left b has right few fit start).2
  dsimp only [write] at changeAt found ⊢
  rw [changeAt, found]
  cases need : needed (walk (beginAt run) left)
  · exact original mode _ _ (state (ACNotes.initial _) _) need
  · exact recorded mode _ _ bound need

theorem absent {s : State} (valid : ok s) (empty : s.pending = 0) (m : Nat) (marked : Bool) :
    wanted m marked s = [] := by
  have keep : needed s = true := by
    cases h : needed s
    · have one := omitted valid h
      omega
    · rfl
  simp [wanted, keep, portion, empty]

/-- info: 'Kotsubu.Spec.Jpeg.ACEndSlot.copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copied

/-- info: 'Kotsubu.Spec.Jpeg.ACEndSlot.original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms original

/-- info: 'Kotsubu.Spec.Jpeg.ACEndSlot.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recorded

/-- info: 'Kotsubu.Spec.Jpeg.ACEndSlot.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms select

/-- info: 'Kotsubu.Spec.Jpeg.ACEndSlot.absent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms absent

end Kotsubu.Spec.Jpeg.ACEndSlot
