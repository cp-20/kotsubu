import Spec.Vp8lSlotBytes

/-! # Tile-line requests in arbitrary order

A request either finds its key in the directory and slot, or
reads the group into the slot selected by the circular hand.
A later request on this line can use the bytes immediately.
Entering the next line clears only the marks and the list of
misses. In particular, the old directory is still useful. -/

namespace Kotsubu.Spec.Vp8l.SlotLine
open Tiles SlotBytes

structure State (slots : Nat) (ks : List Nat) where
  dir : Tables slots ks
  bank : Bank
  hand : Nat
  misses : List Nat

variable {slots i k pos hand : Nat} {ks ls seen : List Nat}
  {s : State slots ks} {source : Bank}

structure Ready (s : State slots ks) (source : Bank) (seen : List Nat) : Prop where
  hand : s.hand < slots
  data : correct s.dir s.bank source
  path : Requests slots ks s.dir s.misses
  used : Live s.dir seen

def clear (s : State slots ks) (ls : List Nat) : State slots ls where
  dir := { marked := fun _ => false, group := s.dir.group, slot := s.dir.slot,
           inLine := by simp, points := by simp }
  bank := s.bank
  hand := s.hand
  misses := []

theorem start (ok : correct s.dir s.bank source) (valid : s.hand < slots) (ls : List Nat) :
    Ready (clear s ls) source [] :=
  ⟨valid, ok, .start _ (fun _ _ => rfl), by simp [Live]⟩

theorem retained (s : State slots ks) (ls : List Nat) (k : Nat) :
    (clear s ls).dir.hit k ↔ s.dir.hit k := Iff.rfl

def charge (s : State slots ks) (k : Nat) :=
  if s.dir.slot k < slots ∧ s.dir.group (s.dir.slot k) = k then s.misses else k :: s.misses

def store (s : State slots ks) (c : Choice s.dir k pos) (needed : k ∈ ks)
    (hand : Nat) (data : Nat → UInt8) : State slots ks :=
  ⟨c.load needed, install s.dir s.bank k pos data, hand, charge s k⟩

theorem updated (ready : Ready s source seen) (c : Choice s.dir k pos) (needed : k ∈ ks)
    (within : hand < slots) {data : Nat → UInt8} (read : ¬ s.dir.hit k → data = source k) :
    Ready (store s c needed hand data) source (k :: seen) := by
  refine ⟨within, next ready.data c needed read, ?_, c.stays needed ready.used⟩
  simp only [store, charge]
  split
  next hit => exact .hit ready.path hit c needed
  next miss => exact .miss ready.path miss c needed

theorem used (ready : Ready s source seen) (again : k ∈ seen) :
    SlotSearch.find s.dir k s.hand = some (s.dir.slot k, s.hand) ∧
    s.bank (s.dir.slot k) = source k ∧ charge s k = s.misses := by
  have found := ready.used.hit again
  exact ⟨ite_eq_left found, ready.data k found, ite_eq_left found⟩

theorem one (ready : Ready s source seen) (cap : (names ks).length ≤ slots) (needed : k ∈ ks)
    (data : Nat → UInt8) (read : ¬ s.dir.hit k → data = source k) :
    ∃ pos hand, SlotSearch.find s.dir k s.hand = some (pos, hand) ∧
      ∃ c : Choice s.dir k pos, let t := store s c needed hand data
        Ready t source (k :: seen) ∧ t.hand = hand ∧ t.bank pos = source k ∧
        t.dir.slot k = pos ∧ (s.dir.hit k → t.misses = s.misses) ∧
        (¬ s.dir.hit k → t.misses = k :: s.misses) := by
  obtain ⟨pos, hand, find, valid, c, _, _⟩ := SlotSearch.available ready.path cap needed ready.hand
  exact ⟨pos, hand, find, c, updated ready c needed valid read, rfl,
    current ready.data c read, by simp [store, Choice.load], fun hit => ite_eq_left hit,
    fun miss => ite_eq_right miss⟩
/-- info: 'Kotsubu.Spec.Vp8l.SlotLine.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms start

/-- info: 'Kotsubu.Spec.Vp8l.SlotLine.retained' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms retained

/-- info: 'Kotsubu.Spec.Vp8l.SlotLine.updated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms updated

/-- info: 'Kotsubu.Spec.Vp8l.SlotLine.used' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms used

/-- info: 'Kotsubu.Spec.Vp8l.SlotLine.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one

end Kotsubu.Spec.Vp8l.SlotLine
