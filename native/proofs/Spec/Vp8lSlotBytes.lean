import Spec.Vp8lSlotSearch

/-! # Tables that survive replacement of another WebP group

A number in the group directory is not a reference by itself.
A hit checks both directions. This permits stale numbers for evicted
groups and protects all the bytes of every live slot on a tile line. -/

namespace Kotsubu.Spec.Vp8l.SlotBytes
open Tiles

abbrev Bank := Nat → Nat → UInt8

def correct {slots ks} (t : Tables slots ks) (bank source : Bank) :=
  ∀ k, t.hit k → bank (t.slot k) = source k

def install {slots ks} (t : Tables slots ks) (bank : Bank) (key pos : Nat)
    (data : Nat → UInt8) : Bank :=
  if t.slot key < slots ∧ t.group (t.slot key) = key then bank
  else fun i => if i = pos then data else bank i

variable {slots key pos : Nat} {ks : List Nat} {t : Tables slots ks}
  {bank source : Bank} {data : Nat → UInt8}

theorem old (ok : correct t bank source) (choice : Choice t key pos) (hit : t.hit key) :
    bank pos = source key := by
  rw [choice.hit hit]
  exact ok key hit

theorem current (ok : correct t bank source) (choice : Choice t key pos)
    (fresh : ¬ t.hit key → data = source key) :
    install t bank key pos data pos = source key := by
  unfold install
  split
  next hit => exact old ok choice hit
  next absent => simp [fresh absent]

theorem stays (choice : Choice t key pos) {i : Nat} (valid : i < slots) (live : t.marked i) :
    install t bank key pos data i = bank i := by
  unfold install
  split
  · rfl
  next absent =>
    have different : i ≠ pos := by
      intro same
      subst i
      rw [choice.miss absent] at live
      contradiction
    exact ite_eq_right different

theorem next (ok : correct t bank source) (choice : Choice t key pos)
    (needed : key ∈ ks) (fresh : ¬ t.hit key → data = source key) :
    correct (choice.load needed) (install t bank key pos data) source := by
  intro g hit
  by_cases same : g = key
  · subst g
    simpa [Choice.load] using current ok choice fresh
  · have prior := hit
    simp only [Tables.hit, Choice.load, same, ite_false] at prior
    have apart : t.slot g ≠ pos := by
      intro conflict
      have bad := prior.2
      rw [ite_eq_left conflict] at bad
      exact same bad.symm
    rw [ite_eq_right apart] at prior
    have kept := ok g prior
    simp only [Choice.load, ite_eq_right same]
    unfold install
    split
    · exact kept
    · simpa [apart] using kept

theorem byte (ok : correct t bank source) (choice : Choice t key pos)
    (needed : key ∈ ks)
    {i : Nat} (valid : i < slots) (live : t.marked i) (j : Nat) :
    let updated := choice.load needed
    updated.marked i ∧ updated.group i = t.group i ∧ updated.slot (t.group i) = i ∧
    install t bank key pos data i j = source (t.group i) j := by
  have seen : t.hit (t.group i) := by
    unfold Tables.hit
    rw [t.points i valid live]
    exact ⟨valid, rfl⟩
  have value := ok _ seen
  rw [t.points i valid live] at value
  have equal : (choice.load needed).group i = t.group i := by
    by_cases same : i = pos
    · simp only [Choice.load, ite_eq_left same]
      exact ((choice.same valid live).mp same).symm
    · simp [Choice.load, same]
  have held : (choice.load needed).marked i := by
    simp [Choice.load, live]
  have back := (choice.load needed).points i valid held
  rw [equal] at back
  have unchanged := congrFun (stays (bank := bank) (data := data) choice valid live) j
  rw [value] at unchanged
  exact ⟨held, equal, back, unchanged⟩
/-- info: 'Kotsubu.Spec.Vp8l.SlotBytes.old' does not depend on any axioms -/
#guard_msgs in #print axioms old

/-- info: 'Kotsubu.Spec.Vp8l.SlotBytes.current' depends on axioms: [propext] -/
#guard_msgs in #print axioms current

/-- info: 'Kotsubu.Spec.Vp8l.SlotBytes.stays' does not depend on any axioms -/
#guard_msgs in #print axioms stays

/-- info: 'Kotsubu.Spec.Vp8l.SlotBytes.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms next

/-- info: 'Kotsubu.Spec.Vp8l.SlotBytes.byte' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms byte

end Kotsubu.Spec.Vp8l.SlotBytes
