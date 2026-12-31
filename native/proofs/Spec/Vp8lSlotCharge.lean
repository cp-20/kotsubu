import Spec.Vp8lSlotFiles

/-! # A complete tile line with reconstructed WebP groups

Use the tally of preceding lines and the newly accepted line to
derive the number of slots. Serve the actual requests, then use
their miss count in the next picture state. Reserved reads and
the remaining budget cannot together exceed the original limit. -/

namespace Kotsubu.Spec.Vp8l.SlotCharge
open Tiles SlotBytes SlotVisits SlotFiles

variable {width slots budget bits reads : Nat} {rows : List (List Nat)}
  {checked final : Checked} {ks xs old : List Nat}

theorem room (picture : Tiles.Picture width slots budget rows checked reads)
    (wide : 0 < width) (cap : width ≤ 4096)
    (size : (ks :: rows).length * width ≤ 2 ^ 25)
    (full : ks.length = width) (ok : Line checked width slots budget ks final) :
    (names ks).length ≤ slots ∧ reads + (names ks).length ≤ budget := by
  rw [List.length_cons, Nat.succ_mul] at size
  obtain ⟨ready, zero, upto, old, reserved, _, _⟩ := picture.bill wide cap (by omega)
  obtain ⟨_, _, count, total⟩ := ok.fits ready zero upto cap (by omega) (by omega)
  exact ⟨count, by omega⟩

theorem accounted {f : File} {groups : List Group} {start index atBit : Nat → Nat}
    {before : SlotLine.State slots old}
    (picture : Tiles.Picture width slots budget rows checked reads)
    (wide : 0 < width) (cap : width ≤ 4096)
    (size : (ks :: rows).length * width ≤ 2 ^ 25)
    (full : ks.length = width) (ok : Line checked width slots budget ks final)
    (build : Build) (located : Located f bits groups start)
    (recorded : saved ks groups.length start index atBit)
    (valid : correct before.dir before.bank (original build groups index))
    (hand : before.hand < slots) (requests : ∀ k ∈ xs, k ∈ ks) :
    ∃ t, Visits (SlotFiles.reread build f bits atBit) (SlotLine.clear before ks) xs t ∧
      Tiles.Picture width slots budget (ks :: rows) final (reads + t.misses.length) ∧
      reads + t.misses.length + (budget - final.count.all) ≤ budget ∧
      correct t.dir t.bank (original build groups index) ∧ t.hand < slots ∧
      ∀ k ∈ xs, t.dir.hit k ∧ t.bank (t.dir.slot k) = build groups[index k]! ∧
        SlotLine.charge t k = t.misses := by
  have fits := (room picture wide cap size full ok).1
  obtain ⟨t, visits, used, right, nextHand, each⟩ :=
    visit (before := before) build located recorded valid hand fits requests
  have next := Tiles.Picture.line picture full ok used
  exact ⟨t, visits, next, (next.enough wide cap size).2.1, right, nextHand, each⟩
/-- info: 'Kotsubu.Spec.Vp8l.SlotCharge.room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms room

/-- info: 'Kotsubu.Spec.Vp8l.SlotCharge.accounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accounted

end Kotsubu.Spec.Vp8l.SlotCharge
