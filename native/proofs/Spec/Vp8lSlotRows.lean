import Spec.Vp8lSlotExact
import Spec.Vp8lSlotCharge

/-! # One table bank across all WebP tile lines

The line checker sees all tile keys, while the actual decoder
can skip tiles and ask for the same table many times. Both
lists are in reverse line order, as in Tiles.Picture. Clearing
the marks at a boundary retains the hand and table bytes. -/

namespace Kotsubu.Spec.Vp8l.SlotRows
open Tiles SlotBytes SlotVisits SlotFiles

abbrev Lines := List (List Nat)

inductive Accepted (width slots budget : Nat) : Lines → Lines → Checked → Prop where
  | start : Accepted width slots budget [] [] initial
  | line {rows calls before final} {ks xs : List Nat}
      (earlier : Accepted width slots budget rows calls before)
      (full : ks.length = width) (ok : Line before width slots budget ks final)
      (asked : ∀ k ∈ xs, k ∈ ks) :
      Accepted width slots budget (ks :: rows) (xs :: calls) final

inductive Run {slots : Nat} (first : SlotLine.State slots []) (fetch source : Bank) :
    Lines → Lines → {old : List Nat} → SlotLine.State slots old → Nat → Prop where
  | start : Run first fetch source [] [] first 0
  | line {rows calls old reads ks xs} {s : SlotLine.State slots old} {t : SlotLine.State slots ks}
      (earlier : Run first fetch source rows calls s reads)
      (trace : Visits fetch (SlotLine.clear s ks) xs t)
      (bytes : ∀ k ∈ xs, t.dir.hit k ∧ t.bank (t.dir.slot k) = source k ∧
        SlotLine.charge t k = t.misses) :
      Run first fetch source (ks :: rows) (xs :: calls) t (reads + t.misses.length)

variable {width slots budget bits reads : Nat} {rows calls : Lines} {final : Checked}
  {f : File} {groups : List Group} {start index atBit : Nat → Nat}
  {first : SlotLine.State slots []} {old : List Nat} {s : SlotLine.State slots old}
  {fetch source : Bank}

theorem actual (v : Run first fetch source rows calls s reads) :
    old = rows.headD [] ∧ reads ≤ calls.flatten.length := by
  induction v with
  | start => exact ⟨rfl, Nat.le_refl 0⟩
  | @line _ _ _ _ ks xs s t _ trace _ ih =>
    have count : t.misses.length ≤ xs.length + (SlotLine.clear s ks).misses.length :=
      SlotExact.cost trace
    simp only [SlotLine.clear, List.length_nil] at count
    refine ⟨rfl, ?_⟩
    rw [List.flatten_cons, List.length_append]
    omega

theorem picture (accepted : Accepted width slots budget rows calls final)
    (wide : 0 < width) (cap : width ≤ 4096) (size : rows.length * width ≤ 2 ^ 25)
    (build : Build) (located : Located f bits groups start)
    (records : ∀ ks ∈ rows, saved ks groups.length start index atBit)
    (valid : correct first.dir first.bank (original build groups index))
    (hand : first.hand < slots) :
    ∃ (ks : List Nat) (t : SlotLine.State slots ks) (used : Nat),
      Run first (SlotFiles.reread build f bits atBit) (original build groups index) rows calls t used ∧
      Tiles.Picture width slots budget rows final used ∧
      correct t.dir t.bank (original build groups index) ∧ t.hand < slots := by
  induction accepted with
  | start => exact ⟨[], first, 0, .start, .start, valid, hand⟩
  | @line rows calls before final ks xs _ full ok asked ih =>
    have small := size
    rw [List.length_cons, Nat.succ_mul] at small
    obtain ⟨now, previous⟩ := List.forall_mem_cons.mp records
    obtain ⟨_, s, n, run, picture, cache, pointer⟩ := ih (by omega) previous
    obtain ⟨t, visits, next, _, right, more, all⟩ :=
      SlotCharge.accounted picture wide cap size full ok build located now cache pointer asked
    exact ⟨ks, t, n + t.misses.length, .line run visits all, next, right, more⟩
/-- info: 'Kotsubu.Spec.Vp8l.SlotRows.actual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms actual

/-- info: 'Kotsubu.Spec.Vp8l.SlotRows.picture' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms picture

end Kotsubu.Spec.Vp8l.SlotRows
