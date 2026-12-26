import Spec.Vp8HeaderPlaces

/-! # Plain bytes before the first VP8 partition -/

namespace Kotsubu.Spec.Vp8.Places
namespace Plain

theorem bind_ok {r : Read α} {k : α → Read β} {y : β} (h : (r >>= k) = .ok y) :
    ∃ x, r = .ok x ∧ k x = .ok y := by
  cases eq : r with
  | error e => rw [eq] at h; contradiction
  | ok x => rw [eq] at h; exact ⟨x, rfl, h⟩

theorem passed {message : String} {b : Bool} {k : Unit → Read α} {x : α} :
    (rule message b >>= k) = .ok x ↔ b = true ∧ k () = .ok x := by
  cases b <;> simp [rule, bind, Except.bind]

theorem got {x : α} {k : α → Read β} : ((Except.ok x : Read α) >>= k) = k x := rfl

theorem part_ok {f data : File} {i n : Nat} (h : part f i n = .ok data) :
    i + n ≤ f.size ∧ f.extract i (i + n) = data := by
  simpa only [part, passed, decide_eq_true_eq, pure, Except.pure, Except.ok.injEq] using h

theorem byte_at {f : File} {i : Nat} (hi : i < f.size) : byte f i = .ok (f.get! i).toNat := by
  rw [byte, dite_eq_left hi]
  cases f with
  | mk a =>
    change Except.ok (ε := Fault) a[i].toNat = .ok a[i]!.toNat
    rw [getElem!_pos a i hi]

theorem two (f : File) (i : Nat) (h : i + 2 ≤ f.size) :
    little f i 2 = .ok (little16 f i) := by
  simp only [little, byte_at (f := f) (i := i) (by omega), byte_at (f := f) (i := i + 1) (by omega),
    got, pure, Except.pure, Nat.mul_zero, Nat.add_zero, little16]

theorem three (f : File) (i : Nat) (h : i + 3 ≤ f.size) :
    little f i 3 = .ok (little24 f i) := by
  rw [little, byte_at (by omega), got, two _ _ (by omega), got]
  simp only [pure, Except.pure, Except.ok.injEq, little24, little16, show i + 1 + 1 = i + 2 by rfl]
  omega

theorem code {f : File} (h : hasAt f 3 [0x9d, 0x01, 0x2a]) :
    f.get! 3 = 0x9d ∧ f.get! 4 = 1 ∧ f.get! 5 = 0x2a := by
  simp [hasAt] at h
  exact ⟨UInt8.toNat_inj.mp h.2.1, UInt8.toNat_inj.mp h.2.2.1, UInt8.toNat_inj.mp h.2.2.2⟩

theorem tag {f : File} {t : Tag} (sz : 10 ≤ f.size) (h : readTag f = .ok t) :
    (little24 f 0) % 2 = 0 ∧ (little24 f 0) / 2 % 8 ≤ 3 ∧ (little24 f 0) / 16 % 2 = 1 ∧
    hasAt f 3 [0x9d, 1, 0x2a] ∧ 0 < t.width ∧ 0 < t.height ∧
    (little24 f 0) / 32 = t.firstPartSize ∧ little16 f 6 % 2 ^ 14 = t.width ∧
    little16 f 8 % 2 ^ 14 = t.height := by
  simp only [readTag, three f 0 (by omega), two f 6 (by omega), two f 8 sz, got, passed,
    Bool.and_eq_true, decide_eq_true_eq, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨key, version, showFrame, magic, ⟨w, ht⟩, rfl⟩ := h
  exact ⟨key, version, showFrame, magic, w, ht, rfl, rfl, rfl⟩

end Plain

theorem first_part : FirstPart := by
  intro f data t read bytes
  obtain ⟨fit, eq⟩ := Plain.part_ok bytes
  unfold tagSize at fit
  obtain ⟨key, version, showFrame, magic, _, _, first, w, h⟩ := Plain.tag (by omega) read
  obtain ⟨a, b, c⟩ := Plain.code magic
  have low (v : Nat) : v &&& 1 = v % 2 := Nat.and_two_pow_sub_one_eq_mod v 1
  have low3 (v : Nat) : v &&& 7 = v % 8 := Nat.and_two_pow_sub_one_eq_mod v 3
  have low14 (v : Nat) : v &&& 0x3fff = v % 2 ^ 14 := Nat.and_two_pow_sub_one_eq_mod v 14
  refine ⟨?_, eq⟩
  simp only [firstPart, Nat.shiftRight_eq_div_pow, low, low3, low14]
  simp [show ¬ f.size < 10 by omega, key, show ¬ (little24 f 0) / 2 % 8 > 3 by omega,
    showFrame, a, b, c, w, h, first, show ¬ t.firstPartSize > f.size - 10 by omega]

/-- info: 'Kotsubu.Spec.Vp8.Places.first_part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms first_part

end Kotsubu.Spec.Vp8.Places
