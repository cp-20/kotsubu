import Spec.PngScan

/-! # One write for each place, also with the even rows on the canvas -/

namespace Kotsubu.Spec.Png.Places

/-- A place as seen by the consumer, including a last even row. -/
def source (s : Layout) (y : Nat) : Place :=
  if !s.resizing then .canvas y
  else if !s.interlaced then .ring y
  else if y % 2 = 0 then .canvas (y / 2) else .ring (y / 2)

theorem take_inside {s : Layout} {y : Nat} (inside : y < s.h) :
    take s y = some (source s y) := by
  unfold take source
  split <;> try rfl
  split <;> try rfl
  split
  · rfl
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), show s.h - 1 = y by omega]

theorem drawn {s : Layout} {p : Pass} (hp : p ∈ passes s.interlaced) (j : Nat) :
    put s p j = source s (p.row + j * p.down) := by
  unfold put source
  cases h : s.interlaced <;> simp [h, passes] at hp
  · subst p; simp
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp <;> split <;> simp <;> omega

theorem source_eq (s : Layout) (a b : Nat) : source s a = source s b ↔ a = b := by
  unfold source
  split
  · simp
  split
  · simp
  split <;> split <;> simp <;> omega

theorem sends_iff {s : Layout} {x y : Nat} (hx : x < s.w) (hy : y < s.h)
    {p : Pass} (hp : p ∈ passes s.interlaced) (i j : Nat) :
    sends s x y p i j ↔ p.has x y ∧ i = (x - p.column) / p.right ∧ j = (y - p.row) / p.down := by
  simp only [sends, drawn hp, take_inside hy, Pass.has, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Option.some.injEq, source_eq]
  generalize s.interlaced = b at hp
  cases b <;> simp [passes] at hp
  · subst p; simp [across, down]; omega
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [across, down] <;> omega

/-- The division of the plane into passes repeats every eight pixels. -/
theorem tile {b : Bool} {p : Pass} (hp : p ∈ passes b) (x y : Nat) :
    p.has x y = p.has (x % 8) (y % 8) := by
  rw [Bool.eq_iff_iff]
  cases b <;> simp [passes] at hp
  · subst p; simp [Pass.has]
  · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Pass.has] <;> omega

theorem one_tile : ∀ (b : Bool) (x y : Fin 8),
    ((passes b).filter (·.has x y)).length = 1 := by decide

theorem exactly_one (b : Bool) (x y : Nat) : ((passes b).filter (·.has x y)).length = 1 := by
  have same : (passes b).filter (·.has x y) = (passes b).filter (·.has (x % 8) (y % 8)) :=
    List.filter_congr (fun _ hp => tile hp x y)
  rw [same]
  exact one_tile b ⟨x % 8, by omega⟩ ⟨y % 8, by omega⟩

theorem places : Places := by
  intro s x y hx hy
  exact ⟨exactly_one _ _ _, fun _ hp => sends_iff hx hy hp⟩

end Kotsubu.Spec.Png.Places
