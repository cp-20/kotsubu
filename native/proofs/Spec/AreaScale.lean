import Spec.AreaShares

/-! # Both scales chosen by areas_axis fit their sums

Only divisibility by the returned divisor is needed. The greatest such
divisor usually gives more precision, but the estimate works for every
common divisor. -/

namespace Kotsubu.Spec.Areas.Shares

open Followed

private def Multiple (n d : Int) : Prop := ∃ k, n = k * d

private theorem divides {s : CommonDivisor.State} {fuel : Nat}
    (a : 0 < s.a) (b : 0 < s.b) (enough : s.b.toNat ≤ fuel) :
    let v := (CommonDivisor.run fuel s).result
    0 < v ∧ Multiple s.a v ∧ Multiple s.b v := by
  have kept := loop_keeps (more := CommonDivisor.more1) (step := CommonDivisor.step1 fuel)
    (fun t => 0 < t.a ∧ 0 ≤ t.b ∧
      ∀ d, Multiple t.a d → Multiple t.b d → Multiple s.a d ∧ Multiple s.b d)
    (fun t => t.b.toNat) (by
      rintro t ⟨positive, nonneg, carry⟩ go
      simp only [CommonDivisor.more1, bne_iff_ne] at go
      have pos : 0 < t.b := by omega
      have rem := Int.emod_nonneg t.a (show t.b ≠ 0 by omega)
      have small : t.a % t.b < t.b := Int.emod_lt_of_pos _ pos
      simp only [CommonDivisor.step1, Int.tmod_eq_emod_of_nonneg (Int.le_of_lt positive)]
      refine ⟨⟨pos, rem, ?_⟩, by omega⟩
      rintro d ⟨x, hx⟩ ⟨y, hy⟩
      refine carry d ⟨y + t.a / t.b * x, ?_⟩ ⟨x, hx⟩
      rw [Int.add_mul, Int.mul_assoc, ← hx, ← hy, Int.mul_comm (t.a / t.b)]
      exact (Int.emod_add_mul_ediv t.a t.b).symm)
    fuel s ⟨a, Int.le_of_lt b, fun _ x y => ⟨x, y⟩⟩ enough
  obtain ⟨⟨pos, _, carry⟩, done⟩ := kept
  simp only [CommonDivisor.more1, bne_eq_false_iff_eq] at done
  exact ⟨pos, carry _ ⟨1, by rw [Int.one_mul]; rfl⟩ ⟨0, by rw [Int.zero_mul]; omega⟩⟩

private theorem divided {n d : Int} (pos : 0 < d) (ok : Multiple n d) : n / d * d = n := by
  obtain ⟨k, h⟩ := ok
  have low : k ≤ n / d := (Int.le_ediv_iff_mul_le pos).mpr (by omega)
  have high : n / d < k + 1 :=
    (Int.ediv_lt_iff_lt_mul pos).mpr (by rw [Int.add_mul, Int.one_mul]; omega)
  rw [show n / d = k by omega, ← h]

private theorem full_scale {src dst most d : Int} (dest : 0 < dst) (size : dst ≤ src)
    (pos : 0 < d) (p : Multiple src d) (q : Multiple dst d) :
    src * (most / (src / d) * (dst / d)) ≤ most * dst := by
  have hs := divided pos p
  have hd := divided pos q
  have pieces : 0 < src / d := by
    have nonneg := Int.ediv_nonneg (show 0 ≤ src by omega) (Int.le_of_lt pos)
    by_cases zero : src / d = 0
    · rw [zero, Int.zero_mul] at hs; omega
    omega
  have bound : most / (src / d) * (src / d) ≤ most :=
    (Int.le_ediv_iff_mul_le pieces).mp (Int.le_refl _)
  have le := Int.mul_le_mul_of_nonneg_right bound (Int.le_of_lt dest)
  have move (k x y z : Int) : (x * z) * (k * y) = k * x * (y * z) := by
    simp only [Int.mul_comm, Int.mul_left_comm]
  have same : src * (most / (src / d) * (dst / d)) = most / (src / d) * (src / d) * dst := by
    simpa only [hs, hd] using move (most / (src / d)) (src / d) (dst / d) d
  exact Int.le_trans (Int.le_of_eq same) le

private theorem partial_scale {src dst most : Int} (pos : 0 < dst) (size : dst ≤ src) :
    src * ((most - 1) * dst / src) ≤ most * dst := by
  have srcPos := Int.lt_of_lt_of_le pos size
  have h : (most - 1) * dst / src * src ≤ (most - 1) * dst :=
    (Int.le_ediv_iff_mul_le srcPos).mp (Int.le_refl _)
  rw [Int.sub_mul, Int.one_mul] at h ⊢
  rw [Int.mul_comm src]
  omega

private theorem at_least_one {src dst most w : Int} (pos : 0 < dst) (size : dst ≤ src)
    (fits : src ≤ most * dst) (bound : src * w ≤ most * dst) :
    0 < between 1 w most ∧ src * between 1 w most ≤ most * dst := by
  have cap : 1 ≤ most := by
    by_cases small : most < 1
    · have h := Int.mul_le_mul_of_nonneg_right (show most ≤ 0 by omega) (Int.le_of_lt pos)
      rw [Int.zero_mul] at h
      omega
    omega
  have srcPos : 0 ≤ src := by omega
  simp only [between, decide_eq_true_eq]
  split
  · rw [Int.mul_one]; omega
  split
  · omega
  rename_i gt
  exact ⟨cap, Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) srcPos) bound⟩


/-- The selected scale respects the available room even at the largest
    reduction. When all ratios fit, using a common divisor gives the exact
    scale. Otherwise the integer division leaves room for both rounded ends. -/
theorem selected (t : AreasAxis.State) (fuel : Nat) (enough : t.dst.toNat ≤ fuel)
    (dest : 0 < t.dst) (size : t.dst ≤ t.src) (limit : t.src ≤ 8192)
    (room : 64 ≤ t.most) :
    let a := (AreasAxis.run fuel t).result
    Scale a ∧ a.src = t.src ∧ a.dst = t.dst ∧ a.most = t.most ∧
      (a.points = 64 ↔ t.most < 8192 ∧ t.src > 64 * t.dst) := by
  let init := { t.commonDivisor with a := t.src, b := t.dst }
  let d := (CommonDivisor.run fuel init).result
  have src := Int.lt_of_lt_of_le dest size
  have m : 0 ≤ t.most := by omega
  obtain ⟨pos, left, right⟩ : 0 < d ∧ Multiple t.src d ∧ Multiple t.dst d :=
    divides (s := init) src dest enough
  have spare : t.most < 8192 ∧ t.src > 64 * t.dst →
      0 < between 1 (t.most / 64) t.most ∧ 64 * between 1 (t.most / 64) t.most ≤ t.most := by
    intro _
    simp only [between, decide_eq_true_eq]
    (repeat' split) <;> omega
  have floor : ¬(t.most < 8192 ∧ t.src > 64 * t.dst) → t.src ≤ t.most * t.dst := by
    intro main
    have enoughUnits := Int.mul_le_mul_of_nonneg_right room (Int.le_of_lt dest)
    have each := Int.mul_le_mul_of_nonneg_left (show 1 ≤ t.dst by omega) m
    rw [Int.mul_one] at each
    omega
  have partialPos := Int.mul_nonneg (show 0 ≤ t.most - 1 by omega) (Int.le_of_lt dest)
  simp only [AreasAxis.run, Bool.and_eq_true, decide_eq_true_eq,
    Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt src), Int.tdiv_eq_ediv_of_nonneg (Int.le_of_lt dest),
    Int.tdiv_eq_ediv_of_nonneg m, Int.tdiv_eq_ediv_of_nonneg partialPos]
  split
  · rename_i sparse
    obtain ⟨p, b⟩ := spare sparse
    exact ⟨⟨dest, size, p, Or.inr ⟨rfl, b⟩⟩, rfl, rfl, rfl, by simp [sparse]⟩
  rename_i ordinary
  have fits := floor ordinary
  split
  · have ok := at_least_one dest size fits (full_scale (most := t.most) dest size pos left right)
    exact ⟨⟨dest, size, ok.1, Or.inl ⟨rfl, ok.2⟩⟩, rfl, rfl, rfl, by simp [ordinary]⟩
  · have ok := at_least_one dest size fits (partial_scale (most := t.most) dest size)
    exact ⟨⟨dest, size, ok.1, Or.inl ⟨rfl, ok.2⟩⟩, rfl, rfl, rfl, by simp [ordinary]⟩

/-- Use the scale computed for this filter. The sum the resizer actually
    divides by is positive and fits its budget. It is within one unit
    of the scaled area, or exactly 64 full weights for a sparse row. -/
theorem row_total (axis : AreasAxis.State) (t : NextTotal.State) (fuel : Nat)
    (steps : axis.dst.toNat ≤ fuel) (dest : 0 < axis.dst) (size : axis.dst ≤ axis.src)
    (limit : axis.src ≤ 8192) (budget : 64 ≤ axis.most)
    (chosen : t.f.y = (AreasAxis.run fuel axis).result)
    (first : 0 ≤ t.f.done) (last : t.f.done < axis.dst)
    (enough : let rows := areasWindow t.f.y t.f.done
              (rows.«end» - rows.start).toNat ≤ fuel) :
    let s := (NextTotal.run fuel t).result
    0 < s ∧ s ≤ axis.most ∧
    if axis.most < 8192 ∧ axis.src > 64 * axis.dst then s = 64 * t.f.y.whole
    else -axis.dst ≤ s * axis.dst - axis.src * t.f.y.whole ∧
      s * axis.dst - axis.src * t.f.y.whole ≤ axis.dst := by
  have scale := selected axis fuel steps dest size limit budget
  dsimp only at scale
  rw [← chosen] at scale
  obtain ⟨q, src, dst, most, sparse⟩ := scale
  have last' : t.f.done < t.f.y.dst := by rw [dst]; exact last
  have positive := next_total t fuel q.dest q.size q.full q.limit q.mode first last' enough
  have bound := final q first last' (complete t fuel q first last' enough)
  rw [most] at positive
  refine ⟨positive.1, positive.2, ?_⟩
  split
  · rename_i small
    exact bound.2 (sparse.mpr small)
  · rename_i ordinary
    have normal := q.mode.resolve_right (mt sparse.mp ordinary)
    rw [← src, ← dst]
    exact bound.1 normal

/-- info: 'Kotsubu.Spec.Areas.Shares.row_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms row_total

/-- info: 'Kotsubu.Spec.Areas.Shares.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms selected

end Kotsubu.Spec.Areas.Shares
