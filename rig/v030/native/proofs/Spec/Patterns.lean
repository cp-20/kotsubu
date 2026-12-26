import Spec.Meaning
import Spec.Pieces

/-! # The patterns of lossy pictures can make every square

`Piece.loss_le` in Spec/Meaning.lean says how large the loss of a square can be. It
only holds for patterns that are at right angles to each other and can make every
square. Here is the proof that all squares of JPEG and lossy WebP files have such
patterns: `Photo.complete` and `Macroblock.complete`.

Only the 4 or 8 waves along a row need a calculation. The rest follows from these
rules:
- If waves can make every row, then their products can make every square
  (`Basis.products`).
- Such patterns are at right angles to each other, too (`Basis.angles`).
- In a macroblock with the second transform, the patterns of this transform make the
  mean of each small square. The others make the differences to these means
  (`macroblock_basis`). -/

namespace Kotsubu.Spec

/- ---- Sums ---- -/

/-- A sum of m · n numbers in groups of n -/
theorem total_groups (m n : Nat) (f : Nat → Rat) :
    total ((List.range (m * n)).map f) =
      total ((List.range m).map fun v => total ((List.range n).map fun u => f (v * n + u))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, List.range_add, List.map_append, total_append, ih, List.range_succ, List.map_append, total_append]
    simp [total_cons, total_nil, Rat.add_zero, Function.comp_def]

/-- A sum of products over a square is the product of the sums over a row and a column. -/
theorem total_products (n : Nat) (f g : Nat → Rat) :
    total ((List.range (n * n)).map fun i => f (i % n) * g (i / n)) =
      total ((List.range n).map f) * total ((List.range n).map g) := by
  rw [total_groups, ← total_mul]
  refine congrArg total (List.map_congr_left fun v _ => ?_)
  rw [Rat.mul_comm, ← total_mul]
  refine congrArg total (List.map_congr_left fun u hu => ?_)
  have hu := List.mem_range.mp hu
  rw [Nat.mul_comm v n, Nat.mul_add_mod, Nat.mod_eq_of_lt hu, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hu]
  grind

theorem total_perm {a b : List Rat} (same : a.Perm b) : total a = total b :=
  same.foldl_eq' (fun x _ y _ z => by grind) 0

theorem total_same (n : Nat) (c : Rat) : total ((List.range n).map fun _ => c) = n * c := by
  induction n with
  | zero => simp [total_nil, Rat.zero_mul]
  | succ n ih =>
    rw [List.range_succ, List.map_append, total_append, ih]
    simp only [List.map_cons, List.map_nil, total_cons, total_nil, Rat.natCast_add]
    grind

theorem total_sublist {α : Type} {a b : List α} (f : α → Rat) (inside : a.Sublist b) (positive : ∀ x ∈ b, 0 ≤ f x) :
    total (a.map f) ≤ total (b.map f) := by
  induction inside with
  | slnil => exact Rat.le_refl
  | cons x _ ih =>
    rw [List.map_cons, total_cons]
    have := positive x (by simp)
    have := ih fun y hy => positive y (by simp [hy])
    grind
  | cons_cons x _ ih =>
    rw [List.map_cons, total_cons, List.map_cons, total_cons]
    have := ih fun y hy => positive y (by simp [hy])
    grind

/- ---- Patterns that can make every square ---- -/

/-- Patterns that can make every square, and none of them is zero everywhere -/
structure Basis {α : Type} (n : Nat) (patterns : List α) (at' : α → Nat → Rat) : Prop where
  complete : Complete n patterns at'
  some : ∀ t ∈ patterns, along n (at' t) (at' t) ≠ 0

theorem Basis.congr {α : Type} {n : Nat} {patterns : List α} {f g : α → Nat → Rat} (basis : Basis n patterns f)
    (same : ∀ t ∈ patterns, ∀ i, i < n → g t i = f t i) : Basis n patterns g := by
  have squares : ∀ t ∈ patterns, along n (g t) (g t) = along n (f t) (f t) := fun t ht =>
    congrArg total (List.map_congr_left fun i hi => by rw [same t ht i (List.mem_range.mp hi)])
  refine ⟨fun i hi j hj => ?_, fun t ht => squares t ht ▸ basis.some t ht⟩
  rw [← basis.complete i hi j hj]
  exact congrArg total (List.map_congr_left fun t ht => by rw [same t ht i hi, same t ht j hj, squares t ht])

/-- If waves can make every row, then their products can make every square. -/
theorem Basis.products {n : Nat} {waves : Nat → Nat → Rat} (basis : Basis n (List.range n) waves) {c : Rat}
    (hc : c ≠ 0) :
    Basis (n * n) (List.range (n * n)) fun k i => c * (waves (k % n) (i % n) * waves (k / n) (i / n)) := by
  let squares (k : Nat) : Rat := along n (waves k) (waves k)
  have product (k : Nat) : along (n * n) (fun i => c * (waves (k % n) (i % n) * waves (k / n) (i / n)))
      (fun i => c * (waves (k % n) (i % n) * waves (k / n) (i / n))) = c * c * (squares (k % n) * squares (k / n)) := by
    show total _ = c * c * (total _ * total _)
    rw [← total_products, ← total_mul]
    exact congrArg total (List.map_congr_left fun i _ => by grind)
  have positive {i : Nat} (hi : i < n * n) : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hi
  constructor
  · intro i hi j hj
    have both := total_products n (fun k => waves k (i % n) * waves k (j % n) / squares k)
      (fun k => waves k (i / n) * waves k (j / n) / squares k)
    rw [basis.complete _ (Nat.mod_lt i (positive hi)) _ (Nat.mod_lt j (positive hi)),
      basis.complete _ (Nat.div_lt_of_lt_mul hi) _ (Nat.div_lt_of_lt_mul hj)] at both
    have same : i = j ↔ i % n = j % n ∧ i / n = j / n :=
      ⟨fun h => by simp [h], fun h => by rw [← Nat.div_add_mod i n, ← Nat.div_add_mod j n, h.1, h.2]⟩
    have : (if i = j then (1 : Rat) else 0) = (if i % n = j % n then 1 else 0) * if i / n = j / n then 1 else 0 := by
      split <;> split <;> split <;> simp_all
    rw [this, ← both]
    refine congrArg total (List.map_congr_left fun k _ => ?_)
    rw [product]
    simp only [Rat.div_def, Rat.inv_mul_rev]
    grind
  · intro k hk
    have hk := List.mem_range.mp hk
    have column := basis.some _ (List.mem_range.mpr (Nat.mod_lt k (positive hk)))
    have row := basis.some _ (List.mem_range.mpr (Nat.div_lt_of_lt_mul hk))
    rw [product]
    simp only [ne_eq, Rat.mul_eq_zero, not_or]
    exact ⟨⟨hc, hc⟩, column, row⟩

/-- By Parseval's theorem, the squares of a pattern are the sum of its squared
    strengths in all patterns. It alone makes this sum already, so all others have a
    strength of 0 in it. -/
theorem Basis.angles {α : Type} {n : Nat} {patterns : List α} {at' : α → Nat → Rat} (basis : Basis n patterns at') :
    patterns.Pairwise fun s t => along n (at' s) (at' t) = 0 := by
  have square (x : Rat) : 0 ≤ x * x := by
    rcases (Rat.le_total : 0 ≤ x ∨ x ≤ 0) with positive | negative
    · exact Rat.mul_nonneg positive positive
    · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind)
      grind
  rw [List.pairwise_iff_forall_sublist]
  intro s t both
  have hs := basis.some s (both.subset (by simp))
  have ht := basis.some t (both.subset (by simp))
  have less := total_sublist (fun x => (along n (at' t) (at' x) / along n (at' x) (at' x)) ^ 2 * along n (at' x) (at' x))
    both fun x _ => Rat.mul_nonneg (by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]; exact square _)
      (along_self ..)
  rw [← parseval basis.complete basis.some (at' t)] at less
  simp only [List.map_cons, List.map_nil, total_cons, total_nil] at less
  have positive := along_self n (at' s)
  rw [along_comm]
  generalize along n (at' t) (at' s) = x at *
  generalize along n (at' s) (at' s) = q at *
  generalize along n (at' t) (at' t) = r at *
  have : (r / r) ^ 2 * r = r := by grind
  have : (x / q) ^ 2 * q = x * x / q := by grind
  have none := Rat.mul_le_mul_of_nonneg_right (a := x * x / q) (b := 0) (by grind) positive
  rw [show x * x / q * q = x * x by grind, Rat.zero_mul] at none
  rcases Rat.mul_eq_zero.mp (Rat.le_antisymm none (square x)) with h | h <;> exact h

/- ---- Small squares ---- -/

theorem cosines_basis : Basis 64 (List.range 64) fun k i => cosines[k]![i]! := by
  have waves : Basis 8 (List.range 8) fun k i => wave k (2 * i + 1) :=
    ⟨by unfold Complete along; decide +kernel, by unfold along; decide +kernel⟩
  refine (waves.products (c := 1) (by grind)).congr fun k hk i hi => ?_
  have hk : k < 64 := List.mem_range.mp hk
  have hi : i < 64 := hi
  simp only [Rat.one_mul]
  simp [cosines, hk, hi, Nat.mod_lt, show k / 8 < 8 by omega, show i / 8 < 8 by omega]

namespace Vp8

theorem patterns_basis {waves : Array (Array Rat)} (basis : Basis 4 (List.range 4) fun k i => waves[k]![i]!) :
    Basis 16 (List.range 16) fun k i => (patterns waves)[k]![i]! := by
  refine (basis.products (c := 1 / 8) (by grind)).congr fun k hk i hi => ?_
  simp [patterns, show k < 16 from List.mem_range.mp hk, show i < 16 from hi, Rat.div_def, Rat.mul_comm]

theorem dct_basis : Basis 16 (List.range 16) fun k i => dctPatterns[k]![i]! :=
  patterns_basis ⟨by unfold Complete along; decide +kernel, by unfold along; decide +kernel⟩

theorem wht_basis : Basis 16 (List.range 16) fun k i => whtPatterns[k]![i]! :=
  patterns_basis ⟨by unfold Complete along; decide +kernel, by unfold along; decide +kernel⟩

/- ---- The samples of a macroblock ---- -/

/-- The number of the small square with sample i of a macroblock -/
def smallSquare (i : Nat) : Nat := 4 * (i / 16 / 4) + i % 16 / 4

/-- The place of sample i of a macroblock in its small square -/
def smallPlace (i : Nat) : Nat := 4 * (i / 16 % 4) + i % 16 % 4

theorem smallSquare_lt {i : Nat} (hi : i < 256) : smallSquare i < 16 := by unfold smallSquare; omega

theorem smallPlace_lt (i : Nat) : smallPlace i < 16 := by unfold smallPlace; omega

/-- A sum over a macroblock, one small square after the other -/
theorem total_small (f : Nat → Nat → Rat) :
    total ((List.range 256).map fun i => f (smallSquare i) (smallPlace i)) =
      total ((List.range 16).map fun square => total ((List.range 16).map fun place => f square place)) := by
  have order : ((List.range 256).map fun i => smallSquare i * 16 + smallPlace i).Perm (List.range (16 * 16)) := by
    decide +kernel
  have back (s : Nat) {p : Nat} (hp : p < 16) : f ((s * 16 + p) / 16) ((s * 16 + p) % 16) = f s p := by
    rw [show (s * 16 + p) / 16 = s by omega, show (s * 16 + p) % 16 = p by omega]
  have sums := (total_perm (order.map fun n => f (n / 16) (n % 16))).trans (total_groups 16 16 _)
  rw [List.map_map] at sums
  refine .trans (congrArg total (List.map_congr_left fun i _ => ?_)) (sums.trans ?_)
  · exact (back _ (smallPlace_lt i)).symm
  · exact congrArg total (List.map_congr_left fun s _ => congrArg total (List.map_congr_left fun p hp =>
      back s (List.mem_range.mp hp)))

/-- A pattern for a macroblock from its values in each small square -/
def spread (value : (square place : Nat) → Rat) : Array Rat :=
  Array.ofFn fun i : Fin 256 => value (smallSquare i.val) (smallPlace i.val)

theorem spread_at (f : Nat → Nat → Rat) {i : Nat} (hi : i < 256) :
    (spread f)[i]! = f (smallSquare i) (smallPlace i) := by
  simp [spread, hi]

/- ---- The patterns of a macroblock with the second transform ---- -/

/-- The sum of the squares of a pattern -/
def squares (n : Nat) (a : Array Rat) : Rat := along n (a[·]!) (a[·]!)

/-- What a pattern adds to sample j of a square that is 1 at sample i, and 0 everywhere
    else: its strength there times its value -/
def share (n : Nat) (a : Array Rat) (i j : Nat) : Rat := a[i]! * a[j]! / squares n a

theorem squares_spread (f : Nat → Nat → Rat) :
    squares 256 (spread f) = total ((List.range 16).map fun s => along 16 (f s) (f s)) :=
  .trans (congrArg total (List.map_congr_left fun i hi => by simp only [spread_at f (List.mem_range.mp hi)]))
    (total_small fun s p => f s p * f s p)

theorem flatMap_at {α β : Type} {c : Nat} (f : α → List β) (size : ∀ x, (f x).length = c) (l : List α) (s k : Nat)
    (hk : k < c) : (l.flatMap f)[s * c + k]? = l[s]?.bind fun x => (f x)[k]? := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons]
    cases s with
    | zero => rw [List.getElem?_append_left (by rw [size]; omega)]; simp
    | succ s =>
      rw [List.getElem?_append_right (by rw [size, Nat.succ_mul]; omega), size, List.getElem?_cons_succ, ← ih s,
        show (s + 1) * c + k - c = s * c + k by rw [Nat.succ_mul]; omega]

/-- The first 16 patterns are those of the second transform. -/
theorem second_patterns {n : Nat} (hn : n < 16) :
    macroblockPatterns[n]! = spread fun square _ => whtPatterns[n]![square]! / 8 := by
  unfold macroblockPatterns
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_append_left (by simpa using hn)]
  simp [spread, smallSquare]

/-- Then each small square has 15. -/
theorem other_patterns {s k : Nat} (hs : s < 16) (hk : k < 15) :
    macroblockPatterns[16 + (s * 15 + k)]! =
      spread fun square place => if square = s then dctPatterns[k + 1]![place]! else 0 := by
  unfold macroblockPatterns
  dsimp only
  rw [getElem!_def, Array.getElem?_append_right (by simp), Array.size_ofFn, Nat.add_sub_cancel_left,
    List.getElem?_toArray, flatMap_at (c := 15) _ (by simp) _ _ _ hk]
  simp [hs, hk, spread, smallSquare, smallPlace]

theorem second_or_other {n : Nat} (hn : n < 256) :
    n < 16 ∨ ∃ s k, s < 16 ∧ k < 15 ∧ n = 16 + (s * 15 + k) := by
  by_cases second : n < 16
  · exact .inl second
  · exact .inr ⟨(n - 16) / 15, (n - 16) % 15, by omega, by omega, by omega⟩

theorem total_macroblock (f : Nat → Rat) :
    total ((List.range 256).map f) = total ((List.range 16).map f) +
      total ((List.range 16).map fun s => total ((List.range 15).map fun k => f (16 + (s * 15 + k)))) := by
  rw [show 256 = 16 + 16 * 15 from rfl, List.range_add, List.map_append, total_append, List.map_map, total_groups]
  rfl

theorem second_squares {n : Nat} (hn : n < 16) :
    squares 256 macroblockPatterns[n]! = 1 / 4 * squares 16 whtPatterns[n]! := by
  rw [second_patterns hn, squares_spread]
  unfold squares along
  rw [← total_mul]
  refine congrArg total (List.map_congr_left fun s _ => ?_)
  rw [total_same, show ((16 : Nat) : Rat) = 16 from rfl]
  grind

theorem other_squares {s k : Nat} (hs : s < 16) (hk : k < 15) :
    squares 256 macroblockPatterns[16 + (s * 15 + k)]! = squares 16 dctPatterns[k + 1]! := by
  rw [other_patterns hs hk, squares_spread]
  refine .trans (congrArg total (List.map_congr_left fun t _ => ?_))
    ((total_one 16 s fun _ => squares 16 dctPatterns[k + 1]!).trans (ite_eq_left hs))
  by_cases h : s = t
  · simp [h, Rat.one_mul, squares]
  · simp [h, show t ≠ s from fun e => h e.symm, along, total_zero, Rat.mul_zero, Rat.zero_mul]

/-- The second transform makes the mean of each small square: 1 / 16 at all of its 16
    places if one of them is 1. -/
theorem total_second {i j : Nat} (hi : i < 256) (hj : j < 256) :
    total ((List.range 16).map fun n => share 256 macroblockPatterns[n]! i j) =
      1 / 16 * if smallSquare i = smallSquare j then 1 else 0 := by
  rw [← wht_basis.complete _ (smallSquare_lt hi) _ (smallSquare_lt hj), ← total_mul]
  refine congrArg total (List.map_congr_left fun n hn => ?_)
  have hn := List.mem_range.mp hn
  show _ = 1 / 16 * share 16 whtPatterns[n]! _ _
  unfold share
  rw [second_squares hn, second_patterns hn, spread_at _ hi, spread_at _ hj]
  simp only [Rat.div_def, Rat.inv_mul_rev]
  grind

/-- The first pattern of a small square would make its mean. All others make the rest. -/
theorem total_rest {p q : Nat} (hp : p < 16) (hq : q < 16) :
    total ((List.range 15).map fun k => share 16 dctPatterns[k + 1]! p q) = (if p = q then 1 else 0) - 1 / 16 := by
  have all : total ((List.range 16).map fun k => share 16 dctPatterns[k]! p q) = _ := dct_basis.complete _ hp _ hq
  have first : ∀ p, p < 16 → ∀ q, q < 16 → share 16 dctPatterns[0]! p q = 1 / 16 := by
    unfold share squares along; decide +kernel
  rw [show List.range 16 = 0 :: (List.range 15).map (· + 1) from rfl, List.map_cons, total_cons, List.map_map,
    first p hp q hq, Function.comp_def] at all
  grind

theorem total_others {i j : Nat} (hi : i < 256) (hj : j < 256) :
    total ((List.range 16).map fun s =>
      total ((List.range 15).map fun k => share 256 macroblockPatterns[16 + (s * 15 + k)]! i j)) =
      if smallSquare i = smallSquare j then (if smallPlace i = smallPlace j then 1 else 0) - 1 / 16 else 0 := by
  rw [← total_rest (smallPlace_lt i) (smallPlace_lt j)]
  refine .trans (congrArg total (List.map_congr_left fun s hs => ?_)) ((total_one 16 (smallSquare i) fun s =>
    if s = smallSquare j then total ((List.range 15).map fun k =>
      share 16 dctPatterns[k + 1]! (smallPlace i) (smallPlace j)) else 0).trans (ite_eq_left (smallSquare_lt hi)))
  have : ∀ k ∈ List.range 15, share 256 macroblockPatterns[16 + (s * 15 + k)]! i j =
      (if smallSquare i = s ∧ smallSquare j = s then 1 else 0) *
        share 16 dctPatterns[k + 1]! (smallPlace i) (smallPlace j) := by
    intro k hk
    have hs := List.mem_range.mp hs
    have hk := List.mem_range.mp hk
    unfold share
    rw [other_squares hs hk, other_patterns hs hk, spread_at _ hi, spread_at _ hj]
    by_cases a : smallSquare i = s <;> by_cases b : smallSquare j = s <;>
      simp [a, b, Rat.div_def, Rat.mul_zero, Rat.zero_mul, Rat.one_mul]
  rw [List.map_congr_left this, total_mul]
  by_cases a : smallSquare i = s <;> by_cases b : s = smallSquare j <;>
    simp [a, b, eq_comm, Rat.mul_zero, Rat.zero_mul, Rat.one_mul]

theorem macroblock_basis : Basis 256 (List.range 256) fun n i => macroblockPatterns[n]![i]! := by
  constructor
  · intro i hi j hj
    show total ((List.range 256).map fun n => share 256 macroblockPatterns[n]! i j) = _
    have same : i = j ↔ smallSquare i = smallSquare j ∧ smallPlace i = smallPlace j := by
      unfold smallSquare smallPlace; omega
    rw [total_macroblock, total_second hi hj, total_others hi hj]
    by_cases a : smallSquare i = smallSquare j <;> by_cases b : smallPlace i = smallPlace j <;>
      simp [a, b, same] <;> grind
  · intro n hn
    show squares 256 macroblockPatterns[n]! ≠ 0
    rcases second_or_other (List.mem_range.mp hn) with second | ⟨s, k, hs, hk, rfl⟩
    · rw [second_squares second]
      have : squares 16 whtPatterns[n]! ≠ 0 := wht_basis.some n (List.mem_range.mpr second)
      grind
    · rw [other_squares hs hk]
      exact dct_basis.some _ (List.mem_range.mpr (by omega))

end Vp8

/- ---- All squares of a file ---- -/

/-- A square is complete if its terms have all patterns of such a table, in order. -/
theorem Piece.complete_of {p : Piece} {n : Nat} {table : Nat → Array Rat}
    (basis : Basis n (List.range n) fun k i => (table k)[i]!) (sizes : ∀ k, k < n → (table k).size = n)
    (terms : p.terms.map (·.pattern) = (List.range n).map table) (side : p.side * p.side = n)
    (prediction : p.prediction.size = n) : p.Complete := by
  subst side
  have each {P : Array Rat → Prop} (h : ∀ k, k < p.side * p.side → P (table k)) : ∀ t ∈ p.terms, P t.pattern := by
    intro t ht
    have : t.pattern ∈ p.terms.map (·.pattern) := List.mem_map_of_mem ht
    rw [terms, List.mem_map] at this
    obtain ⟨k, hk, e⟩ := this
    exact e ▸ h k (List.mem_range.mp hk)
  have sizes := each (P := fun a => a.size = p.side * p.side) sizes
  have whole : Basis (p.side * p.side) p.terms fun t i => t.pattern[i]! := by
    refine ⟨fun i hi j hj => ?_, each (P := fun a => along (p.side * p.side) (a[·]!) (a[·]!) ≠ 0) fun k hk =>
      basis.some k (List.mem_range.mpr hk)⟩
    rw [← basis.complete i hi j hj]
    have := congrArg (List.map fun a : Array Rat => a[i]! * a[j]! / along (p.side * p.side) (a[·]!) (a[·]!)) terms
    rw [List.map_map, List.map_map] at this
    exact congrArg total this
  exact {
    prediction, sizes
    some := fun t ht => dot_along (sizes t ht) (sizes t ht) ▸ whole.some t ht
    angles := whole.angles.imp_of_mem fun hs ht zero => (dot_along (sizes _ hs) (sizes _ ht)).trans zero
    complete := whole.complete }

/-- All squares of a JPEG picture -/
theorem Photo.complete (p : Photo) : ∀ q ∈ p.pieces, q.Complete := by
  intro q hq
  simp only [Photo.pieces, List.mem_flatMap, List.mem_map] at hq
  obtain ⟨_, _, _, _, _, _, rfl⟩ := hq
  exact Piece.complete_of cosines_basis (fun k hk => by simp [cosines, hk]) (by simp) rfl (by simp)

theorem Macroblock.square_complete {m : Macroblock} (h : m.sound = true) {i : Nat} (hi : i < 24)
    (plane x y mean waves : Nat) : (m.square i plane x y mean waves).Complete := by
  refine Piece.complete_of Vp8.dct_basis (fun k hk => by simp [Vp8.dctPatterns, Vp8.patterns, hk])
    (by simp [Macroblock.square]) rfl ?_
  simp only [Macroblock.sound, Bool.and_eq_true, decide_eq_true_eq, Array.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨_, count⟩, size⟩, _⟩, _⟩, _⟩ := h
  simp [Macroblock.square, getElem!_pos m.predictions i (by omega), (size i (by omega)).1]

theorem Macroblock.whole_complete (m : Macroblock) (second : Array Int) (x y : Nat) :
    (m.whole second x y).Complete := by
  refine Piece.complete_of Vp8.macroblock_basis (fun n hn => ?_) (by simp [Macroblock.whole]) rfl
    (by simp [Macroblock.whole])
  rcases Vp8.second_or_other hn with second | ⟨s, k, hs, hk, rfl⟩
  · simp [Vp8.second_patterns second, Vp8.spread]
  · simp [Vp8.other_patterns hs hk, Vp8.spread]

/-- All squares of a macroblock, with the second transform or without it. It has to be
    sound because the sizes of its predictions are part of this. -/
theorem Macroblock.complete (m : Macroblock) (h : m.sound = true) (column row : Nat) :
    ∀ p ∈ m.pieces column row, p.Complete := by
  intro p hp
  simp only [Macroblock.pieces, List.mem_append, List.mem_map, List.mem_range] at hp
  rcases hp with brightness | ⟨i, hi, rfl⟩
  · split at brightness
    · rw [List.mem_singleton.mp brightness]
      exact m.whole_complete ..
    · simp only [List.mem_map, List.mem_range] at brightness
      obtain ⟨i, hi, rfl⟩ := brightness
      exact square_complete h (by omega) ..
  · exact square_complete h (by omega) ..

end Kotsubu.Spec
