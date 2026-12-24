import Spec.Contract

/-! # What the definitions mean

Some consequences of the definitions in other words. They show that the promise
is about what people see: the size of a result, how it looks in front of any
background, and how large the loss of a lossy file can be. -/

namespace Kotsubu.Spec

/- ---- Sizes ---- -/

/-- A result is never larger than the box or the picture, and never empty. -/
theorem fitted_inside {w h : Nat} (width height : Option Nat) (hw : 1 ≤ w) (hh : 1 ≤ h)
    (some_width : ∀ x ∈ width, 1 ≤ x) (some_height : ∀ y ∈ height, 1 ≤ y) :
    let (x, y) := fitted w h width height
    1 ≤ x ∧ x ≤ w ∧ x ≤ width.getD w ∧ 1 ≤ y ∧ y ≤ h ∧ y ≤ height.getD h := by
  have a : 1 ≤ width.getD w := by cases width <;> simp_all
  have b : 1 ≤ height.getD h := by cases height <;> simp_all
  unfold fitted
  generalize width.getD w = p at *
  generalize height.getD h = q at *
  dsimp only
  split <;> rename_i wide
  · have : h * min w p / w ≤ min h q := Nat.div_le_of_le_mul (by rw [Nat.mul_comm h, Nat.mul_comm w]; exact wide)
    dsimp only
    omega
  · have : w * min h q / h ≤ min w p := Nat.div_le_of_le_mul (by rw [Nat.mul_comm w, Nat.mul_comm h]; omega)
    dsimp only
    omega

/-- One side is as large as possible. The other one keeps the proportions, as
    far as whole pixels can. -/
theorem fitted_proportions (w h : Nat) (width height : Option Nat) (hw : 1 ≤ w) (hh : 1 ≤ h) :
    let (x, y) := fitted w h width height
    (x = min w (width.getD w) ∧ (y * w ≤ h * x ∨ y = 1) ∧ h * x < (y + 1) * w) ∨
    (y = min h (height.getD h) ∧ (x * h ≤ w * y ∨ x = 1) ∧ w * y < (x + 1) * h) := by
  have down (a b : Nat) (positive : 0 < b) :
      (max 1 (a / b) * b ≤ a ∨ max 1 (a / b) = 1) ∧ a < (max 1 (a / b) + 1) * b := by
    have low := Nat.div_mul_le_self a b
    have high := Nat.lt_mul_div_succ a positive
    have more := Nat.mul_le_mul_right b (Nat.le_max_right 1 (a / b))
    rw [Nat.mul_comm, Nat.add_mul] at high
    refine ⟨?_, by rw [Nat.add_mul]; omega⟩
    rcases Nat.le_total 1 (a / b) with one | none
    · rw [Nat.max_eq_right one]; exact .inl low
    · exact .inr (Nat.max_eq_left none)
  unfold fitted
  dsimp only
  split
  · exact .inl ⟨rfl, down _ w hw⟩
  · exact .inr ⟨rfl, down _ h hh⟩

/- ---- In front of any background ---- -/

theorem distance_le {a b t : Rat} : distance a b ≤ t ↔ a - b ≤ t ∧ b - a ≤ t := by
  unfold distance
  split <;> grind

/-- A difference that changes evenly from a black to a white background is
    never larger in between. -/
theorem between {p q alpha beta background t : Rat} (low : 0 ≤ background) (high : background ≤ 255)
    (black : distance (p + (1 - alpha / 255) * 0) (q + (1 - beta / 255) * 0) ≤ t)
    (white : distance (p + (1 - alpha / 255) * 255) (q + (1 - beta / 255) * 255) ≤ t) :
    distance (p + (1 - alpha / 255) * background) (q + (1 - beta / 255) * background) ≤ t := by
  rw [distance_le] at *
  rcases (Rat.le_total : alpha ≤ beta ∨ beta ≤ alpha) with less | more
  · have a := Rat.mul_nonneg (a := beta - alpha) (b := background) (by grind) low
    have b := Rat.mul_nonneg (a := beta - alpha) (b := 255 - background) (by grind) (by grind)
    grind
  · have a := Rat.mul_nonneg (a := alpha - beta) (b := background) (by grind) low
    have b := Rat.mul_nonneg (a := alpha - beta) (b := 255 - background) (by grind) (by grind)
    grind

/-- If two pixels are near by the definition, which only looks at a black and a
    white background, then they are near in front of every color. -/
theorem near_everywhere {t : Rat} {p q : Light} (alike : p.near t q = true) {r g b : Rat}
    (hr : 0 ≤ r ∧ r ≤ 255) (hg : 0 ≤ g ∧ g ≤ 255) (hb : 0 ≤ b ∧ b ≤ 255) :
    let u := p.over (.solid r g b)
    let v := q.over (.solid r g b)
    distance u.r v.r ≤ t ∧ distance u.g v.g ≤ t ∧ distance u.b v.b ≤ t := by
  simp only [Light.near, Light.over, Light.solid, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    at alike ⊢
  obtain ⟨⟨⟨r0, g0⟩, b0⟩, ⟨r1, g1⟩, b1⟩ := alike
  exact ⟨between hr.1 hr.2 (of_decide_eq_true r0) (of_decide_eq_true r1),
    between hg.1 hg.2 (of_decide_eq_true g0) (of_decide_eq_true g1),
    between hb.1 hb.2 (of_decide_eq_true b0) (of_decide_eq_true b1)⟩

/- ---- Losses ---- -/

section
variable {α β : Type}

theorem total_cons (a : Rat) (l : List Rat) : total (a :: l) = a + total l := by
  have shift (l : List Rat) : ∀ s : Rat, l.foldl (· + ·) s = s + l.foldl (· + ·) 0 := by
    induction l with
    | nil => intro s; simp [Rat.add_zero]
    | cons b l ih => intro s; simp only [List.foldl_cons]; rw [ih (s + b), ih (0 + b)]; grind
  unfold total
  rw [List.foldl_cons, shift]
  grind

theorem total_nil : total [] = 0 := rfl

theorem total_append (l k : List Rat) : total (l ++ k) = total l + total k := by
  induction l with
  | nil => simp [total_nil, Rat.zero_add]
  | cons a l ih => rw [List.cons_append, total_cons, total_cons, ih]; grind

theorem total_add (l : List α) (f g : α → Rat) :
    total (l.map fun x => f x + g x) = total (l.map f) + total (l.map g) := by
  induction l with
  | nil => simp [total_nil, Rat.add_zero]
  | cons a l ih => simp only [List.map_cons, total_cons, ih]; grind

theorem total_mul (c : Rat) (l : List α) (f : α → Rat) : total (l.map fun x => c * f x) = c * total (l.map f) := by
  induction l with
  | nil => simp [total_nil, Rat.mul_zero]
  | cons a l ih => simp only [List.map_cons, total_cons, ih]; grind

theorem total_zero (l : List α) : total (l.map fun _ => 0) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, total_cons, ih]; grind

/-- The order of two sums makes no difference. -/
theorem total_swap (l : List α) (k : List β) (f : α → β → Rat) :
    total (l.map fun x => total (k.map fun y => f x y)) = total (k.map fun y => total (l.map fun x => f x y)) := by
  induction l with
  | nil => simp only [List.map_nil, total_nil, total_zero]
  | cons a l ih => simp only [List.map_cons, total_cons, ih, total_add]

theorem total_le (l : List α) (f g : α → Rat) (h : ∀ x ∈ l, f x ≤ g x) : total (l.map f) ≤ total (l.map g) := by
  induction l with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    simp only [List.map_cons, total_cons]
    have := h a (by simp)
    have := ih fun x hx => h x (by simp [hx])
    grind

/-- Only one value counts. -/
theorem total_one (n i : Nat) (f : Nat → Rat) :
    total ((List.range n).map fun j => (if i = j then 1 else 0) * f j) = if i < n then f i else 0 := by
  induction n with
  | zero => simp [total_nil]
  | succ n ih =>
    rw [List.range_succ, List.map_append, total_append, ih]
    simp only [List.map_cons, List.map_nil, total_cons, total_nil]
    split <;> split <;> split <;> first | omega | grind

/-- `dot` for functions: the sum of f i · g i for i < n -/
def along (n : Nat) (f g : Nat → Rat) : Rat := total ((List.range n).map fun i => f i * g i)

theorem along_mul (n : Nat) (f g : Nat → Rat) (c : Rat) : along n (fun i => c * f i) g = c * along n f g := by
  unfold along
  rw [← total_mul]
  congr 1
  exact List.map_congr_left fun i _ => by grind

theorem along_add (n : Nat) (f g k : Nat → Rat) : along n (fun i => f i + g i) k = along n f k + along n g k := by
  unfold along
  rw [← total_add]
  congr 1
  exact List.map_congr_left fun i _ => by grind

/-- Patterns that can make every square: values at all places come back from
    their strengths. -/
def Complete (n : Nat) (patterns : List α) (at' : α → Nat → Rat) : Prop :=
  ∀ i, i < n → ∀ j, j < n →
    total (patterns.map fun t => at' t i * at' t j / along n (at' t) (at' t)) = if i = j then 1 else 0

/-- Then the sum of all squared values is the sum of the squared strengths, each
    times the squares of its pattern (Parseval's theorem). -/
theorem parseval {n : Nat} {patterns : List α} {at' : α → Nat → Rat} (complete : Complete n patterns at')
    (some : ∀ t ∈ patterns, along n (at' t) (at' t) ≠ 0) (e : Nat → Rat) :
    along n e e = total (patterns.map fun t =>
      (along n e (at' t) / along n (at' t) (at' t)) ^ 2 * along n (at' t) (at' t)) := by
  -- Both sides are the sum of e i · e j · (1 if i = j, else 0) for all i and j.
  have right : ∀ t ∈ patterns, (along n e (at' t) / along n (at' t) (at' t)) ^ 2 * along n (at' t) (at' t) =
      total ((List.range n).map fun i => total ((List.range n).map fun j =>
        e i * e j * (at' t i * at' t j / along n (at' t) (at' t)))) := by
    intro t ht
    have positive := some t ht
    generalize along n (at' t) (at' t) = q at *
    have : (along n e (at' t) / q) ^ 2 * q = along n e (at' t) / q * along n e (at' t) := by grind
    rw [this]
    conv => lhs; rhs; unfold along
    rw [← total_mul]
    congr 1
    apply List.map_congr_left
    intro i _
    have : along n e (at' t) / q * (e i * at' t i) = e i * at' t i / q * along n e (at' t) := by grind
    rw [this]
    unfold along
    rw [← total_mul]
    congr 1
    exact List.map_congr_left fun j _ => by grind
  rw [List.map_congr_left right, total_swap]
  show total _ = _
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [total_swap]
  have inner : ∀ j ∈ List.range n,
      total (patterns.map fun t => e i * e j * (at' t i * at' t j / along n (at' t) (at' t))) =
      (if i = j then 1 else 0) * (e i * e j) := by
    intro j hj
    rw [total_mul, complete i (List.mem_range.mp hi) j (List.mem_range.mp hj)]
    grind
  rw [List.map_congr_left inner, total_one, ite_eq_left (List.mem_range.mp hi)]

theorem along_comm (n : Nat) (f g : Nat → Rat) : along n f g = along n g f := by
  unfold along
  congr 1
  exact List.map_congr_left fun i _ => Rat.mul_comm _ _

theorem along_self (n : Nat) (f : Nat → Rat) : 0 ≤ along n f f := by
  have := total_le (List.range n) (fun _ => 0) (fun i => f i * f i) fun i _ => by
    rcases (Rat.le_total : 0 ≤ f i ∨ f i ≤ 0) with positive | negative
    · exact Rat.mul_nonneg positive positive
    · have := Rat.mul_nonneg (a := -f i) (b := -f i) (by grind) (by grind)
      grind
  rwa [total_zero] at this

theorem along_total (n : Nat) (patterns : List α) (f : α → Nat → Rat) (g : Nat → Rat) :
    along n (fun i => total (patterns.map fun s => f s i)) g = total (patterns.map fun s => along n (f s) g) := by
  unfold along
  rw [← total_swap]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Rat.mul_comm, ← total_mul]
  congr 1
  exact List.map_congr_left fun s _ => Rat.mul_comm _ _

/-- With patterns at right angles, only a pattern itself adds to its strength. -/
theorem only_itself (n : Nat) (patterns : List α) (at' : α → Nat → Rat) (amount : α → Rat)
    (angles : patterns.Pairwise fun s t => along n (at' s) (at' t) = 0) :
    ∀ t ∈ patterns, total (patterns.map fun s => amount s * along n (at' s) (at' t)) =
      amount t * along n (at' t) (at' t) := by
  induction patterns with
  | nil => simp
  | cons first rest ih =>
    rw [List.pairwise_cons] at angles
    intro t ht
    rw [List.map_cons, total_cons]
    rcases List.mem_cons.mp ht with rfl | later
    · have : ∀ s ∈ rest, amount s * along n (at' s) (at' t) = 0 := fun s hs => by
        rw [along_comm, angles.1 s hs, Rat.mul_zero]
      rw [List.map_congr_left this, total_zero, Rat.add_zero]
    · rw [ih angles.2 t later, angles.1 t later, Rat.mul_zero, Rat.zero_add]
end

theorem dot_along {a b : Array Rat} {n : Nat} (ha : a.size = n) (hb : b.size = n) :
    dot a b = along n (a[·]!) (b[·]!) := by
  unfold dot along
  congr 1
  apply List.ext_getElem
  · simp [ha, hb]
  · intro i h _
    simp only [Array.length_toList, Array.size_zipWith] at h
    simp [getElem!_pos a i (by omega), getElem!_pos b i (by omega)]

theorem add_terms (n : Nat) (terms : List Term) : ∀ sum : Array Rat, sum.size = n → (∀ t ∈ terms, t.pattern.size = n) →
    ∀ i, i < n →
    (terms.foldl (init := sum) fun sum t =>
      if t.level = 0 then sum else sum.zipWith (· + ·) (t.pattern.map (· * (t.level * t.step))))[i]! =
      sum[i]! + total (terms.map fun t => (t.level * t.step : Rat) * t.pattern[i]!) := by
  induction terms with
  | nil => intro sum _ _ i _; simp [total_nil, Rat.add_zero]
  | cons t rest ih =>
    intro sum size sizes i hi
    have first := sizes t (by simp)
    have later : ∀ t ∈ rest, t.pattern.size = n := fun t ht => sizes t (by simp [ht])
    rw [List.foldl_cons, List.map_cons, total_cons]
    split <;> rename_i zero
    · rw [ih _ size later i hi, zero]
      simp [Rat.zero_mul, Rat.zero_add]
    · rw [ih _ (by simp [size, first]) later i hi]
      simp [getElem!_pos, size, first, hi]
      grind

/-- All patterns of a square are at right angles to each other, and they can
    make every square. -/
structure Piece.Complete (p : Piece) : Prop where
  prediction : p.prediction.size = p.side * p.side
  sizes : ∀ t ∈ p.terms, t.pattern.size = p.side * p.side
  some : ∀ t ∈ p.terms, dot t.pattern t.pattern ≠ 0
  angles : p.terms.Pairwise fun s t => dot s.pattern t.pattern = 0
  complete : Spec.Complete (p.side * p.side) p.terms fun t i => t.pattern[i]!

/-- The sum of the squared differences between a square and the source -/
def Piece.loss (p : Piece) (source : Nat → Nat → Rat) : Rat :=
  total ((List.range (p.side * p.side)).map fun i =>
    (source (p.x + i % p.side) (p.y + i / p.side) - p.samples[i]!) ^ 2)

/-- **What right levels mean for the samples.** The sum of the squared errors of
    a square is at most this: for each pattern, the largest error of its
    strength, squared, times the squares of the pattern. These are 1/4 in sum
    for the small patterns of WebP, and 1 for those of JPEG. -/
theorem Piece.loss_le {p : Piece} {precision : Precision} {source : Nat → Nat → Rat} (complete : p.Complete)
    (right : p.right precision source = true) :
    p.loss source ≤ total (p.terms.map fun t =>
      precision t.step t.level ^ 2 * dot t.pattern t.pattern) := by
  let n := p.side * p.side
  let at' (t : Term) (i : Nat) : Rat := t.pattern[i]!
  let amount (t : Term) : Rat := t.level * t.step
  -- What the prediction misses, and what the file still misses
  let missing (i : Nat) : Rat := source (p.x + i % p.side) (p.y + i / p.side) - p.prediction[i]!
  let error (i : Nat) : Rat := missing i + -1 * total (p.terms.map fun t => amount t * at' t i)
  have square (t : Term) (ht : t ∈ p.terms) : dot t.pattern t.pattern = along n (at' t) (at' t) :=
    dot_along (complete.sizes t ht) (complete.sizes t ht)
  have nonzero : ∀ t ∈ p.terms, along n (at' t) (at' t) ≠ 0 := fun t ht => square t ht ▸ complete.some t ht
  have angles : p.terms.Pairwise fun s t => along n (at' s) (at' t) = 0 := by
    refine complete.angles.imp_of_mem fun {s t} hs ht zero => ?_
    rw [← zero, dot_along (complete.sizes s hs) (complete.sizes t ht)]
  have itself := only_itself n p.terms at' amount angles
  have value : p.loss source = along n error error := by
    unfold Piece.loss
    show _ = total _
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have := add_terms n p.terms p.prediction complete.prediction complete.sizes i (List.mem_range.mp hi)
    show (_ - (p.terms.foldl _ p.prediction)[i]!) ^ 2 = _
    rw [this]
    show _ = (missing i + -1 * total (p.terms.map fun t => amount t * at' t i)) *
      (missing i + -1 * total (p.terms.map fun t => amount t * at' t i))
    grind
  have rest (t : Term) (ht : t ∈ p.terms) :
      along n error (at' t) = along n missing (at' t) - amount t * along n (at' t) (at' t) := by
    have : along n error (at' t) =
        along n missing (at' t) + -1 * total (p.terms.map fun s => amount s * along n (at' s) (at' t)) := by
      show along n (fun i => missing i + -1 * total (p.terms.map fun t => amount t * at' t i)) _ = _
      rw [along_add, along_mul, along_total]
      congr 3
      exact List.map_congr_left fun s _ => along_mul ..
    rw [this, itself t ht]
    grind
  rw [value, parseval complete.complete nonzero]
  refine total_le _ _ _ fun t ht => ?_
  have near := (List.all_eq_true.mp right) t ht
  have positive := along_self n (at' t)
  have some := nonzero t ht
  have strong : strength t.pattern (Array.ofFn fun i : Fin (p.side * p.side) =>
      source (p.x + i % p.side) (p.y + i / p.side) - p.prediction[i.val]?.getD 0) =
      along n missing (at' t) / along n (at' t) (at' t) := by
    unfold strength
    rw [square t ht, dot_along (n := n) (by simp [n]) (complete.sizes t ht)]
    congr 1
    show total _ = total _
    congr 1
    refine List.map_congr_left fun i hi => ?_
    have inside := List.mem_range.mp hi
    have size : i < p.prediction.size := by rw [complete.prediction]; exact inside
    show (Array.ofFn _)[i]! * _ = (_ - p.prediction[i]!) * _
    rw [getElem!_pos _ i (by simpa using inside), getElem!_pos p.prediction i size]
    simp [size, at']
  have near := of_decide_eq_true near
  rw [strong, distance_le] at near
  show (along n error (at' t) / along n (at' t) (at' t)) ^ 2 * along n (at' t) (at' t) ≤ _ * dot t.pattern t.pattern
  rw [square t ht, rest t ht]
  generalize along n missing (at' t) = x at *
  generalize along n (at' t) (at' t) = q at *
  generalize precision t.step t.level = most at *
  have : (x - amount t * q) / q = x / q - amount t := by grind
  rw [this]
  refine Rat.mul_le_mul_of_nonneg_right ?_ positive
  show (x / q - t.level * t.step) ^ 2 ≤ _
  have := Rat.mul_nonneg (a := most - (x / q - t.level * t.step)) (b := most + (x / q - t.level * t.step))
    (by grind) (by grind)
  grind

end Kotsubu.Spec
