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

/- ---- Differences and sums ---- -/

theorem distance_le {a b t : Rat} : distance a b ≤ t ↔ a - b ≤ t ∧ b - a ≤ t := by
  unfold distance
  split <;> grind

section
variable {α : Type}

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

end

/- ---- In front of any background ---- -/

/-- How bright one color of a pixel is in front of a background: the pixel adds x, and holds
    back a part of what is behind it. -/
def behind (x a background : Rat) : Rat := x + (1 - a / 255) * background

/-- A sum of two products with numbers up to 255 -/
theorem upper {high background t d : Rat} (h0 : 0 ≤ high) (h1 : high ≤ 255) (g0 : 0 ≤ background) (g1 : background ≤ 255)
    (d0 : 0 ≤ d) (low : -d - 1 / 2 ≤ t) (up : t ≤ d + 1 / 2) :
    high * (t + d) - t * background ≤ 255 * (2 * d + 1 / 2) := by
  rcases (Rat.le_total : 0 ≤ t ∨ t ≤ 0) with positive | negative
  · have a := Rat.mul_nonneg (a := 255 - high) (b := t + d) (by grind) (by grind)
    have b := Rat.mul_nonneg positive g0
    grind
  · rcases (Rat.le_total : 0 ≤ t + d ∨ t + d ≤ 0) with more | less
    · have a := Rat.mul_nonneg (a := 255 - high) (b := t + d) (by grind) more
      have b := Rat.mul_nonneg (a := -t) (b := 255 - background) (by grind) (by grind)
      grind
    · have a := Rat.mul_nonneg (a := high) (b := -(t + d)) h0 (by grind)
      have b := Rat.mul_nonneg (a := -t) (b := 255 - background) (by grind) (by grind)
      grind

theorem channel_near {x a v b e d low high background : Rat} 
    (off : 0 ≤ e ∧ 0 ≤ d) (alpha : a - d - 1 / 2 ≤ b ∧ b ≤ a + d + 1 / 2) (level : 0 ≤ b ∧ b ≤ 255)
    (low0 : 0 ≤ low) (low1 : low ≤ 255) (low2 : 255 * (x - e) ≤ low * (a + d))
    (high0 : 0 ≤ high) (high1 : high ≤ 255) (high2 : high * (a - d) ≤ 255 * (x + e))
    (color : low - 1 / 2 ≤ v ∧ v ≤ high + 1 / 2) (inside : 0 ≤ background ∧ background ≤ 255) :
    distance (behind (v * b / 255) b background) (behind x a background) ≤ 1 + e + 2 * d := by
  rw [distance_le]
  unfold behind
  have up := upper high0 high1 inside.1 inside.2 off.2 (t := b - a) (by grind) (by grind)
  have down := upper low0 low1 inside.1 inside.2 off.2 (t := a - b) (by grind) (by grind)
  have a1 := Rat.mul_nonneg (a := high + 1 / 2 - v) (b := b) (by grind) level.1
  have a2 := Rat.mul_nonneg (a := v - low + 1 / 2) (b := b) (by grind) level.1
  constructor <;> grind

theorem level_inside (v : UInt8) : (0 : Rat) ≤ v.toNat ∧ (v.toNat : Rat) ≤ 255 :=
  ⟨Rat.natCast_nonneg, Rat.natCast_le_natCast.mpr (Nat.le_of_lt_succ v.toNat_lt)⟩

theorem level_below {v : UInt8} (less : v ≠ 255) : (v.toNat : Rat) ≤ 254 := by
  have : v.toNat ≠ 255 := fun same => less (UInt8.toNat_inj.mp same)
  have := v.toNat_lt
  exact_mod_cast (by omega : v.toNat ≤ 254)

theorem level_above {v : UInt8} (some : v ≠ 0) : (1 : Rat) ≤ v.toNat := by
  have : v.toNat ≠ 0 := fun same => some (UInt8.toNat_inj.mp same)
  exact_mod_cast (by omega : 1 ≤ v.toNat)

/-- The same for a color of `Color.stands`, which it says about three of them. -/
theorem stands_channel {x a e d background : Rat} {v b : UInt8} (light : 0 ≤ x ∧ x ≤ a ∧ a ≤ 255) (off : 0 ≤ e ∧ 0 ≤ d)
    (alpha : a - d - 1 / 2 ≤ b.toNat ∧ (b.toNat : Rat) ≤ a + d + 1 / 2)
    (color : b = 0 ∨ ((v = 255 ∨ 255 * (x - e) / (v.toNat + 1 / 2) ≤ a + d) ∧
      (v = 0 ∨ a - d ≤ 255 * (x + e) / (v.toNat - 1 / 2))))
    (inside : 0 ≤ background ∧ background ≤ 255) :
    distance (behind (v.toNat * b.toNat / 255) b.toNat background) (behind x a background) ≤ 1 + e + 2 * d := by
  have level := level_inside b
  rcases color with none | ⟨least, most⟩
  · subst none
    have zero : ((0 : UInt8).toNat : Rat) = 0 := rfl
    rw [zero] at alpha ⊢
    rw [distance_le]
    unfold behind
    have a1 := Rat.mul_nonneg (a := a) (b := background) (by grind) inside.1
    have a2 := Rat.mul_nonneg (a := a) (b := 255 - background) (by grind) (by grind)
    constructor <;> grind
  · have value := level_inside v
    -- The levels up to 255 and down to 0 for which this one is the nearest.
    have low : ∃ low : Rat, 0 ≤ low ∧ low ≤ 255 ∧ 255 * (x - e) ≤ low * (a + d) ∧ low - 1 / 2 ≤ v.toNat := by
      by_cases white : v = 255
      · subst white
        exact ⟨255, by grind, by grind, by grind, by show (255 : Rat) - 1 / 2 ≤ 255; grind⟩
      · have less := level_below white
        have positive : (0 : Rat) < v.toNat + 1 / 2 := by grind
        have := Rat.mul_le_mul_of_nonneg_right (least.resolve_left white) (Rat.le_of_lt positive)
        rw [Rat.div_mul_cancel (by grind)] at this
        exact ⟨v.toNat + 1 / 2, by grind, by grind, by grind, by grind⟩
    have high : ∃ high : Rat, 0 ≤ high ∧ high ≤ 255 ∧ high * (a - d) ≤ 255 * (x + e) ∧ v.toNat ≤ high + 1 / 2 := by
      by_cases black : v = 0
      · subst black
        exact ⟨0, by grind, by grind, by grind, by show (0 : Rat) ≤ 0 + 1 / 2; grind⟩
      · have more := level_above black
        have positive : (0 : Rat) < v.toNat - 1 / 2 := by grind
        have := Rat.mul_le_mul_of_nonneg_right (most.resolve_left black) (Rat.le_of_lt positive)
        rw [Rat.div_mul_cancel (by grind)] at this
        exact ⟨v.toNat - 1 / 2, by grind, by grind, by grind, by grind⟩
    obtain ⟨low, low0, low1, low2, low3⟩ := low
    obtain ⟨high, high0, high1, high2, high3⟩ := high
    exact channel_near off alpha level low0 low1 low2 high0 high1 high2 ⟨low3, high3⟩ inside

/-- **A pixel that stands for a light looks like it in front of every background**, up to one
    level and what `off` allows. -/
theorem Color.stands_near {c : Color} {p off : Light} (sound : p.sound = true)
    (positive : 0 ≤ off.r ∧ 0 ≤ off.g ∧ 0 ≤ off.b ∧ 0 ≤ off.a) (right : c.stands p off = true) {r g b : Rat}
    (hr : 0 ≤ r ∧ r ≤ 255) (hg : 0 ≤ g ∧ g ≤ 255) (hb : 0 ≤ b ∧ b ≤ 255) :
    let u := c.light.over (.solid r g b)
    let v := p.over (.solid r g b)
    distance u.r v.r ≤ 1 + off.r + 2 * off.a ∧ distance u.g v.g ≤ 1 + off.g + 2 * off.a ∧
      distance u.b v.b ≤ 1 + off.b + 2 * off.a := by
  simp only [Light.sound, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at sound
  obtain ⟨⟨a0, a1⟩, ⟨r0, r1⟩, ⟨g0, g1⟩, b0, b1⟩ := sound
  have level := level_inside c.a
  simp only [Color.stands] at right
  split at right
  · rename_i none
    have right := of_decide_eq_true right
    have zero : (c.a.toNat : Rat) = 0 := by rw [none]; rfl
    have alpha : p.a - off.a - 1 / 2 ≤ c.a.toNat ∧ (c.a.toNat : Rat) ≤ p.a + off.a + 1 / 2 := by constructor <;> grind
    exact ⟨stands_channel ⟨r0, r1, a1⟩ ⟨positive.1, positive.2.2.2⟩ alpha (.inl none) hr,
      stands_channel ⟨g0, g1, a1⟩ ⟨positive.2.1, positive.2.2.2⟩ alpha (.inl none) hg,
      stands_channel ⟨b0, b1, a1⟩ ⟨positive.2.2.1, positive.2.2.2⟩ alpha (.inl none) hb⟩
  · have limits {low high : Rat} (hl : low ∈ _) (hh : high ∈ _) := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp right low hl) high hh)
    have alpha : p.a - off.a - 1 / 2 ≤ c.a.toNat ∧ (c.a.toNat : Rat) ≤ p.a + off.a + 1 / 2 := by
      have most := limits (low := p.a - off.a) (high := if c.a = 255 then p.a + off.a else c.a.toNat + 1 / 2) (by simp) (by simp)
      have least := limits (low := c.a.toNat - 1 / 2) (high := p.a + off.a) (by simp) (by simp)
      refine ⟨?_, by grind⟩
      split at most
      · rename_i full
        have : (c.a.toNat : Rat) = 255 := by rw [full]; rfl
        grind
      · grind
    have color {v : UInt8} {x e : Rat} (mem : (v, x, e) ∈ [(c.r, p.r, off.r), (c.g, p.g, off.g), (c.b, p.b, off.b)]) :
        (v = 255 ∨ 255 * (x - e) / (v.toNat + 1 / 2) ≤ p.a + off.a) ∧ (v = 0 ∨ p.a - off.a ≤ 255 * (x + e) / (v.toNat - 1 / 2)) := by
      have least := limits (low := if v = 255 then 0 else 255 * (x - e) / (v.toNat + 1 / 2)) (high := p.a + off.a)
        (List.mem_append_right _ (List.mem_map.mpr ⟨_, mem, rfl⟩)) (by simp)
      have most := limits (low := p.a - off.a) (high := if v = 0 then p.a + off.a else 255 * (x + e) / (v.toNat - 1 / 2))
        (by simp) (List.mem_append_right _ (List.mem_map.mpr ⟨_, mem, rfl⟩))
      constructor
      · by_cases white : v = 255
        · exact .inl white
        · rw [ite_eq_right white] at least
          exact .inr least
      · by_cases black : v = 0
        · exact .inl black
        · rw [ite_eq_right black] at most
          exact .inr most
    exact ⟨stands_channel ⟨r0, r1, a1⟩ ⟨positive.1, positive.2.2.2⟩ alpha (.inr (color (by simp))) hr,
      stands_channel ⟨g0, g1, a1⟩ ⟨positive.2.1, positive.2.2.2⟩ alpha (.inr (color (by simp))) hg,
      stands_channel ⟨b0, b1, a1⟩ ⟨positive.2.2.1, positive.2.2.2⟩ alpha (.inr (color (by simp))) hb⟩

/- ---- Smaller pictures ---- -/

/-- The sum of the first m values -/
def upto (f : Nat → Rat) (m : Nat) : Rat := total ((List.range m).map f)

theorem upto_succ (f : Nat → Rat) (m : Nat) : upto f (m + 1) = upto f m + f m := by
  unfold upto
  rw [List.range_succ, List.map_append, total_append, List.map_cons, List.map_nil, total_cons, total_nil, Rat.add_zero]

/-- `sums` has them for each m from 1 on. -/
theorem sums_range (f : Nat → Rat) (n : Nat) : sums ((List.range n).map f) = (List.range n).map fun m => upto f (m + 1) := by
  have go (l : List Rat) : ∀ s, sums.go s l = (List.range l.length).map fun m => s + total (l.take (m + 1)) := by
    induction l with
    | nil => intro s; rfl
    | cons a l ih =>
      intro s
      rw [sums.go, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp [total_cons, total_nil, Rat.add_zero]
      · refine List.map_congr_left fun m _ => ?_
        simp only [Function.comp_apply, List.take_succ_cons, total_cons]
        grind
  unfold sums
  rw [go, List.length_map, List.length_range]
  refine List.map_congr_left fun m inside => ?_
  have := List.mem_range.mp inside
  rw [Rat.zero_add, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
  rfl

/-- Abel's summation: if values are multiplied with the steps of a sum, it's enough to know
    the steps of the values, and the sum in between. -/
theorem abel (v p : Nat → Rat) (n : Nat) :
    upto (fun j => v j * (p (j + 1) - p j)) (n + 1) =
      v n * p (n + 1) - v 0 * p 0 - upto (fun j => p (j + 1) * (v (j + 1) - v j)) n := by
  induction n with
  | zero => rw [upto_succ]; simp [upto, total_nil]; grind
  | succ n ih => rw [upto_succ, ih, upto_succ]; grind

/-- How much a row of values goes up and down -/
def variation (v : Nat → Rat) (n : Nat) : Rat := upto (fun j => distance (v (j + 1)) (v j)) (n - 1)

theorem upto_bounded {f g : Nat → Rat} {n : Nat} (h : ∀ j, j < n → distance (f j) 0 ≤ g j) : distance (upto f n) 0 ≤ upto g n := by
  induction n with
  | zero => simp only [upto, List.range_zero, List.map_nil, total_nil, distance]; grind
  | succ n ih =>
    have a := ih fun j hj => h j (by omega)
    have b := h n (by omega)
    rw [distance_le] at *
    rw [upto_succ, upto_succ]
    constructor <;> grind

theorem distance_mul {a b c : Rat} (h : distance a 0 ≤ c) : distance (a * b) 0 ≤ c * distance b 0 := by
  rw [distance_le] at *
  unfold distance
  split
  · have x := Rat.mul_nonneg (a := c - a) (b := -b) (by grind) (by grind)
    have y := Rat.mul_nonneg (a := c + a) (b := -b) (by grind) (by grind)
    constructor <;> grind
  · have x := Rat.mul_nonneg (a := c - a) (b := b) (by grind) (by grind)
    have y := Rat.mul_nonneg (a := c + a) (b := b) (by grind) (by grind)
    constructor <;> grind

/-- If two sums of weights are always close to each other, and the same in the end, then so
    are the sums of weighted values. -/
theorem weighted_close {v a b : Nat → Rat} {n : Nat} {most : Rat} (close : ∀ m, m < n → distance (upto a (m + 1)) (upto b (m + 1)) ≤ most)
    (same : upto a n = upto b n) :
    distance (upto (fun j => v j * a j) n) (upto (fun j => v j * b j) n) ≤ most * variation v n := by
  let p (m : Nat) : Rat := upto a m - upto b m
  have steps (m : Nat) : upto (fun j => v j * a j) m - upto (fun j => v j * b j) m = upto (fun j => v j * (p (j + 1) - p j)) m := by
    induction m with
    | zero => simp only [upto, List.range_zero, List.map_nil, total_nil]; grind
    | succ m ih =>
      rw [upto_succ, upto_succ, upto_succ, ← ih]
      show _ = _ + v m * (upto a (m + 1) - upto b (m + 1) - (upto a m - upto b m))
      rw [upto_succ, upto_succ]
      grind
  have zero : distance (upto (fun j => v j * (p (j + 1) - p j)) n) 0 ≤ most * variation v n := by
    cases n with
    | zero => simp [upto, total_nil, distance, variation]; grind
    | succ n =>
      rw [abel]
      have last : p (n + 1) = 0 := by show upto a (n + 1) - upto b (n + 1) = 0; grind
      have first : p 0 = 0 := by show upto a 0 - upto b 0 = 0; simp only [upto, List.range_zero, List.map_nil, total_nil]; grind
      have parts := upto_bounded (f := fun j => p (j + 1) * (v (j + 1) - v j)) (g := fun j => most * distance (v (j + 1)) (v j)) (n := n)
        fun j hj => by
          have near : distance (p (j + 1)) 0 ≤ most := by
            have := close j (by omega)
            rw [distance_le] at this ⊢
            show upto a (j + 1) - upto b (j + 1) - 0 ≤ most ∧ 0 - (upto a (j + 1) - upto b (j + 1)) ≤ most
            grind
          have := distance_mul (b := v (j + 1) - v j) near
          have same : distance (v (j + 1) - v j) 0 = distance (v (j + 1)) (v j) := by unfold distance; split <;> split <;> grind
          rwa [same] at this
      have : upto (fun j => most * distance (v (j + 1)) (v j)) n = most * variation v (n + 1) := total_mul ..
      rw [this] at parts
      rw [last, first]
      rw [distance_le] at parts ⊢
      grind
  rw [← steps n] at zero
  rw [distance_le] at zero ⊢
  grind

theorem sum_cast (l : List Int) : (l.sum : Rat) = total (l.map fun n : Int => (n : Rat)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.sum_cons, List.map_cons, total_cons, ← ih]; simp

/-- All weights together are their sum. -/
theorem Weights.at_sum (w : Weights) {n : Nat} (inside : w.first + w.values.length ≤ n) : upto (fun j => (w.at j : Rat)) n = w.sum := by
  have before (m : Nat) (h : m ≤ w.first) : upto (fun j => (w.at j : Rat)) m = 0 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [upto_succ, ih (by omega)]
      simp [Weights.at, show m < w.first by omega, Rat.add_zero]
  have rest (m : Nat) : upto (fun j => (w.at j : Rat)) (w.first + m) = total ((w.values.take m).map fun n : Int => (n : Rat)) := by
    induction m with
    | zero => rw [before _ (by omega)]; rfl
    | succ m ih =>
      rw [← Nat.add_assoc, upto_succ, ih]
      simp only [Weights.at, show ¬w.first + m < w.first by omega, ite_false, Nat.add_sub_cancel_left]
      by_cases some : m < w.values.length
      · rw [List.take_add_one, List.map_append, total_append]
        simp [some, List.getD, total_cons, total_nil, Rat.add_zero]
      · rw [List.take_of_length_le (show w.values.length ≤ m + 1 by omega), List.take_of_length_le (show w.values.length ≤ m by omega)]
        simp [List.getD, some, Rat.add_zero]
  have := rest (n - w.first)
  rw [show w.first + (n - w.first) = n by omega, List.take_of_length_le (by omega)] at this
  rw [this]
  exact (sum_cast _).symm

theorem upto_add (f g : Nat → Rat) (m : Nat) : upto (fun j => f j + g j) m = upto f m + upto g m := total_add ..

theorem upto_mul (c : Rat) (f : Nat → Rat) (m : Nat) : upto (fun j => c * f j) m = c * upto f m := total_mul ..

theorem upto_positive {f : Nat → Rat} {m : Nat} (h : ∀ j, j < m → 0 ≤ f j) : 0 ≤ upto f m := by
  induction m with
  | zero => simp only [upto, List.range_zero, List.map_nil, total_nil]; grind
  | succ m ih =>
    have := ih fun j hj => h j (by omega)
    have := h m (by omega)
    rw [upto_succ]
    grind

theorem upto_div (f : Nat → Rat) (c : Rat) (m : Nat) : upto (fun j => f j / c) m = upto f m / c := by
  induction m with
  | zero => simp only [upto, List.range_zero, List.map_nil, total_nil]; grind
  | succ m ih => rw [upto_succ, upto_succ, ih]; grind

/-- **How far a Lanczos mean with whole weights can be from the one with the exact kernel**, for
    the samples of a row or a column: about half of what the samples go up and down, divided by
    the sum of all weights. Flat areas have no error at all. -/
theorem Weights.lanczos_close {w : Weights} {a : Axis} {i least : Nat} (right : w.right .lanczos a i least = true) (some : 1 ≤ least)
    (shares : 0 < upto (Kernel.lanczos.share a i) a.count) (v : Nat → Rat) :
    distance (upto (fun j => v j * w.at j) a.count / w.sum)
      (upto (fun j => v j * Kernel.lanczos.share a i j) a.count / upto (Kernel.lanczos.share a i) a.count) ≤
      0.501 / w.sum * variation v a.count := by
  simp only [Weights.right, Bool.and_eq_true, decide_eq_true_eq] at right
  obtain ⟨⟨least, inside⟩, near⟩ := right
  let k := Kernel.lanczos
  have positive : 0 < (w.sum : Rat) := by
    have : (0 : Int) < w.sum := by omega
    exact_mod_cast this
  have zero : (w.sum : Rat) ≠ 0 := by grind
  have none : upto (k.share a i) a.count ≠ 0 := by grind
  have whole := w.at_sum inside
  have parts := upto_div
  have close := weighted_close (v := v) (a := fun j => (w.at j : Rat) / w.sum) (b := fun j => k.share a i j / upto (k.share a i) a.count)
    (n := a.count) (most := 0.501 / w.sum) (fun m hm => by
      rw [parts, parts]
      have rule : distance (upto (fun j => (w.at j : Rat)) (m + 1))
          (w.sum * upto (k.share a i) (m + 1) / upto (k.share a i) a.count) ≤ 0.501 := by
        have := List.all_eq_true.mp near (upto (fun j => (w.at j : Rat)) (m + 1), upto (k.share a i) (m + 1)) (by
          rw [sums_range, sums_range, List.zip_map']
          exact List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)
        exact of_decide_eq_true this
      rw [distance_le] at rule ⊢
      constructor
      · refine Rat.le_of_mul_le_mul_right ?_ positive
        grind
      · refine Rat.le_of_mul_le_mul_right ?_ positive
        grind)
    (by rw [parts, parts, whole]; grind)
  have pull (f : Nat → Rat) (c : Rat) : upto (fun j => v j * (f j / c)) a.count = upto (fun j => v j * f j) a.count / c := by
    rw [← parts]
    congr 1
    funext j
    grind
  rwa [pull, pull] at close

/-- All weights of an average belong to one positive number. -/
theorem inProportion_unit {shares weights : List Rat} (right : inProportion shares weights = true) :
    ∃ unit : Rat, 0 < unit ∧ ∀ s w, (s, w) ∈ shares.zip weights →
      (s = 0 → w = 0) ∧ (s ≠ 0 → (w - 1 / 2) / s < unit ∧ unit < (w + 1 / 2) / s) := by
  unfold inProportion at right
  simp only [Bool.and_eq_true] at right
  obtain ⟨⟨_, zero⟩, limits⟩ := right
  split at limits
  · rename_i low high hlow hhigh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at limits
    obtain ⟨less, positive⟩ := limits
    refine ⟨if low < 0 then high / 2 else (low + high) / 2, by split <;> grind, fun s w mem => ⟨fun none => ?_, fun some => ?_⟩⟩
    · have := List.all_eq_true.mp zero (s, w) mem
      simpa [none] using this
    · have used : (s, w) ∈ (shares.zip weights).filter fun (share, _) => share ≠ 0 :=
        List.mem_filter.mpr ⟨mem, by simpa using some⟩
      have a := (List.max?_eq_some_iff.mp hlow).2 ((w - 1 / 2) / s) (List.mem_map.mpr ⟨(s, w), used, rfl⟩)
      have b := (List.min?_eq_some_iff.mp hhigh).2 ((w + 1 / 2) / s) (List.mem_map.mpr ⟨(s, w), used, rfl⟩)
      constructor <;> grind
  · exact absurd limits (by decide)

/-- Is there a border at x between two parts of sample j? -/
def border (x : Rat) (j : Nat) : Rat := if j ≤ x ∧ x < j + 1 then 1 else 0

theorem border_once (x : Rat) (n : Nat) : upto (border x) n ≤ 1 := by
  have : upto (border x) n ≤ if x < n then 1 else 0 := by
    induction n with
    | zero => simp only [upto, List.range_zero, List.map_nil, total_nil]; split <;> grind
    | succ n ih =>
      rw [upto_succ]
      have : ((n + 1 : Nat) : Rat) = n + 1 := by simp
      rw [this]
      generalize upto (border x) n = sum at *
      unfold border
      split at ih <;> split <;> split <;> grind
  split at this <;> grind

/-- An average covers a sample completely, or not at all, or it begins or ends in it. -/
theorem average_share (a : Axis) (i j : Nat) :
    let s := Kernel.average.share a i j
    0 ≤ s ∧ s ≤ 1 ∧ (s = 0 ∨ s = 1 ∨ 1 ≤ border (a.first + i * a.step) j + border (a.first + i * a.step + a.step) j) := by
  simp only [Kernel.share, border]
  grind

/-- **How far an average with whole weights can be from the exact one**: at most 4 levels if the
    weights only have a sum of 128, and black meets white. Only the two samples at the ends of a
    pixel can count too much, or too little. Flat areas have no error at all. -/
theorem Weights.average_close {w : Weights} {a : Axis} {i least : Nat} (right : w.right .average a i least = true) (some : 1 ≤ least)
    (single : a.block = 1)
    (shares : 0 < upto (Kernel.average.share a i) a.samples) {v : Nat → Rat} {low high : Rat}
    (values : ∀ j, j < a.samples → low ≤ v j ∧ v j ≤ high) :
    distance (upto (fun j => v j * w.at j) a.samples / w.sum)
      (upto (fun j => v j * Kernel.average.share a i j) a.samples / upto (Kernel.average.share a i) a.samples) ≤
      2 * (high - low) / w.sum := by
  have all : a.count = a.samples := by simp [Axis.count, blocksFor, single]
  simp only [Weights.right, all, Bool.and_eq_true, decide_eq_true_eq] at right
  obtain ⟨⟨least, inside⟩, near, _⟩ := right
  have positive : 0 < (w.sum : Rat) := by
    have : (0 : Int) < w.sum := by omega
    exact_mod_cast this
  have sum := w.at_sum inside
  have share := average_share a i
  generalize Kernel.average.share a i = s at *
  generalize a.samples = n at *
  generalize a.first + i * a.step = left at *
  let ends (j : Nat) : Rat := border left j + border (left + a.step) j
  have share (j : Nat) : 0 ≤ s j ∧ s j ≤ 1 ∧ (s j = 0 ∨ s j = 1 ∨ 1 ≤ ends j) := share j
  have ends0 (j : Nat) : 0 ≤ ends j := by simp only [ends, border]; grind
  -- The whole weights are close to one number times the shares.
  obtain ⟨unit, _, units⟩ := inProportion_unit near
  have units (j : Nat) (hj : j < n) :
      (s j = 0 → (w.at j : Rat) = 0) ∧ (s j ≠ 0 → w.at j - 1 / 2 < unit * s j ∧ unit * s j < w.at j + 1 / 2) := by
    have := units (s j) (w.at j) (by
      rw [List.zip_map']
      exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    refine ⟨this.1, fun some => ?_⟩
    have pos : 0 < s j := by have := (share j).1; grind
    obtain ⟨lower, upper⟩ := this.2 some
    have lower := Rat.mul_lt_mul_of_pos_right lower pos
    have upper := Rat.mul_lt_mul_of_pos_right upper pos
    rw [Rat.div_mul_cancel some] at lower upper
    exact ⟨lower, upper⟩
  -- If a sample counts completely, all such samples have its weight.
  have errors : ∃ c : Rat, ∀ j, j < n → distance (w.at j - c * s j) 0 ≤ ends j := by
    by_cases whole : ∃ j, j < n ∧ s j = 1
    · obtain ⟨k, hk, one⟩ := whole
      refine ⟨w.at k, fun j hj => ?_⟩
      have near := (units k hk).2 (by grind)
      rw [one, Rat.mul_one] at near
      obtain ⟨zero, some⟩ := units j hj
      have := ends0 j
      rw [distance_le]
      rcases (share j).2.2 with none | all | border
      · rw [none, zero none]
        constructor <;> grind
      · have := some (by grind)
        rw [all, Rat.mul_one] at this
        have same : w.at j = w.at k := by
          have less : ((w.at j : Int) : Rat) < ((w.at k + 1 : Int) : Rat) := by rw [Rat.intCast_add]; grind
          have more : ((w.at k : Int) : Rat) < ((w.at j + 1 : Int) : Rat) := by rw [Rat.intCast_add]; grind
          have less := Rat.intCast_lt_intCast.mp less
          have more := Rat.intCast_lt_intCast.mp more
          omega
        rw [all, same]
        constructor <;> grind
      · by_cases none : s j = 0
        · rw [none, zero none]
          constructor <;> grind
        · have := some none
          have a := Rat.mul_nonneg (a := unit - w.at k + 1 / 2) (b := s j) (by grind) (share j).1
          have b := Rat.mul_nonneg (a := w.at k - unit + 1 / 2) (b := s j) (by grind) (share j).1
          have := (share j).2.1
          constructor <;> grind
    · refine ⟨unit, fun j hj => ?_⟩
      obtain ⟨zero, some⟩ := units j hj
      have := ends0 j
      rw [distance_le]
      by_cases none : s j = 0
      · rw [none, zero none]
        constructor <;> grind
      · have := some none
        rcases (share j).2.2 with zero | all | border
        · exact absurd zero none
        · exact absurd ⟨j, hj, all⟩ whole
        · constructor <;> grind
  obtain ⟨c, errors⟩ := errors
  -- Whatever all samples have in common makes no difference, so only their distance to the mean counts.
  have some : 0 < n := by
    cases n with
    | zero => simp only [upto, List.range_zero, List.map_nil, total_nil] at shares; grind
    | succ n => omega
  have wide : 0 ≤ high - low := by have := values 0 some; grind
  let mean := upto (fun j => v j * s j) n / upto s n
  have exact' : upto (fun j => v j * s j) n = mean * upto s n := (Rat.div_mul_cancel (by grind)).symm
  have between : low ≤ mean ∧ mean ≤ high := by
    have a := upto_positive (f := fun j => v j * s j + (-low) * s j) (m := n) fun j hj => by
      have := Rat.mul_nonneg (a := v j - low) (b := s j) (by have := values j hj; grind) (share j).1
      grind
    have b := upto_positive (f := fun j => high * s j + (-1) * (v j * s j)) (m := n) fun j hj => by
      have := Rat.mul_nonneg (a := high - v j) (b := s j) (by have := values j hj; grind) (share j).1
      grind
    rw [upto_add, upto_mul, exact'] at a
    rw [upto_add, upto_mul, upto_mul, exact'] at b
    constructor
    · refine Rat.le_of_mul_le_mul_right ?_ shares
      grind
    · refine Rat.le_of_mul_le_mul_right ?_ shares
      grind
  have parts : upto (fun j => (w.at j - c * s j) * (v j - mean)) n = upto (fun j => v j * w.at j) n - mean * w.sum := by
    have : (fun j => (w.at j - c * s j) * (v j - mean)) =
        fun j => v j * w.at j + ((-mean) * w.at j + ((-c) * (v j * s j) + (c * mean) * s j)) := by funext j; grind
    rw [this, upto_add, upto_add, upto_add, upto_mul, upto_mul, upto_mul, sum, exact']
    grind
  have most : distance (upto (fun j => (w.at j - c * s j) * (v j - mean)) n) 0 ≤ 2 * (high - low) := by
    have := upto_bounded (f := fun j => (w.at j - c * s j) * (v j - mean)) (g := fun j => (high - low) * ends j) (n := n)
      fun j hj => by
        have a := distance_mul (b := v j - mean) (errors j hj)
        have b : distance (v j - mean) 0 ≤ high - low := by
          have := values j hj
          rw [distance_le]
          constructor <;> grind
        have := Rat.mul_nonneg (a := high - low - distance (v j - mean) 0) (b := ends j) (by grind) (ends0 j)
        grind
    rw [upto_mul] at this
    have two : upto ends n ≤ 2 := by
      have first := border_once left n
      have last := border_once (left + a.step) n
      show upto (fun j => border left j + border (left + a.step) j) n ≤ 2
      rw [upto_add]
      grind
    have := Rat.mul_nonneg (a := high - low) (b := 2 - upto ends n) wide (by grind)
    grind
  rw [parts] at most
  show distance (_ / _) mean ≤ _
  rw [distance_le] at most ⊢
  constructor
  · refine Rat.le_of_mul_le_mul_right ?_ positive
    grind
  · refine Rat.le_of_mul_le_mul_right ?_ positive
    grind

/- ---- Losses ---- -/

section
variable {α β : Type}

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

/-- The largest distance from the exact strength -/
def Precision.most (precision : Precision) (t : Term) : Rat :=
  if precision.below t ≤ precision.above t then precision.above t else precision.below t

theorem Precision.allows_most {precision : Precision} {t : Term} {apart : Rat} (right : precision.allows t apart = true) :
    -precision.most t ≤ apart ∧ apart ≤ precision.most t := by
  unfold Precision.allows at right
  unfold Precision.most
  generalize precision.below t = below at *
  generalize precision.above t = above at *
  split at right <;> try split at right
  all_goals
    simp only [Bool.and_eq_true, decide_eq_true_eq] at right
    split <;> constructor <;> grind

/-- **What right levels mean for the samples.** The sum of the squared errors of
    a square is at most this: for each pattern, the largest error of its
    strength, squared, times the sum of the squares of the pattern itself. This sum is about 1 / 4
    for the small patterns of WebP, and 1 for those of JPEG. -/
theorem Piece.loss_le {p : Piece} {precision : Precision} {source : Nat → Nat → Rat} (complete : p.Complete)
    (right : p.right precision source = true) :
    p.loss source ≤ total (p.terms.map fun t =>
      precision.most t ^ 2 * dot t.pattern t.pattern) := by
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
  rw [strong] at near
  have near := Precision.allows_most near
  show (along n error (at' t) / along n (at' t) (at' t)) ^ 2 * along n (at' t) (at' t) ≤ _ * dot t.pattern t.pattern
  rw [square t ht, rest t ht]
  generalize along n missing (at' t) = x at *
  generalize along n (at' t) (at' t) = q at *
  generalize precision.most t = most at *
  have : (x - amount t * q) / q = x / q - amount t := by grind
  rw [this]
  refine Rat.mul_le_mul_of_nonneg_right ?_ positive
  show (x / q - t.level * t.step) ^ 2 ≤ _
  have := Rat.mul_nonneg (a := most - (x / q - t.level * t.step)) (b := most + (x / q - t.level * t.step))
    (by grind) (by grind)
  grind

end Kotsubu.Spec
