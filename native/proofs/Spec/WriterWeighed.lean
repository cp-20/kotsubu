import Spec.WriterMade

/-! # The values that the simple way counts

`CountRows.run` is the C function count_rows() in native/vp8l.c. Whatever length the code of each value gets, the sum of
the counts times these lengths is the sum of the lengths for all pixels, in the order in which they are written. So nobody
has to count the same values again. -/

namespace Kotsubu.Spec.Writer.Followed

theorem sumTo_plus (f g : Nat → Nat) (n : Nat) : sumTo (fun j => f j + g j) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo, ih]; omega

theorem sumTo_less {f g : Nat → Nat} {n : Nat} (h : ∀ j < n, f j ≤ g j) : sumTo f n ≤ sumTo g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => have := ih fun j hj => h j (by omega); have := h n (by omega); simp only [sumTo]; omega

theorem sumTo_times (k : Nat) (n : Nat) : sumTo (fun _ => k) n = n * k := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih => simp only [sumTo, ih, Nat.succ_mul]

/-- One more use of value k -/
theorem sumTo_more {u l : Nat → Nat} {k n : Nat} (h : k < n) (fits : u k + 1 < 2 ^ 32) :
    sumTo (fun v => (if v = k then (u k + 1) % 2 ^ 32 else u v) * l v) n = sumTo (fun v => u v * l v) n + l k := by
  have all : ∀ m, sumTo (fun v => (if v = k then (u k + 1) % 2 ^ 32 else u v) * l v) m = sumTo (fun v => u v * l v) m + if k < m then l k else 0 := by
    intro m
    induction m with
    | zero => simp [sumTo]
    | succ m ih =>
      simp only [sumTo, ih]
      by_cases e : m = k
      · subst e
        have small : (u m + 1) % 2 ^ 32 = u m + 1 := Nat.mod_eq_of_lt fits
        simp only [small, Nat.lt_irrefl, Nat.lt_succ_self, ite_true, ite_false, Nat.succ_mul]; omega
      · by_cases l' : k < m
        · simp only [e, l', show k < m + 1 by omega, ite_true, ite_false]; omega
        · simp only [e, l', show ¬ k < m + 1 by omega, ite_false]; omega
  rw [all n]; simp only [h, ite_true]

/-- The bits for a pixel, if `long c v` is the length of the code for value v of channel c -/
def bitsOf (long : Nat → Nat → Nat) (r : Nat) : Nat :=
  long 0 (r >>> 8 &&& 255) + long 1 (r >>> 16 &&& 255) + long 2 (r >>> 0 &&& 255) + long 3 (r >>> 24 &&& 255)

/-- What is left of pixel x in the row that begins at `at'` -/
def restOf (pixels : Nat → Nat) (stride at' x : Nat) : Nat :=
  lessNear (((⟨pixels, 0⟩ : View).move ((at' : Nat) : Int)).move (x : Int)) (stride : Int) (x : Int) ((decide (at' > 0)).toNat : Int)

/-- The bits for a row up to pixel w -/
def rowBits (long : Nat → Nat → Nat) (pixels : Nat → Nat) (stride at' w : Nat) : Nat := sumTo (fun x => bitsOf long (restOf pixels stride at' x)) w

/-- The bits for these rows -/
def allBits (long : Nat → Nat → Nat) (pixels : Nat → Nat) (stride w rows : Nat) : Nat := sumTo (fun r => rowBits long pixels stride (r * stride) w) rows

/-- The bits for as many values as were counted -/
def weight (long uses : Nat → Nat → Nat) : Nat :=
  sumTo (fun v => uses 0 v * long 0 v) 256 + sumTo (fun v => uses 1 v * long 1 v) 256 + sumTo (fun v => uses 2 v * long 2 v) 256 + sumTo (fun v => uses 3 v * long 3 v) 256

def ones : Nat → Nat → Nat := fun _ _ => 1

theorem allBits_most {long : Nat → Nat → Nat} {most : Nat} (h : ∀ c < 4, ∀ v < 256, long c v ≤ most) (pixels : Nat → Nat) (stride w rows : Nat) :
    allBits long pixels stride w rows ≤ rows * (w * (4 * most)) := by
  have byte : ∀ r, r &&& 255 < 256 := fun r => Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have one : ∀ r, bitsOf long r ≤ 4 * most := by
    intro r
    have h0 := h 0 (by omega) _ (byte (r >>> 8))
    have h1 := h 1 (by omega) _ (byte (r >>> 16))
    have h2 := h 2 (by omega) _ (byte (r >>> 0))
    have h3 := h 3 (by omega) _ (byte (r >>> 24))
    simp only [bitsOf]; omega
  have row : ∀ at', rowBits long pixels stride at' w ≤ w * (4 * most) := fun at' => by
    rw [← sumTo_times]; exact sumTo_less fun _ _ => one _
  rw [← sumTo_times]
  exact sumTo_less fun _ _ => row _

namespace CountRow

theorem shift0 : (((channelShift[0]! : Nat) : Int).toNat) = 8 := by decide
theorem shift1 : (((channelShift[1]! : Nat) : Int).toNat) = 16 := by decide
theorem shift2 : (((channelShift[2]! : Nat) : Int).toNat) = 0 := by decide
theorem shift3 : (((channelShift[3]! : Nat) : Int).toNat) = 24 := by decide

/-- One more use of value k -/
def more (u : Nat → Nat) (k : Nat) : Nat → Nat := fun v => if v = k then (u k + 1) % 2 ^ 32 else u v

theorem step_uses (fuel : Nat) (s : State) : let r := lessNear (s.row.move s.x) s.stride s.x ((decide (s.«at» > 0)).toNat : Int)
    (step1 fuel s).uses 0 = more (s.uses 0) (r >>> 8 &&& 255) ∧ (step1 fuel s).uses 1 = more (s.uses 1) (r >>> 16 &&& 255) ∧
    (step1 fuel s).uses 2 = more (s.uses 2) (r >>> 0 &&& 255) ∧ (step1 fuel s).uses 3 = more (s.uses 3) (r >>> 24 &&& 255) := by
  intro r
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext v <;> simp only [step1, more, shift0, shift1, shift2, shift3, r] <;> simp

theorem weighed {uses : Nat → Nat → Nat} (c : Nat) {v : Nat} (hc : c < 4) (hv : v < 256) : uses c v ≤ weight ones uses := by
  have h : ∀ d, uses d v ≤ sumTo (fun v => uses d v * ones d v) 256 := fun d => by
    have := sumTo_has (f := fun v => uses d v * ones d v) hv
    simpa only [ones, Nat.mul_one] using this
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [weight]
  rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3) with rfl | rfl | rfl | rfl <;> omega

theorem step_weight {fuel : Nat} {s : State} (room : weight ones s.uses < 2 ^ 32 - 1) (long : Nat → Nat → Nat) :
    weight long (step1 fuel s).uses = weight long s.uses + bitsOf long (lessNear (s.row.move s.x) s.stride s.x ((decide (s.«at» > 0)).toNat : Int)) := by
  obtain ⟨h0, h1, h2, h3⟩ := step_uses fuel s
  generalize lessNear (s.row.move s.x) s.stride s.x ((decide (s.«at» > 0)).toNat : Int) = r at *
  have byte : ∀ r, r &&& 255 < 256 := fun r => Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have fits : ∀ c < 4, ∀ k, s.uses c (k &&& 255) + 1 < 2 ^ 32 := fun c hc k => by have := weighed (uses := s.uses) c hc (byte k); omega
  have a0 := sumTo_more (l := long 0) (byte (r >>> 8)) (fits 0 (by omega) _)
  have a1 := sumTo_more (l := long 1) (byte (r >>> 16)) (fits 1 (by omega) _)
  have a2 := sumTo_more (l := long 2) (byte (r >>> 0)) (fits 2 (by omega) _)
  have a3 := sumTo_more (l := long 3) (byte (r >>> 24)) (fits 3 (by omega) _)
  simp only [weight, bitsOf, h0, h1, h2, h3, more]
  rw [a0, a1, a2, a3]
  omega

/-- What stays the same while the pixels of a row are counted -/
structure Counted (a s : State) (stride at' w x : Nat) : Prop where
  now : s.x = x
  low : x ≤ w
  width : s.w = w
  far : s.stride = stride
  begin : s.«at» = at'
  row : s.row = (⟨a.pixels, 0⟩ : View).move ((at' : Nat) : Int)
  sum : ∀ long, weight long s.uses = weight long a.uses + rowBits long a.pixels stride at' x

theorem counted {a : State} {stride at' w fuel : Nat} (width : a.w = w) (far : a.stride = stride) (begin : a.«at» = at')
    (room : weight ones a.uses + 4 * w < 2 ^ 32 - 1) (enough : w ≤ fuel) :
    ∀ long, weight long (run fuel a).uses = weight long a.uses + rowBits long a.pixels stride at' w := by
  have all := loop_keeps (more := more1) (step := step1 fuel) (fun s => ∃ x, Counted a s stride at' w x) (fun s => ((w : Int) - s.x).toNat) (by
    rintro s ⟨x, c⟩ m
    obtain ⟨now, low, width, far, begin, row, sum⟩ := c
    simp only [more1, decide_eq_true_eq] at m
    have up : (step1 fuel s).x = s.x + 1 := rfl
    have lt : x < w := by omega
    have light : weight ones s.uses < 2 ^ 32 - 1 := by
      have four : rowBits ones a.pixels stride at' x = x * 4 := sumTo_times 4 x
      rw [sum, four]; omega
    refine ⟨⟨x + 1, by rw [up]; omega, lt, width, far, begin, row, fun long => ?_⟩, by rw [up]; omega⟩
    rw [step_weight light, sum, Nat.add_assoc]
    congr 1
    rw [now, far, begin, row]
    rfl) fuel
    { a with row := (⟨a.pixels, 0⟩ : View).move ((a.«at» : Nat) : Int), x := 0 }
    ⟨0, rfl, Nat.zero_le _, width, far, begin, by rw [← begin], fun long => (Nat.add_zero _).symm⟩ (by (try simp only); omega)
  simp only [run]
  generalize loop fuel more1 (step1 fuel) _ = d at all ⊢
  obtain ⟨⟨x, c⟩, stop⟩ := all
  simp only [more1, decide_eq_false_iff_not] at stop
  have e : x = w := by have := c.now; have := c.low; have := c.width; omega
  subst e
  exact c.sum

end CountRow

namespace CountRows

/-- What stays the same while rows are counted -/
structure Counted (a s : State) (stride w rows r : Nat) : Prop where
  now : s.«at» = r * stride
  low : r ≤ rows
  same : s.pixels = a.pixels ∧ s.reach = a.reach ∧ s.stride = a.stride ∧ s.w = a.w
  sum : ∀ long, weight long s.uses = weight long a.uses + allBits long a.pixels stride w r

theorem counted {a : State} {stride w rows fuel : Nat} (width : a.w = w) (far : a.stride = stride) (reach : a.reach = (rows - 1) * stride + w)
    (sizes : 1 ≤ w ∧ w ≤ stride ∧ stride ≤ 8192 ∧ 1 ≤ rows ∧ rows ≤ 8192) (empty : weight ones a.uses = 0) (enough : 10000 ≤ fuel) :
    ∀ long, weight long (run fuel a).uses = weight long a.uses + allBits long a.pixels stride w rows := by
  obtain ⟨w1, ws, sm, r1, rm⟩ := sizes
  have wide : (rows - 1) * stride ≤ 8191 * 8192 := Nat.mul_le_mul (by omega) sm
  generalize top : (rows - 1) * stride = t at *
  have inside : ∀ {s : State}, s.reach = a.reach → s.w = a.w → (s.reach + (2 ^ 32 - (s.w % 2 ^ 32).toNat)) % 2 ^ 32 = t := by
    intro s e f; rw [e, f, reach, width]; omega
  have all := loop_keeps (more := more1) (step := step1 fuel) (fun s => ∃ r, Counted a s stride w rows r) (fun s => rows - s.«at» / stride) (by
    rintro s ⟨r, now, low, ⟨p, e, f, g⟩, sum⟩ m
    simp only [more1, decide_eq_true_eq, inside e g] at m
    have small : r ≤ rows - 1 := Nat.le_of_mul_le_mul_right (by rw [← now, top]; exact m) (show 0 < stride by omega)
    have div : s.«at» / stride = r := by rw [now]; exact Nat.mul_div_cancel _ (by omega)
    have next : (step1 fuel s).«at» = (r + 1) * stride := by
      show (s.«at» + (s.stride % 2 ^ 32).toNat) % 2 ^ 32 = _
      rw [f, far, Nat.succ_mul, ← now]; omega
    have div' : (step1 fuel s).«at» / stride = r + 1 := by rw [next]; exact Nat.mul_div_cancel _ (by omega)
    have light : weight ones s.uses + 4 * w < 2 ^ 32 - 1 := by
      have a1 := allBits_most (long := ones) (most := 1) (fun _ _ _ _ => Nat.le_refl 1) a.pixels stride w r
      have a2 : r * (w * (4 * 1)) ≤ 8191 * (8192 * 4) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      rw [sum, empty]; omega
    have c := CountRow.counted (a := { s.countRow with pixels := s.pixels, «at» := s.«at», stride := s.stride, w := s.w, uses := s.uses, «opaque» := (fun _ => s.«opaque») })
      (stride := stride) (at' := r * stride) (w := w) (fuel := fuel) (g.trans width) (f.trans far) now light (by omega)
    refine ⟨⟨r + 1, next, by omega, ⟨p, e, f, g⟩, fun long => ?_⟩, by rw [div, div']; omega⟩
    have h := c long
    simp only [p] at h
    show weight long (CountRow.run fuel _).uses = _
    simp only [p]
    rw [h, sum, Nat.add_assoc]
    rfl) fuel
    { a with «opaque» := 255, «at» := 0 }
    ⟨0, by simp, Nat.zero_le _, ⟨rfl, rfl, rfl, rfl⟩, fun long => (Nat.add_zero _).symm⟩ (Nat.le_trans (Nat.sub_le _ _) (by omega))
  simp only [run]
  generalize loop fuel more1 (step1 fuel) _ = d at all ⊢
  obtain ⟨⟨r, now, low, ⟨p, e, f, g⟩, sum⟩, stop⟩ := all
  simp only [more1, decide_eq_false_iff_not, inside e g] at stop
  have done : r = rows := by
    rcases Nat.lt_or_ge r rows with l | l
    · exact absurd (by rw [now, ← top]; exact Nat.mul_le_mul_right _ (by omega)) stop
    · omega
  subst done
  exact sum

end CountRows

end Kotsubu.Spec.Writer.Followed
