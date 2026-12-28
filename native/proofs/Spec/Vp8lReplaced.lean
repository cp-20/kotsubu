import Spec.Vp8lReads

/-! # Colors in the codes instead of their numbers

If a lossless picture has nothing but a table of colors, and only the green part of them matters, the reader puts these parts
into its codes (`colors` in native/vp8l-picture.h). Then it never sees the numbers. Here is why this gives the same picture:
without a cache, no other symbol depends on the green ones. -/

namespace Kotsubu.Spec.Vp8l.Steps

open StepsFollowed Same

/-- The same code with other symbols -/
def replaced (by_ : Nat → Nat) : Code → Code
  | .symbol s => .symbol (by_ s)
  | .next zero one => .next (replaced by_ zero) (replaced by_ one)

/-- Each green part has another level. Lengths stay as they are. -/
def leveled (level : Nat → Nat) (s : Nat) : Nat := if s < 256 then level s else s

def Group.leveled (level : Nat → Nat) (g : Group) : Group := { g with green := replaced (Steps.leveled level) g.green }

def Coding.leveled (level : Nat → Nat) (c : Coding) : Coding := { c with group := fun x y => Group.leveled level (c.group x y) }

/-- The same color with the level of its green part -/
def recolored (level : Nat → Nat) (c : Color) : Color := { c with g := (level c.g.toNat).toUInt8 }

theorem bind_of {α β : Type} {x : Bits α} {g : α → Bits β} {f : File} {i j : Nat} {a : α} {r : β × Nat} (h : x f i = .ok (a, j)) (k : g a f j = .ok r) :
    (x >>= g) f i = .ok r := by
  change (x f i).bind (fun p => g p.1 f p.2) = .ok r
  rw [h]
  exact k

theorem rule_of {β : Type} {name : String} {holds : Bool} {g : Unit → Bits β} {f : File} {i : Nat} {r : β × Nat} (h : holds = true) (k : g () f i = .ok r) :
    ((liftM (rule name holds) : Bits Unit) >>= g) f i = .ok r := by
  subst h
  exact k

theorem replaced_reads (by_ : Nat → Nat) (f : File) : ∀ (code : Code) {i a j : Nat}, code.read f i = .ok (a, j) → (replaced by_ code).read f i = .ok (by_ a, j) := by
  intro code
  induction code with
  | symbol s => intro i a j h; cases h; rfl
  | next zero one h0 h1 =>
    intro i a j h
    obtain ⟨b, k, hb, h⟩ := bind_ok h
    refine bind_of hb ?_
    by_cases b0 : b = 0
    · simp only [b0, ite_true] at h ⊢
      exact h0 h
    · simp only [b0, ite_false] at h ⊢
      exact h1 h

/-- The same pixels with other levels. There is no cache. -/
def Changed (level : Nat → Nat) (d e : Decoded) : Prop := d.cache = #[] ∧ e.cache = #[] ∧ e.pixels = d.pixels.map (recolored level)

theorem push_changed {level : Nat → Nat} {c k : Coding} {d e : Decoded} (h : Changed level d e) (color : Color) :
    Changed level (d.push c color) (e.push k (recolored level color)) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · simp [Decoded.push, h1]
  · simp [Decoded.push, h2]
  · simp [Decoded.push, h3]

theorem copy_changed {level : Nat → Nat} {c k : Coding} {distance : Nat} (one : 1 ≤ distance) : ∀ (length : Nat) {d e : Decoded}, Changed level d e →
    distance ≤ d.pixels.size → Changed level (d.copy c distance length) (e.copy k distance length) := by
  intro length
  induction length with
  | zero => intro d e h _; exact h
  | succ length ih =>
    intro d e h near
    have there : e.pixels[e.pixels.size - distance]! = recolored level d.pixels[d.pixels.size - distance]! := by
      have less : d.pixels.size - distance < d.pixels.size := by omega
      rw [h.2.2]
      simp [less]
    unfold Decoded.copy
    rw [there]
    exact ih (push_changed h _) (by rw [push_size]; omega)

theorem next_changed {level : Nat → Nat} (small : ∀ s, s < 256 → level s < 256) {c : Coding} (codes : Small c) (none : c.cacheBits = 0) {d e m : Decoded} {f : File} {i j : Nat}
    (h : Changed level d e) (r : readNext c d f i = .ok (m, j)) : ∃ n, readNext (Coding.leveled level c) e f i = .ok (n, j) ∧ Changed level m n := by
  have size : e.pixels.size = d.pixels.size := by rw [h.2.2]; simp
  unfold readNext at r ⊢
  simp only [size] at r ⊢
  obtain ⟨a, i1, ha, r⟩ := bind_ok r
  have green := replaced_reads (Steps.leveled level) f _ ha
  have few := codes.green ha
  simp only [none, cacheSize] at few
  split at r
  · next literal =>
    obtain ⟨red, i2, h2, r⟩ := bind_ok r
    obtain ⟨blue, i3, h3, r⟩ := bind_ok r
    obtain ⟨alpha, i4, h4, r⟩ := bind_ok r
    cases r
    refine ⟨_, bind_of green ?_, push_changed (k := Coding.leveled level c) h _⟩
    have to : Steps.leveled level a = level a := by simp [Steps.leveled, literal]
    rw [to]
    simp only [small a literal, ite_true]
    refine bind_of h2 (bind_of h3 (bind_of h4 ?_))
    have same : a.toUInt8.toNat = a := by simp; omega
    simp only [recolored, same]
    rfl
  · next other =>
    have to : Steps.leveled level a = a := by simp [Steps.leveled, other]
    rw [to] at green
    split at r
    · next length =>
      obtain ⟨n, i2, h2, r⟩ := bind_ok r
      obtain ⟨b, i3, h3, r⟩ := bind_ok r
      obtain ⟨far, i4, h4, r⟩ := bind_ok r
      obtain ⟨near, r⟩ := rule_ok r
      obtain ⟨fits, r⟩ := rule_ok r
      cases r
      have one : 1 ≤ far := readValue_positive _ _ _ _ h4
      refine ⟨_, bind_of green ?_, copy_changed (k := Coding.leveled level c) (distance_positive c.w far one) n h (by simpa using near)⟩
      simp only [other, ite_false, length, ite_true]
      exact bind_of h2 (bind_of h3 (bind_of h4 (rule_of near (rule_of fits rfl))))
    · next beyond => simp at few; omega

theorem rest_changed {level : Nat → Nat} (small : ∀ s, s < 256 → level s < 256) {c : Coding} (codes : Small c) (none : c.cacheBits = 0) {f : File} :
    ∀ (steps : Nat) {d e m : Decoded} {i j : Nat}, Changed level d e → readRest c steps d f i = .ok (m, j) →
      ∃ n, readRest (Coding.leveled level c) steps e f i = .ok (n, j) ∧ Changed level m n := by
  intro steps
  induction steps with
  | zero => intro d e m i j h r; cases r; exact ⟨e, rfl, h⟩
  | succ steps ih =>
    intro d e m i j h r
    have size : e.pixels.size = d.pixels.size := by rw [h.2.2]; simp
    unfold readRest at r ⊢
    have wide : (Coding.leveled level c).w * (Coding.leveled level c).h = c.w * c.h := rfl
    rw [size, wide]
    split at r
    · next left =>
      obtain ⟨x, k, hx, r⟩ := bind_ok r
      obtain ⟨y, hy, changed⟩ := next_changed small codes none h hx
      obtain ⟨n, hn, last⟩ := ih changed r
      refine ⟨n, ?_, last⟩
      rw [ite_eq_left left]
      exact bind_of hy hn
    · next done => cases r; exact ⟨e, by rw [ite_eq_right done]; rfl, h⟩

/-- **The picture has the levels of the numbers in the file**, and the reader ends at the same bit. -/
theorem leveled_picture {level : Nat → Nat} (small : ∀ s, s < 256 → level s < 256) {c : Coding} (codes : Small c) (none : c.cacheBits = 0) {f : File} {i j : Nat} {g : Grid Color}
    (h : readPixels c f i = .ok (g, j)) : ∃ k : Grid Color, readPixels (Coding.leveled level c) f i = .ok (k, j) ∧ ∀ n, n < c.w * c.h → k.values[n]! = recolored level g.values[n]! := by
  unfold readPixels at h
  obtain ⟨d, i1, hd, h⟩ := bind_ok h
  cases h
  have empty : (Array.replicate (cacheSize c.cacheBits) (⟨0, 0, 0, 0⟩ : Color)) = #[] := by simp [none, cacheSize]
  have start : Changed level ⟨#[], .replicate (cacheSize c.cacheBits) ⟨0, 0, 0, 0⟩⟩ ⟨#[], .replicate (cacheSize c.cacheBits) ⟨0, 0, 0, 0⟩⟩ := by
    rw [empty]
    exact ⟨rfl, rfl, by simp⟩
  obtain ⟨e, he, changed⟩ := rest_changed small codes none (c.w * c.h) start hd
  refine ⟨_, bind_of he rfl, ?_⟩
  intro n hn
  have full : d.pixels.size = c.w * c.h := by
    have := readRest_full c (c.w * c.h) ⟨#[], .replicate (cacheSize c.cacheBits) ⟨0, 0, 0, 0⟩⟩ (by simp) (by simp) f i _ hd
    simpa using this
  have back : n / c.w * c.w + n % c.w = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n c.w
  have less : n < d.pixels.size := by omega
  have wide : (Coding.leveled level c).w = c.w := rfl
  have high : (Coding.leveled level c).h = c.h := rfl
  simp [Grid.make, wide, high, hn, back, changed.2.2, less]

end Kotsubu.Spec.Vp8l.Steps
