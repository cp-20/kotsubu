import Spec.MovieRight
import Spec.GifPlacesProof
import Spec.Vp8Smoothed

/-! # Where a pixel on the screen comes from

`stepClaims` in Results.lean looks at one step after the other. This says what follows for somebody who looks
at the screen: each pixel comes from the last frame that has painted it, and the picture of that frame's time
has the same pixel there as the picture of now. What nobody has painted is transparent in both. -/

namespace Kotsubu.Spec.Origin

open MovieRight (All)

/-- A step, what a decoder makes of its image, and the picture for which the screen stands then -/
structure Shown where
  step : Step
  image : Picture
  now : Reduced

/-- Does this step paint the pixel? In front of the screen, a transparent one keeps what is there. -/
def Shown.paints (s : Shown) (x y : Nat) : Bool :=
  s.step.place.has x y && !(s.step.front && decide (s.step.image.alpha (x - s.step.place.x) (y - s.step.place.y) = 0))

/-- The sides of the picture for which a screen stands -/
def sides : Reduced → Nat × Nat
  | .pixels p => (p.w, p.h)
  | .planes y .. => (y.w, y.h)

/-- Any decoder may have made the image, but it has the size of its place, and alpha is exact. The frame stays where it is, and
    the picture has the size of the canvas. -/
structure Shown.Fits (s : Shown) (w h : Nat) : Prop where
  size : s.image.w = s.step.place.w ∧ s.image.h = s.step.place.h
  alpha : ∀ x y, x < s.step.place.w → y < s.step.place.h → ((s.image.at x y).a.toNat : Rat) = s.step.image.alpha x y
  keep : s.step.after = .keep
  sides : sides s.now = (w, h)

/-- The last one of these steps that paints the pixel -/
def last (steps : List Shown) (x y : Nat) : Option Shown := (steps.filter (·.paints x y)).getLast?

/-- What is known about pixel (x, y) of a screen, after these steps and while it stands for `now` -/
def Right (blank now : Reduced) (steps : List Shown) (screen : Picture) (x y : Nat) : Prop :=
  match last steps x y with
  | some s => (screen.at x y).same (s.image.at (x - s.step.place.x) (y - s.step.place.y)) = true ∧ s.now.same now x y = true
  | none => (screen.at x y).a = 0 ∧ blank.same now x y = true

theorem last_append (steps : List Shown) (s : Shown) (x y : Nat) :
    last (steps ++ [s]) x y = if s.paints x y then some s else last steps x y := by
  unfold last
  rw [List.filter_append]
  cases h : s.paints x y <;> simp [h]

theorem same_refl (c : Color) : c.same c = true := by simp [Color.same]

theorem same_trans {a b c : Color} (ab : a.same b = true) (bc : b.same c = true) : a.same c = true := by
  simp only [Color.same, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at *
  rcases ab with rfl | ⟨a0, b0⟩
  · exact bc
  · rcases bc with rfl | ⟨_, c0⟩
    · exact .inr ⟨a0, b0⟩
    · exact .inr ⟨a0, c0⟩

theorem reduced_refl (p : Reduced) (x y : Nat) : p.same p x y = true := by
  cases p <;> simp [Reduced.same, same_refl]

theorem reduced_trans {p q r : Reduced} {x y : Nat} (pq : p.same q x y = true) (qr : q.same r x y = true) : p.same r x y = true := by
  cases p <;> cases q <;> cases r <;> simp only [Reduced.same, Bool.false_eq_true] at pq qr ⊢
  · exact same_trans pq qr
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at pq qr ⊢
    exact ⟨⟨pq.1.1.trans qr.1.1, pq.1.2.trans qr.1.2⟩, pq.2.trans qr.2⟩

theorem everywhere_at {w h : Nat} {test : Nat → Nat → Bool} (all : everywhere w h test = true) {x y : Nat} (hx : x < w) (hy : y < h) :
    test x y = true := by
  simp only [everywhere, List.all_eq_true, List.mem_range] at all
  exact all y hy x hx

theorem has_iff (r : Rect) (x y : Nat) : r.has x y = true ↔ r.x ≤ x ∧ x < r.x + r.w ∧ r.y ≤ y ∧ y < r.y + r.h := by
  simp [Rect.has, and_assoc]

theorem byte_zero {a : UInt8} (zero : (a.toNat : Rat) = 0) : a = 0 := by
  have : a.toNat = 0 := by exact_mod_cast zero
  exact UInt8.toNat_inj.mp (by simpa using this)

theorem byte_full {a : UInt8} (full : (a.toNat : Rat) = 255) : a = 255 := by
  have : a.toNat = 255 := by exact_mod_cast full
  exact UInt8.toNat_inj.mp (by simpa using this)

theorem over_clear (p q : Color) (zero : p.a = 0) : p.over q = q := by simp [Color.over, zero]

/-- The two claims about one pixel that matter here -/
theorem step_pixel {s : Shown} {t : Trusted} {job : Job} {moving : Bool} {before : Reduced} {targets : List (Grid UInt8)} {w h x y : Nat}
    (fits : s.Fits w h) (right : All (s.step.claims t job moving before s.now targets)) (hx : x < w) (hy : y < h) :
    (s.paints x y = true ∨ before.same s.now x y = true) ∧
    (s.paints x y = true → s.step.front = true → s.step.image.alpha (x - s.step.place.x) (y - s.step.place.y) = 255) := by
  have stays := right ("what stays on the screen doesn't change in the source", everywhere (sides s.now).1 (sides s.now).2 fun x y =>
      (s.step.place.has x y && !(s.step.front && decide (s.step.image.alpha (x - s.step.place.x) (y - s.step.place.y) = 0))) || before.same s.now x y) (by
    unfold Step.claims sides
    cases s.now <;> simp)
  have hides := right ("a frame hides what it changes", everywhere s.step.place.w s.step.place.h fun x y =>
      (s.step.front && decide (s.step.image.alpha x y = 0)) || (!s.step.front || decide (s.step.image.alpha x y = 255))) (by
    unfold Step.claims
    cases s.now <;> simp)
  rw [fits.sides] at stays
  constructor
  · simpa [Shown.paints] using everywhere_at stays hx hy
  · intro paints front
    simp only [Shown.paints, Bool.and_eq_true, has_iff] at paints
    have := everywhere_at hides (x := x - s.step.place.x) (y := y - s.step.place.y) (by omega) (by omega)
    simp only [front, Bool.true_and, Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq] at this paints
    rcases this with zero | full
    · simp [zero] at paints
    · exact full

/-- One more step: the screen has what it paints, and everything else stays. -/
theorem step_right {s : Shown} {t : Trusted} {job : Job} {moving : Bool} {blank before : Reduced} {targets : List (Grid UInt8)} {done : List Shown}
    {screen : Picture} {w h x y : Nat} (fits : s.Fits w h) (right : All (s.step.claims t job moving before s.now targets)) (size : screen.w = w ∧ screen.h = h)
    (hx : x < w) (hy : y < h) (sofar : Right blank before done screen x y) : Right blank s.now (done ++ [s]) (s.step.show s.image screen) x y := by
  obtain ⟨stays, hides⟩ := step_pixel fits right hx hy
  have here : (s.step.show s.image screen).at x y = if s.step.place.has x y then
      (if s.step.front then (s.image.at (x - s.step.place.x) (y - s.step.place.y)).over (screen.at x y) else s.image.at (x - s.step.place.x) (y - s.step.place.y))
      else screen.at x y := by
    unfold Step.show
    rw [Vp8.Smoothed.at_make _ (by omega) (by omega)]
  unfold Right
  rw [last_append]
  cases paints : s.paints x y with
  | true =>
    simp only [ite_true]
    have inside : s.step.place.has x y = true := by
      simp only [Shown.paints, Bool.and_eq_true] at paints
      exact paints.1
    refine ⟨?_, reduced_refl ..⟩
    rw [here, inside]
    cases front : s.step.front with
    | false => exact same_refl _
    | true =>
      have place := (has_iff ..).mp inside
      have full := (fits.alpha (x - s.step.place.x) (y - s.step.place.y) (by omega) (by omega)).trans (hides paints front)
      simp only [ite_true, GifPlaces.over_opaque _ _ (byte_full full)]
      exact same_refl _
  | false =>
    have same : before.same s.now x y = true := by simpa [paints] using stays
    have screenSame : ((s.step.show s.image screen).at x y) = screen.at x y ∨ (screen.at x y = (s.step.show s.image screen).at x y) := by
      left
      rw [here]
      cases inside : s.step.place.has x y with
      | false => simp
      | true =>
        have kept : s.step.front = true ∧ s.step.image.alpha (x - s.step.place.x) (y - s.step.place.y) = 0 := by
          simpa [Shown.paints, inside] using paints
        have place := (has_iff ..).mp inside
        have zero := (fits.alpha (x - s.step.place.x) (y - s.step.place.y) (by omega) (by omega)).trans kept.2
        simp only [kept.1, ite_true]
        exact over_clear _ _ (byte_zero zero)
    have eq : (s.step.show s.image screen).at x y = screen.at x y := screenSame.elim id Eq.symm
    unfold Right at sofar
    simp only [Bool.false_eq_true, ite_false, eq]
    cases found : last done x y with
    | none => rw [found] at sofar; exact ⟨sofar.1, reduced_trans sofar.2 same⟩
    | some p => rw [found] at sofar; exact ⟨sofar.1, reduced_trans sofar.2 same⟩

/-- **Each pixel comes from the last frame that has painted it.** `steps` has every step of the file with what a decoder makes of its
    image, and with the picture of its time, all of them of the size of the canvas. If all claims about the steps are true, from a
    blank canvas on, each screen is `Right` at each pixel. -/
theorem origin {t : Trusted} {job : Job} {moving : Bool} {w h : Nat} (steps : List Shown) (targets : List (List (Grid UInt8)))
    (fits : ∀ s ∈ steps, s.Fits w h)
    (right : All (stepClaims t job moving (steps.map (·.step)) (steps.map (·.now)) targets (.pixels (.make w h fun _ _ => default)))) :
    ∀ k (less : k < steps.length) x y, x < w → y < h →
      ∃ screen, (screens (steps.map (·.step)) (steps.map (·.image)) (.make w h fun _ _ => default))[k]? = some screen ∧
        Right (.pixels (.make w h fun _ _ => default)) steps[k].now (steps.take (k + 1)) screen x y := by
  -- The same with some steps before
  have more : ∀ (rest done : List Shown) (before : Reduced) (screen : Picture) (targets : List (List (Grid UInt8))),
      (∀ s ∈ rest, s.Fits w h) → All (stepClaims t job moving (rest.map (·.step)) (rest.map (·.now)) targets before) → screen.w = w ∧ screen.h = h →
      (∀ x y, x < w → y < h → Right (.pixels (.make w h fun _ _ => default)) before done screen x y) →
      ∀ k (less : k < rest.length) x y, x < w → y < h →
        ∃ now, (screens (rest.map (·.step)) (rest.map (·.image)) screen)[k]? = some now ∧
          Right (.pixels (.make w h fun _ _ => default)) rest[k].now (done ++ rest.take (k + 1)) now x y := by
    intro rest
    induction rest with
    | nil => intro _ _ _ _ _ _ _ _ k less; simp at less
    | cons s rest ih =>
      intro done before screen targets fits right size sofar k less x y hx hy
      simp only [List.map_cons, stepClaims] at right
      have own : All (s.step.claims t job moving before s.now (targets.headD [])) := fun c mem => right c (List.mem_append.mpr (.inl mem))
      have others : All (stepClaims t job moving (rest.map (·.step)) (rest.map (·.now)) targets.tail s.now) := fun c mem => right c (List.mem_append.mpr (.inr mem))
      have fit := fits s (List.mem_cons_self ..)
      have next : ∀ x y, x < w → y < h → Right (.pixels (.make w h fun _ _ => default)) s.now (done ++ [s]) (s.step.show s.image screen) x y :=
        fun x y hx hy => step_right fit own size hx hy (sofar x y hx hy)
      have leave : s.step.leave screen (s.step.show s.image screen) = s.step.show s.image screen := by unfold Step.leave; rw [fit.keep]
      simp only [List.map_cons, screens, leave]
      cases k with
      | zero => exact ⟨_, rfl, by simpa using next x y hx hy⟩
      | succ k =>
        have := ih (done ++ [s]) s.now (s.step.show s.image screen) targets.tail (fun p mem => fits p (List.mem_cons_of_mem _ mem)) others
          (by simpa [Step.show, Grid.make] using size) next k (by simpa using less) x y hx hy
        simpa [List.append_assoc] using this
  intro k less x y hx hy
  have := more steps [] (.pixels (.make w h fun _ _ => default)) (.make w h fun _ _ => default) targets fits right ⟨rfl, rfl⟩ (by
    intro x y hx hy
    refine ⟨?_, reduced_refl ..⟩
    rw [Vp8.Smoothed.at_make _ hx hy]
    rfl) k less x y hx hy
  simpa using this

end Kotsubu.Spec.Origin
