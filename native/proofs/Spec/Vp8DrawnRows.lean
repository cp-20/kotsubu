import Spec.Vp8Drawn

/-! # The finished rows are right

If a run follows the definition macroblock by macroblock, its rows are those of the definition. -/

namespace Kotsubu.Spec.Vp8.Drawn

open Sides Smoothed
open Places (does_last)

/- ---- Drawing stays in its macroblock ---- -/

/-- In planes of this size, this only changes the n × n samples from (x, y) on. -/
def Stays (w h n x y : Nat) (a b : Canvas) : Prop :=
  (b.plane.w = w ∧ b.plane.h = h) ∧ ∀ c r, c < w → r < h → ¬(x ≤ c ∧ c < x + n ∧ y ≤ r ∧ r < y + n) → b.plane.at c r = a.plane.at c r

theorem Stays.trans {w h n x y : Nat} {a b c : Canvas} (p : Stays w h n x y a b) (q : Stays w h n x y b c) : Stays w h n x y a c :=
  ⟨q.1, fun i j hi hj no => by rw [q.2 i j hi hj no, p.2 i j hi hj no]⟩

theorem Stays.inside {w h n x y m u v : Nat} {a b : Canvas} (p : Stays w h m u v a b) (left : x ≤ u) (right : u + m ≤ x + n) (top : y ≤ v) (bottom : v + m ≤ y + n) :
    Stays w h n x y a b :=
  ⟨p.1, fun i j hi hj no => p.2 i j hi hj (by omega)⟩

theorem draw_stays {w h n x y : Nat} (canvas : Canvas) (prediction : Array Nat) (residue : Array Int) (hw : canvas.plane.w = w) (hh : canvas.plane.h = h)
    (right : x + n ≤ w) (below : y + n ≤ h) : Stays w h n x y canvas (canvas.draw x y n prediction residue) := by
  by_cases none : n = 0
  · subst none
    simp only [Canvas.draw, Nat.mul_zero, List.range_zero, List.foldl_nil]
    exact ⟨⟨hw, hh⟩, fun _ _ _ _ _ => rfl⟩
  have pos : 0 < n := by omega
  have all := set_all (w := w) (h := h) (A := fun c r => x ≤ c ∧ c < x + n ∧ y ≤ r ∧ r < y + n) (fun i => x + i % n) (fun i => y + i / n) (List.range (n * n))
    (fun k hk => by
      have a : k % n < n := Nat.mod_lt k pos
      have b : k / n < n := Nat.div_lt_of_lt_mul (by simpa using hk)
      have := Nat.zero_le (k % n)
      have := Nat.zero_le (k / n)
      omega)
    (fun i => clamp255 (prediction[i]! + residue[i]!)) _ (fun _ _ => rfl) canvas.plane canvas.plane hw hh hw hh fun _ _ _ _ _ => rfl
  exact ⟨all.1, fun c r hc hr no => all.2.2 c r hc hr no⟩

theorem Stays.noted {w h n x y m : Nat} {a b : Canvas} (p : Stays w h n x y a b) (prediction : Array Nat) : Stays w h n x y a (b.note m prediction) := p

theorem Stays.after {w h n x y m : Nat} {a b : Canvas} (prediction : Array Nat) (p : Stays w h n x y (a.note m prediction) b) : Stays w h n x y a b := p

theorem fold_stays {w h n x y : Nat} (f : Canvas → Nat → Read Canvas) (count : Nat)
    (each : ∀ i, i < count → ∀ a b : Canvas, a.plane.w = w → a.plane.h = h → f a i = .ok b → Stays w h n x y a b) :
    ∀ m, m ≤ count → ∀ a b : Canvas, a.plane.w = w → a.plane.h = h → (List.range m).foldlM f a = .ok b → Stays w h n x y a b := by
  intro m
  induction m with
  | zero =>
    intro _ a b hw hh e
    simp only [List.range_zero, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at e
    subst e
    exact ⟨⟨hw, hh⟩, fun _ _ _ _ _ => rfl⟩
  | succ m ih =>
    intro less a b hw hh e
    obtain ⟨c, first, last⟩ := does_last e
    have p := ih (by omega) a c hw hh first
    exact p.trans (each m (by omega) c b p.1.1 p.1.2 last)

theorem drawY_stays {w h x y : Nat} (steps : Steps) (mb : MbHeader) (residue : Residue) (a b : Canvas) (hw : a.plane.w = w) (hh : a.plane.h = h)
    (right : x + 16 ≤ w) (below : y + 16 ≤ h) (e : drawY steps mb residue x y a = .ok b) : Stays w h 16 x y a b := by
  unfold drawY at e
  split at e
  · simp only [bind, Except.bind] at e
    split at e
    · simp at e
    split at e
    · simp at e
    simp only [pure, Except.pure, Except.ok.injEq] at e
    subst e
    exact .noted (draw_stays a _ _ hw hh right below) _
  · refine fold_stays _ 16 (fun i hi a b hw hh e => ?_) 16 (Nat.le_refl _) a b hw hh e
    simp only [bind, Except.bind] at e
    split at e
    · simp at e
    simp only [pure, Except.pure, Except.ok.injEq] at e
    subst e
    refine .noted (Stays.inside (draw_stays a _ _ hw hh (x := x + 4 * (i % 4)) (y := y + 4 * (i / 4)) (n := 4) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)) _

theorem drawColor_stays {w h x y : Nat} (steps : Steps) (mode : MbMode) (levels : Array Levels) (a b : Canvas) (hw : a.plane.w = w) (hh : a.plane.h = h)
    (right : x + 8 ≤ w) (below : y + 8 ≤ h) (e : drawColor steps mode levels x y a = .ok b) : Stays w h 8 x y a b := by
  unfold drawColor at e
  refine .after _ (fold_stays _ 4 (fun i hi a b hw hh e => ?_) 4 (Nat.le_refl _) (a.note 8 _) b hw hh e)
  simp only [bind, Except.bind] at e
  split at e
  · simp at e
  simp only [pure, Except.pure, Except.ok.injEq] at e
  subst e
  exact Stays.inside (draw_stays a _ _ hw hh (x := x + 4 * (i % 2)) (y := y + 4 * (i / 2)) (n := 4) (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega)

/-- The three planes -/
def Plane.known (p : Plane) : Prop := p = light ∨ p = blue ∨ p = red

theorem Plane.known.size {p : Plane} (k : p.known) : p.n = 8 ∨ p.n = 16 := by rcases k with rfl | rfl | rfl <;> simp [light, blue, red]

theorem one_stays {p : Plane} (k : p.known) {w h x y : Nat} (steps : Steps) (mb : MbHeader) (residue : Residue) (a b : Canvas) (hw : a.plane.w = w) (hh : a.plane.h = h)
    (right : x + p.n ≤ w) (below : y + p.n ≤ h) (e : p.one steps mb residue x y a = .ok b) : Stays w h p.n x y a b := by
  rcases k with rfl | rfl | rfl
  · exact drawY_stays steps mb residue a b hw hh right below e
  · exact drawColor_stays steps _ _ a b hw hh right below e
  · exact drawColor_stays steps _ _ a b hw hh right below e

/- ---- The plane before smoothing ---- -/

theorem planeOf_drawn (n w h : Nat) (pos : 0 < n) (drawn : (i column row : Nat) → Nat) : Drawn n w h (planeOf n w h drawn) := by
  refine ⟨fun i => ⟨rfl, rfl⟩, fun i hi x y hx hy other => ?_⟩
  unfold planeOf
  rw [at_make _ hx hy, at_make _ hx hy]
  have wide : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at hi
  have column : x / n < w := by rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]; exact hx
  have : ¬ y / n * w + x / n = i := fun same => other <| by
    have := (index_same (r := y / n) (c := x / n) (y := i / w) (Nat.mod_lt i wide) column).mp (by rw [same, Nat.mul_comm]; exact (Nat.div_add_mod i w).symm)
    exact ⟨this.1, this.2⟩
  by_cases less : y / n * w + x / n < i
  · rw [if_pos (by omega), if_pos less]
  · rw [if_neg (by omega), if_neg less]

/-- What is next to a macroblock is the same in planes with the same samples. -/
theorem NextTo.same {n w h i : Nat} {a b : Samples} {s t : Sides} (pos : 0 < n) (hi : i < w * h) (hw : b.w = n * w) (hh : b.h = n * h)
    (equal : ∀ x y, x < n * w → y < n * h → a.at x y = b.at x y) (sides : SameSides n w i s t) (next : NextTo n w i b t) : NextTo n w i a s := by
  have wide : 0 < w := Nat.pos_of_ne_zero fun z => by simp [z] at hi
  have hc : i % w < w := Nat.mod_lt i wide
  have hr : i / w < h := by rw [Nat.div_lt_iff_lt_mul wide, Nat.mul_comm]; exact hi
  have right : n * (i % w) + n ≤ n * w := by have := Nat.mul_le_mul_left n (show i % w + 1 ≤ w by omega); rwa [Nat.mul_add, Nat.mul_one] at this
  have below : n * (i / w) + n ≤ n * h := by have := Nat.mul_le_mul_left n (show i / w + 1 ≤ h by omega); rwa [Nat.mul_add, Nat.mul_one] at this
  have sample (x y : Int) (hx : x < (n * w : Nat)) (hy : y < (n * h : Nat)) : a.sample x y = b.sample x y := by
    unfold Samples.sample
    split
    · rfl
    · split
      · rfl
      · rw [equal x.toNat y.toNat (by omega) (by omega)]
  obtain ⟨above, left, corner, behind⟩ := next
  obtain ⟨s1, s2, s3, s4⟩ := sides
  refine ⟨fun k hk => ?_, fun k hk => ?_, ?_, fun large k hk => ?_⟩
  · rw [sample _ _ (by omega) (by omega), s1 k hk]; exact above k hk
  · rw [sample _ _ (by omega) (by omega), s3 k hk]; exact left k hk
  · rw [sample _ _ (by omega) (by omega), s4]; exact corner
  · rw [sample _ _ (by omega) (by omega), s2 large k hk]; exact behind large k hk

/-- The canvas of the definition in front of macroblock i has what the reader drew. -/
theorem canvas_right {p : Plane} (k : p.known) {frame : Frame} {r : Run} (f : Follows p frame r) :
    ∀ i, i ≤ frame.w * frame.h → ∀ canvas : Canvas,
      (List.range i).foldlM (init := { plane := .make (frame.w * p.n) (frame.h * p.n) fun _ _ => 0, predictions := #[] }) (fun canvas i =>
        p.one (frame.header.steps frame.mbs[i]!.segment) frame.mbs[i]! frame.residues[i]! (p.n * (i % frame.w)) (p.n * (i / frame.w)) canvas) = .ok canvas →
      (canvas.plane.w = p.n * frame.w ∧ canvas.plane.h = p.n * frame.h) ∧
        ∀ x y, x < p.n * frame.w → y < p.n * frame.h → canvas.plane.at x y = (planeOf p.n frame.w frame.h r.drawn i).at x y := by
  have pos : 0 < p.n := by have := k.size; omega
  intro i
  induction i with
  | zero =>
    intro _ canvas e
    simp only [List.range_zero, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at e
    subst e
    refine ⟨⟨Nat.mul_comm _ _, Nat.mul_comm _ _⟩, fun x y hx hy => ?_⟩
    unfold planeOf
    rw [at_make _ hx hy, at_make _ (by rw [Nat.mul_comm]; exact hx) (by rw [Nat.mul_comm]; exact hy), if_neg (Nat.not_lt_zero _)]
  | succ i ih =>
    intro less next e
    obtain ⟨canvas, first, last⟩ := does_last e
    obtain ⟨⟨hw, hh⟩, same⟩ := ih (by omega) canvas first
    have hi : i < frame.w * frame.h := by omega
    have wide : 0 < frame.w := Nat.pos_of_ne_zero fun z => by simp [z] at hi
    have hc : i % frame.w < frame.w := Nat.mod_lt i wide
    have hr : i / frame.w < frame.h := by rw [Nat.div_lt_iff_lt_mul wide, Nat.mul_comm]; exact hi
    have right : p.n * (i % frame.w) + p.n ≤ p.n * frame.w := by have := Nat.mul_le_mul_left p.n (show i % frame.w + 1 ≤ frame.w by omega); rwa [Nat.mul_add, Nat.mul_one] at this
    have below : p.n * (i / frame.w) + p.n ≤ p.n * frame.h := by have := Nat.mul_le_mul_left p.n (show i / frame.w + 1 ≤ frame.h by omega); rwa [Nat.mul_add, Nat.mul_one] at this
    have stays := one_stays k _ _ _ canvas next hw hh right below last
    have drawn := planeOf_drawn p.n frame.w frame.h pos r.drawn
    obtain ⟨above, left, corner, behind⟩ := sides_right p.n frame.w frame.h (planeOf p.n frame.w frame.h r.drawn) k.size drawn i hi
    have sides : NextTo p.n frame.w i _ _ := ⟨above, left, corner, fun _ => behind⟩
    have samples := f.drawn i hi canvas next hw hh (.same pos hi rfl rfl same (f.sides i hi) sides) last
    refine ⟨stays.1, fun x y hx hy => ?_⟩
    by_cases here : x / p.n = i % frame.w ∧ y / p.n = i / frame.w
    · have a := samples (x % p.n) (y % p.n) (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)
      rw [← here.1, ← here.2, Nat.div_add_mod, Nat.div_add_mod] at a
      have number : y / p.n * frame.w + x / p.n = i := by rw [here.1, here.2, Nat.mul_comm]; exact Nat.div_add_mod i frame.w
      rw [a]
      unfold planeOf
      rw [at_make _ hx hy, number, if_pos (by omega)]
    · rw [stays.2 x y hx hy fun inside => here ⟨(square_of _ pos).mp ⟨inside.1, inside.2.1⟩, (square_of _ pos).mp ⟨inside.2.2.1, inside.2.2.2⟩⟩, same x y hx hy, drawn.2 i hi x y hx hy here]

/- ---- The picture in memory ---- -/

theorem agree_make {w h : Nat} {A : Nat → Nat → Prop} {f : Nat → Nat → Nat} {q : Samples} (equal : ∀ x y, x < w → y < h → A x y → f x y = q.at x y) : Agree A (Grid.make w h f) q :=
  fun x y (hx : x < w) (hy : y < h) a => (at_make f hx hy).trans (equal x y hx hy a)

/-- The definition behind the first i macroblocks -/
def smoothedUpTo (frame : Frame) (n : Nat) (plane : Samples) (i : Nat) : Samples :=
  (List.range i).foldl (init := plane) fun plane i =>
    if frame.header.simpleFilter && n = 8 then plane
    else filterMacroblock frame.header.simpleFilter frame.header.sharpness n (n * (i % frame.w)) (n * (i / frame.w)) (frame.filtered i) plane

theorem smoothed_next (frame : Frame) (n : Nat) (plane : Samples) (i : Nat) : smoothedUpTo frame n plane (i + 1) =
    if frame.header.simpleFilter && n = 8 then smoothedUpTo frame n plane i
    else filterMacroblock frame.header.simpleFilter frame.header.sharpness n (n * (i % frame.w)) (n * (i / frame.w)) (frame.filtered i) (smoothedUpTo frame n plane i) := by
  unfold smoothedUpTo
  rw [List.range_succ, List.foldl_append]
  rfl

/-- One macroblock: what changes, and what that depends on -/
theorem step_local {n : Nat} (hn : n = 8 ∨ n = 16) (frame : Frame) (i low : Nat) (hi : i < frame.w * frame.h)
    (rows : if i / frame.w = 0 then low = 0 else low + 4 ≤ n * (i / frame.w)) :
    Local (n * frame.w) (n * frame.h) (fun x y => first n frame.w (i + 1) x y ∧ low ≤ y) fun plane =>
      if frame.header.simpleFilter && n = 8 then plane
      else filterMacroblock frame.header.simpleFilter frame.header.sharpness n (n * (i % frame.w)) (n * (i / frame.w)) (frame.filtered i) plane := by
  have wide : 0 < frame.w := Nat.pos_of_ne_zero fun z => by simp [z] at hi
  have hc : i % frame.w < frame.w := Nat.mod_lt i wide
  have hr : i / frame.w < frame.h := by rw [Nat.div_lt_iff_lt_mul wide, Nat.mul_comm]; exact hi
  have number : i / frame.w * frame.w + i % frame.w = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i frame.w
  split
  · exact .none
  · have := macroblock_from hn frame.header.simpleFilter frame.header.sharpness (i % frame.w) (i / frame.w) low hc hr rows (frame.filtered i)
    rwa [number] at this

theorem smoothed_size {n : Nat} (hn : n = 8 ∨ n = 16) (frame : Frame) (plane : Samples) (hw : plane.w = n * frame.w) (hh : plane.h = n * frame.h) :
    ∀ i, i ≤ frame.w * frame.h → (smoothedUpTo frame n plane i).w = n * frame.w ∧ (smoothedUpTo frame n plane i).h = n * frame.h := by
  intro i
  induction i with
  | zero => intro _; exact ⟨hw, hh⟩
  | succ i ih =>
    intro less
    have old := ih (by omega)
    rw [smoothed_next]
    refine (step_local hn frame i (if i / frame.w = 0 then 0 else n * (i / frame.w) - 4) (by omega) ?_).size _ old.1 old.2
    split
    · rfl
    · next some => have := Nat.mul_le_mul_left n (Nat.pos_of_ne_zero some); omega

/-- The macroblocks from number i on aren't smoothed yet. -/
theorem still_drawn {n : Nat} (hn : n = 8 ∨ n = 16) (frame : Frame) (plane : Samples) (hw : plane.w = n * frame.w) (hh : plane.h = n * frame.h) :
    ∀ i, i ≤ frame.w * frame.h → ∀ x y, x < n * frame.w → y < n * frame.h → ¬first n frame.w i x y → (smoothedUpTo frame n plane i).at x y = plane.at x y := by
  intro i
  induction i with
  | zero => intro _ _ _ _ _ _; rfl
  | succ i ih =>
    intro less x y hx hy no
    have old := smoothed_size hn frame plane hw hh i (by omega)
    have := (step_local hn frame i (if i / frame.w = 0 then 0 else n * (i / frame.w) - 4) (by omega) (by
      split
      · rfl
      · next some => have := Nat.mul_le_mul_left n (Nat.pos_of_ne_zero some); omega)).others _ old.1 old.2 x y hx hy (fun a => no a.1)
    rw [smoothed_next, this]
    exact ih (by omega) x y hx hy fun before => no (by unfold first at before ⊢; omega)

/-- What is in memory is what the definition has then, as far as it's still there. -/
theorem memory_right {p : Plane} (k : p.known) {frame : Frame} {r : Run} (f : Follows p frame r) (plane : Samples)
    (hw : plane.w = p.n * frame.w) (hh : plane.h = p.n * frame.h)
    (drawn : ∀ x y, x < p.n * frame.w → y < p.n * frame.h → plane.at x y = r.drawn (y / p.n * frame.w + x / p.n) (x % p.n) (y % p.n)) :
    ∀ i, i ≤ frame.w * frame.h → ∀ x y, x < p.n * frame.w → y < p.n * frame.h → first p.n frame.w i x y → r.first i ≤ y →
      r.memory i x y = (smoothedUpTo frame p.n plane i).at x y := by
  have hn := k.size
  have pos : 0 < p.n := by omega
  intro i
  induction i with
  | zero => intro _ x y _ _ no; exact absurd no (Nat.not_lt_zero _)
  | succ i ih =>
    intro less x y hx hy inside there
    have hi : i < frame.w * frame.h := by omega
    have wide : 0 < frame.w := Nat.pos_of_ne_zero fun z => by simp [z] at hi
    have hc : i % frame.w < frame.w := Nat.mod_lt i wide
    have number : i / frame.w * frame.w + i % frame.w = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod i frame.w
    have column (x : Nat) (hx : x < p.n * frame.w) : x / p.n < frame.w := by rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]; exact hx
    -- Sample (x, y) isn't below this macroblock.
    have last : y < p.n * (i / frame.w) + p.n := by
      have : y / p.n ≤ i / frame.w := by
        unfold first at inside
        rw [Nat.le_div_iff_mul_le wide]
        have := Nat.zero_le (x / p.n)
        omega
      have a := Nat.div_add_mod y p.n
      have b := Nat.mod_lt y pos
      have := Nat.mul_le_mul_left p.n this
      omega
    rw [f.memory i hi x y hx there last]
    have near : if i / frame.w = 0 then r.first (i + 1) = 0 else r.first (i + 1) + 4 ≤ p.n * (i / frame.w) := by
      have := f.room.2 i hi
      split at this <;> simp only [*, if_true, if_false]
      rcases k with rfl | rfl | rfl <;> simp only [light, blue, red] at this ⊢ <;> omega
    have step := step_local hn frame i _ hi near
    have old := smoothed_size hn frame plane hw hh i (by omega)
    rw [smoothed_next]
    -- Both planes before the filter
    have equal : Agree (fun x y => first p.n frame.w (i + 1) x y ∧ r.first (i + 1) ≤ y)
        (put (fun column row => r.drawn i (column - p.n * (i % frame.w)) (row - p.n * (i / frame.w))) p.n (p.n * (i % frame.w)) (p.n * (i / frame.w)) (.make (p.n * frame.w) (p.n * frame.h) (r.memory i)))
        (smoothedUpTo frame p.n plane i) := by
      refine agree_make (w := p.n * frame.w) (h := p.n * frame.h) fun x y hx hy ⟨inside, there⟩ => ?_
      split
      · next square =>
        have c := (square_of (i % frame.w) pos).mp ⟨square.1, square.2.1⟩
        have r2 := (square_of (i / frame.w) pos).mp ⟨square.2.2.1, square.2.2.2⟩
        rw [still_drawn hn frame plane hw hh i (by omega) x y hx hy (by unfold first; rw [c, r2, number]; omega), drawn x y hx hy, c, r2, number,
          ← c, ← r2, Nat.mod_eq_sub_mul_div, Nat.mod_eq_sub_mul_div]
      · next other =>
        rw [at_make (r.memory i) hx hy]
        refine ih (by omega) x y hx hy ?_ (Nat.le_trans (f.room.1 i) there)
        unfold first at inside ⊢
        by_cases same : y / p.n * frame.w + x / p.n = i
        · refine absurd ?_ other
          have := (index_same (r := y / p.n) (c := x / p.n) (y := i / frame.w) hc (column x hx)).mp (by rw [number]; exact same)
          have a := (square_of (i % frame.w) pos).mpr this.1
          have b := (square_of (i / frame.w) pos).mpr this.2
          exact ⟨a.1, a.2, b.1, b.2⟩
        · omega
    unfold putOne
    have size := step.size (put (fun column row => r.drawn i (column - p.n * (i % frame.w)) (row - p.n * (i / frame.w))) p.n (p.n * (i % frame.w)) (p.n * (i / frame.w))
      (.make (p.n * frame.w) (p.n * frame.h) (r.memory i))) rfl rfl
    exact step.same _ _ rfl rfl old.1 old.2 equal x y (by rw [size.1]; exact hx) (by rw [size.2]; exact hy) ⟨inside, there⟩

/-- Rows that are finished stay as they are. -/
theorem finished_stay {n : Nat} (hn : n = 8 ∨ n = 16) (frame : Frame) (plane : Samples) (hw : plane.w = n * frame.w) (hh : plane.h = n * frame.h) (rows : Nat) (some : 0 < rows) :
    ∀ more, rows * frame.w + more ≤ frame.w * frame.h → ∀ x y, x < n * frame.w → y < n * frame.h → y < n * rows - n / 2 →
      (smoothedUpTo frame n plane (rows * frame.w + more)).at x y = (smoothedUpTo frame n plane (rows * frame.w)).at x y := by
  intro more
  induction more with
  | zero => intro _ _ _ _ _ _; rfl
  | succ more ih =>
    intro less x y hx hy above
    have hi : rows * frame.w + more < frame.w * frame.h := by omega
    have wide : 0 < frame.w := Nat.pos_of_ne_zero fun z => by simp [z] at hi
    have old := smoothed_size hn frame plane hw hh (rows * frame.w + more) (by omega)
    have row : rows ≤ (rows * frame.w + more) / frame.w := by rw [Nat.le_div_iff_mul_le wide]; omega
    have far := Nat.mul_le_mul_left n row
    have one := Nat.mul_le_mul_left n (show 1 ≤ rows from some)
    rw [← Nat.add_assoc, smoothed_next]
    refine ((step_local hn frame _ (n * ((rows * frame.w + more) / frame.w) - 4) hi ?_).others _ old.1 old.2 x y hx hy fun a => ?_).trans (ih (by omega) x y hx hy above)
    · rw [if_neg (by omega)]; omega
    · have := a.2; omega

theorem smoothed_all (frame : Frame) (n : Nat) (plane : Samples) :
    smoothedUpTo frame n plane (frame.w * frame.h) =
      if frame.header.simpleFilter && n = 8 then plane
      else filterPlane frame.header.simpleFilter frame.header.sharpness n frame.w (Array.ofFn fun i : Fin (frame.w * frame.h) => frame.filtered i) plane := by
  unfold smoothedUpTo filterPlane
  split
  · generalize List.range (frame.w * frame.h) = l
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  · rw [← Array.foldl_toList, Array.toList_zipIdx, Array.toList_ofFn]
    have : (List.ofFn fun i : Fin (frame.w * frame.h) => frame.filtered i).zipIdx = (List.range (frame.w * frame.h)).map fun i => (frame.filtered i, i) := by
      apply List.ext_getElem <;> simp
    rw [this, List.foldl_map]

theorem frame_size {f : File} {t : Tag} {frame : Frame} (e : readFrame f t = .ok frame) : frame.w = (t.width + 15) / 16 ∧ frame.h = (t.height + 15) / 16 := by
  unfold readFrame at e
  simp only [bind, Except.bind] at e
  repeat (first | (split at e; · simp at e))
  all_goals first
    | (simp only [pure, Except.pure, Except.ok.injEq] at e; subst e; exact ⟨rfl, rfl⟩)
    | skip

theorem samples_right : SamplesRight := by
  intro f t frame video ht hf hv p k r follows rows some most x y hx hy there above
  have hn := Plane.known.size k
  have pos : 0 < p.n := by omega
  -- The three planes of the definition
  have parts : ∃ canvas : Canvas, frame.draw p.n p.one = .ok canvas ∧ ∃ w h, w ≤ p.n * frame.w ∧ h ≤ p.n * frame.h ∧ p.shown video = frame.finish p.n w h canvas.plane := by
    obtain ⟨wide, high⟩ := frame_size hf
    unfold readVp8 at hv
    simp only [bind, Except.bind, ht, hf] at hv
    split at hv
    · simp at hv
    next luma hluma =>
    split at hv
    · simp at hv
    next u hu =>
    split at hv
    · simp at hv
    next v hv2 =>
    simp only [pure, Except.pure, Except.ok.injEq] at hv
    subst hv
    rcases k with rfl | rfl | rfl
    · exact ⟨luma, hluma, _, _, by simp only [light]; omega, by simp only [light]; omega, rfl⟩
    · exact ⟨u, hu, _, _, by simp only [blue]; omega, by simp only [blue]; omega, rfl⟩
    · exact ⟨v, hv2, _, _, by simp only [red]; omega, by simp only [red]; omega, rfl⟩
  obtain ⟨canvas, drawn, w, h, smallW, smallH, shown⟩ := parts
  rw [shown] at hx hy ⊢
  have hx : x < w := hx
  have hy : y < h := hy
  have right := canvas_right k follows _ (Nat.le_refl _) canvas drawn
  have before : ∀ x y, x < p.n * frame.w → y < p.n * frame.h → canvas.plane.at x y = r.drawn (y / p.n * frame.w + x / p.n) (x % p.n) (y % p.n) := by
    intro x y hx hy
    rw [right.2 x y hx hy]
    unfold planeOf
    rw [at_make _ hx hy, if_pos]
    rw [Nat.mul_comm frame.w]
    have column : x / p.n < frame.w := by rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]; exact hx
    have row : y / p.n < frame.h := by rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]; exact hy
    rw [Nat.mul_comm frame.h]
    exact index_less column row
  have less : rows * frame.w ≤ frame.w * frame.h := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ most
  have inside : first p.n frame.w (rows * frame.w) x y := by
    unfold first
    have column : x / p.n < frame.w := by rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]; omega
    have row : y / p.n < rows := by
      rw [Nat.div_lt_iff_lt_mul pos, Nat.mul_comm]
      unfold finished at above
      split at above
      · next last => rwa [last]
      · omega
    have := index_less column row
    rwa [Nat.mul_comm frame.w] at this
  have memory := memory_right k follows canvas.plane right.1.1 right.1.2 before (rows * frame.w) less x y (by omega) (by omega) inside there
  have stay : (smoothedUpTo frame p.n canvas.plane (frame.w * frame.h)).at x y = (smoothedUpTo frame p.n canvas.plane (rows * frame.w)).at x y := by
    unfold finished at above
    split at above
    · next last => rw [last, Nat.mul_comm]
    · have e : frame.w * frame.h = rows * frame.w + (frame.w * frame.h - rows * frame.w) := by omega
      rw [e]
      exact finished_stay hn frame canvas.plane right.1.1 right.1.2 rows some _ (by omega) x y (by omega) (by omega) above
  rw [smoothed_all] at stay
  unfold Frame.finish
  simp only
  rw [at_make _ hx hy, memory, ← stay]

/-- Behind row `rows` of macroblocks, the first row in memory isn't behind the ones that were given away before it. -/
theorem every_row : EveryRow := by
  intro p k frame r wide f y small
  have size : p.n = 16 ∨ p.n = 8 := by rcases k with rfl | rfl | rfl <;> simp [light, blue, red]
  -- The first one that is finished with this row
  have search : ∀ rows, 0 < rows → rows ≤ frame.h → y < finished p.n frame.h rows →
      ∃ rows, 0 < rows ∧ rows ≤ frame.h ∧ r.first (rows * frame.w) ≤ y ∧ y < finished p.n frame.h rows := by
    intro rows
    induction rows with
    | zero => intro no; exact absurd no (Nat.lt_irrefl 0)
    | succ rows ih =>
      intro _ less done
      by_cases first : rows = 0
      · subst first
        have room := f.room.2 (frame.w - 1) (Nat.lt_of_lt_of_le (Nat.sub_lt wide Nat.one_pos) (Nat.le_mul_of_pos_right _ (by omega)))
        rw [if_pos (Nat.div_eq_of_lt (Nat.sub_lt wide Nat.one_pos)), Nat.sub_add_cancel wide] at room
        exact ⟨1, Nat.one_pos, less, by rw [Nat.one_mul, room]; exact Nat.zero_le _, done⟩
      · by_cases before : y < finished p.n frame.h rows
        · exact ih (by omega) (by omega) before
        · refine ⟨rows + 1, by omega, less, ?_, done⟩
          have last : (rows + 1) * frame.w - 1 + 1 = (rows + 1) * frame.w := Nat.sub_add_cancel (Nat.mul_pos (by omega) wide)
          have here : ((rows + 1) * frame.w - 1) / frame.w = rows := by
            rw [Nat.div_eq_iff wide]; rw [Nat.succ_mul]; omega
          have room := f.room.2 ((rows + 1) * frame.w - 1) (by rw [Nat.mul_comm frame.w]; exact Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_right frame.w less))
          rw [here, if_neg first, last] at room
          unfold finished at before
          rw [if_neg (by omega)] at before
          rcases size with e | e <;> rw [e] at room before <;> omega
  have some : 0 < frame.h := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mul_zero] at small; exact absurd small (Nat.not_lt_zero _)
  exact search frame.h some (Nat.le_refl _) (by unfold finished; rw [if_pos rfl]; exact small)

/-- info: 'Kotsubu.Spec.Vp8.Drawn.every_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms every_row

/-- info: 'Kotsubu.Spec.Vp8.Drawn.samples_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms samples_right

end Kotsubu.Spec.Vp8.Drawn
