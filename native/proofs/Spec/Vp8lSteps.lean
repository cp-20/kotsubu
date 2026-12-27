import Spec.Vp8l
import Spec.Vp8lSame
import Spec.Vp8lStepsFollowed
import Spec.WebpMeaning

/-! # The program that follows the pixels of a lossless picture is the definition

The proofs of vp8l-symbols.c and vp8l-picture.c use a program of their own (native/proofs/memory/vp8l-steps.h). It takes one
codeword or one pixel of a copy at a time, and compares any picture with the file. Vp8lStepsFollowed.lean is a translation of
it. Here, it reads the same data as `readPixels`. If the picture is the one that `readPixels` gives, nothing is wrong with
it, and the program gets to its last pixel. -/

namespace Kotsubu.Spec.Vp8l.Steps

open StepsFollowed Same

/-- The number of a color in the program -/
def colorAt (d : Array Color) (n : Nat) : Nat := argb d[n]!

/-- The code for the next codeword -/
def codeFor (g : Group) (part : Int) : Code :=
  if part = 0 then g.green else if part = 1 then g.red else if part = 2 then g.blue else if part = 3 then g.alpha else g.distance

/-- One step: `behind i` are the bits from place i on, and `picture` has the numbers of the colors. -/
def step (any : Any) (c : Coding) (behind picture : Nat → Nat) (f : File) (s : State) : Read State :=
  if s.steps.part = 5 then return stepsCopy any s (picture (s.steps.done - s.steps.distance)) (picture s.steps.done)
  else do
    let (symbol, i) ← (codeFor (c.group s.steps.x s.steps.y) s.steps.part).read f s.steps.«at»
    return stepsSymbol any s symbol (i - s.steps.«at») (behind i) (picture s.steps.done) (distanceOf c.w (stepsNumber any s symbol (behind i)))

def run (any : Any) (c : Coding) (behind picture : Nat → Nat) (f : File) : (steps : Nat) → State → Read State
  | 0, s => return s
  | steps + 1, s => do run any c behind picture f steps (← step any c behind picture f s)

/-- These are the bits of the file, as far as it has them. -/
def Right (behind : Nat → Nat) (f : File) : Prop := ∀ i n v, n ≤ 18 → lowBits f i n = .ok v → behind i % 2 ^ n = v

/-- All codes only have symbols of their alphabets, as those that `readGroup` gives. -/
structure Small (c : Coding) : Prop where
  green : ∀ {x y f i a j}, (c.group x y).green.read f i = .ok (a, j) → a < 256 + 24 + cacheSize c.cacheBits
  red : ∀ {x y f i a j}, (c.group x y).red.read f i = .ok (a, j) → a < 256
  blue : ∀ {x y f i a j}, (c.group x y).blue.read f i = .ok (a, j) → a < 256
  alpha : ∀ {x y f i a j}, (c.group x y).alpha.read f i = .ok (a, j) → a < 256
  distance : ∀ {x y f i a j}, (c.group x y).distance.read f i = .ok (a, j) → a < 40
  cache : c.cacheBits ≤ 11
  wide : 0 < c.w
  all : c.w * c.h < 2 ^ 31

/-- The program is at the same pixel as the definition, with the same cache. -/
structure At (c : Coding) (d : Decoded) (s : State) : Prop where
  w : s.steps.w = c.w
  all : s.steps.all = c.w * c.h
  done : s.steps.done = d.pixels.size
  x : s.steps.x = d.pixels.size % c.w
  y : s.steps.y = d.pixels.size / c.w
  bits : s.steps.cacheBits = c.cacheBits
  wrong : s.steps.wrong = 0
  size : d.cache.size = cacheSize c.cacheBits
  cache : ∀ k, k < d.cache.size → s.stepsCache (280 + k) = argb d.cache[k]!

/-- The picture begins with these pixels. -/
def Begins (picture : Nat → Nat) (d : Decoded) : Prop := ∀ n, n < d.pixels.size → picture n = colorAt d.pixels n

/-- Every step for one symbol of the file -/
def Reaches (any : Any) (c : Coding) (behind picture : Nat → Nat) (f : File) (s t : State) : Prop := ∃ k, run any c behind picture f k s = .ok t

theorem run_add (any : Any) (c : Coding) (behind picture : Nat → Nat) (f : File) (k n : Nat) (s t : State)
    (h : run any c behind picture f k s = .ok t) : run any c behind picture f (k + n) s = run any c behind picture f n t := by
  induction k generalizing s with
  | zero => cases h; simp
  | succ k ih =>
    rw [run] at h
    rw [Nat.succ_add, run]
    cases e : step any c behind picture f s with
    | error e' => rw [e] at h; cases h
    | ok u => rw [e] at h; exact ih u h

theorem Reaches.trans {any : Any} {c : Coding} {behind picture : Nat → Nat} {f : File} {s t u : State}
    (h : Reaches any c behind picture f s t) (h' : Reaches any c behind picture f t u) : Reaches any c behind picture f s u := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨n, hn⟩ := h'
  exact ⟨k + n, by rw [run_add any c behind picture f k n s t hk, hn]⟩

theorem Reaches.one {any : Any} {c : Coding} {behind picture : Nat → Nat} {f : File} {s t : State}
    (h : step any c behind picture f s = .ok t) : Reaches any c behind picture f s t :=
  ⟨1, by rw [run, h]; rfl⟩

/-! ## Colors as numbers -/

theorem argb_small (c : Color) : argb c < 2 ^ 32 := by
  have := c.a.toNat_lt; have := c.r.toNat_lt; have := c.g.toNat_lt; have := c.b.toNat_lt
  unfold argb
  omega

theorem or_add (x y i : Nat) (h : y < 2 ^ i) (d : x % 2 ^ i = 0) : x ||| y = x + y := by
  have e : x = (x / 2 ^ i) <<< i := by rw [Nat.shiftLeft_eq, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero d)]
  rw [e, Nat.shiftLeft_add_eq_or_of_lt h]

/-- The parts of a literal make its color. -/
theorem parts_color (green red blue alpha : Nat) (hg : green < 256) (hr : red < 256) (hb : blue < 256) (ha : alpha < 256) :
    (((green <<< 8) % 2 ^ 32 ||| (red <<< 16) % 2 ^ 32) ||| blue) ||| (alpha <<< 24) % 2 ^ 32 = argb ⟨red.toUInt8, green.toUInt8, blue.toUInt8, alpha.toUInt8⟩ := by
  have e (n : Nat) (h : n < 256) : n.toUInt8.toNat = n := by simp; omega
  simp only [argb, e green hg, e red hr, e blue hb, e alpha ha, Nat.shiftLeft_eq]
  clear e
  rw [Nat.mod_eq_of_lt (show green * 2 ^ 8 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show red * 2 ^ 16 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show alpha * 2 ^ 24 < 2 ^ 32 by omega),
    Nat.or_comm (green * 2 ^ 8), or_add (red * 2 ^ 16) (green * 2 ^ 8) 16 (by omega) (Nat.mul_mod_left _ _),
    or_add (red * 2 ^ 16 + green * 2 ^ 8) blue 8 (by omega) (by omega), Nat.or_comm,
    or_add (alpha * 2 ^ 24) (red * 2 ^ 16 + green * 2 ^ 8 + blue) 24 (by omega) (Nat.mul_mod_left _ _)]
  omega

/-! ## One more pixel -/

theorem next_place (n w : Nat) (h : 0 < w) :
    (n + 1) % w = (if n % w + 1 = w then 0 else n % w + 1) ∧ (n + 1) / w = (if n % w + 1 = w then n / w + 1 else n / w) := by
  have := Nat.div_add_mod n w
  have := Nat.mod_lt n h
  split
  · next e =>
    have : n + 1 = w * (n / w + 1) := by rw [Nat.mul_add]; omega
    exact ⟨by rw [this]; simp, by rw [this]; exact Nat.mul_div_cancel_left _ h⟩
  · next e =>
    have q : n + 1 = (n % w + 1) + w * (n / w) := by omega
    constructor
    · rw [q, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    · rw [q, Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt (by omega)]; omega

/-- What a pixel changes if it is the right one -/
theorem push_eq (any : Any) (s : State) (v : Nat) (left : s.steps.done < s.steps.all) (hd : s.steps.done + 1 < 2 ^ 32) (hx : s.steps.x + 1 < 2 ^ 32)
    (hy : s.steps.y + 1 < 2 ^ 32) : stepsPush any s v v =
      { steps := { s.steps with
          done := s.steps.done + 1
          x := if s.steps.x + 1 = s.steps.w then 0 else s.steps.x + 1
          y := if s.steps.x + 1 = s.steps.w then s.steps.y + 1 else s.steps.y }
        stepsCache := fun k => if s.steps.cacheBits ≠ 0 ∧ k = (280 + ((v * 506832829) % 2 ^ 32) >>> (32 - s.steps.cacheBits).toNat) % 2 ^ 32 then v else s.stepsCache k } := by
  have right : ((v != v) || decide (s.steps.done ≥ s.steps.all)) = false := by simp; omega
  have hd := Nat.mod_eq_of_lt hd
  have hx := Nat.mod_eq_of_lt hx
  have hy := Nat.mod_eq_of_lt hy
  unfold stepsPush
  generalize (2 : Nat) ^ 32 = most at hd hx hy ⊢
  rw [right]
  by_cases b : s.steps.cacheBits = 0
  · have cached : (s.steps.cacheBits != 0) = false := by simp [b]
    have other : (s.steps.cacheBits ≠ 0) = False := by simp [b]
    by_cases e : s.steps.x + 1 = s.steps.w
    · simp only [Bool.false_eq_true, ite_false, cached, other, hd, hx, hy, beq_iff_eq, false_and, ite_eq_left e]
    · simp only [Bool.false_eq_true, ite_false, cached, other, hd, hx, beq_iff_eq, false_and, ite_eq_right e]
  · have cached : (s.steps.cacheBits != 0) = true := by simp [b]
    have other : (s.steps.cacheBits ≠ 0) = True := by simp [b]
    by_cases e : s.steps.x + 1 = s.steps.w
    · simp only [Bool.false_eq_true, ite_false, cached, other, ite_true, hd, hx, hy, beq_iff_eq, true_and, ite_eq_left e]
    · simp only [Bool.false_eq_true, ite_false, cached, other, ite_true, hd, hx, beq_iff_eq, true_and, ite_eq_right e]

/-- The same for a pixel of the picture -/
theorem push_is {c : Coding} (small : Small c) (any : Any) {d : Decoded} {s : State} (h : At c d s) (left : d.pixels.size < c.w * c.h) (v : Nat) :
    stepsPush any s v v =
      { steps := { s.steps with
          done := s.steps.done + 1
          x := if s.steps.x + 1 = s.steps.w then 0 else s.steps.x + 1
          y := if s.steps.x + 1 = s.steps.w then s.steps.y + 1 else s.steps.y }
        stepsCache := fun k => if s.steps.cacheBits ≠ 0 ∧ k = (280 + ((v * 506832829) % 2 ^ 32) >>> (32 - s.steps.cacheBits).toNat) % 2 ^ 32 then v else s.stepsCache k } := by
  have wide := small.all
  have there := Nat.mod_lt d.pixels.size small.wide
  have fewer : d.pixels.size / c.w ≤ d.pixels.size := Nat.div_le_self _ _
  have high : 0 < c.h := by
    rcases Nat.eq_zero_or_pos c.h with e | e
    · simp [e] at left
    · exact e
  have narrow : c.w ≤ c.w * c.h := Nat.le_mul_of_pos_right _ high
  have hd := h.done
  have hx := h.x
  have hy := h.y
  have ha := h.all
  exact push_eq any s v (by omega) (by omega) (by omega) (by omega)

/-- What it doesn't change -/
theorem push_keeps {c : Coding} (small : Small c) (any : Any) {d : Decoded} {s : State} (h : At c d s) (left : d.pixels.size < c.w * c.h) (v : Nat) :
    (stepsPush any s v v).steps.«at» = s.steps.«at» ∧ (stepsPush any s v v).steps.part = s.steps.part ∧ (stepsPush any s v v).steps.count = s.steps.count ∧
    (stepsPush any s v v).steps.distance = s.steps.distance ∧ (stepsPush any s v v).steps.copied = s.steps.copied := by
  rw [push_is small any h left v]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem index_small {bits : Nat} (h : bits ≤ 11) (color : Color) : cacheIndex bits color < 2 ^ bits := by
  unfold cacheIndex
  apply Nat.div_lt_of_lt_mul
  rw [← Nat.pow_add, show 32 - bits + bits = 32 by omega]
  exact Nat.mod_lt _ (by decide)

theorem push_at {c : Coding} (small : Small c) {any : Any} {d : Decoded} {s : State} (h : At c d s) (left : d.pixels.size < c.w * c.h) (color : Color) :
    At c (d.push c color) (stepsPush any s (argb color) (argb color)) := by
  obtain ⟨nx, ny⟩ := next_place d.pixels.size c.w small.wide
  rw [push_is small any h left]
  refine ⟨h.w, h.all, ?_, ?_, ?_, h.bits, h.wrong, ?_, ?_⟩
  · simp only [Decoded.push, Array.size_push, h.done]
  · simp only [Decoded.push, Array.size_push, h.x, h.w, nx]
  · simp only [Decoded.push, Array.size_push, h.x, h.y, h.w, ny]
  · simp only [Decoded.push, Array.size_setIfInBounds, h.size]
  · intro k hk
    simp only [Decoded.push, Array.size_setIfInBounds] at hk ⊢
    have old := h.cache k hk
    have some : c.cacheBits ≠ 0 := by
      intro e
      rw [h.size, e] at hk
      simp [cacheSize] at hk
    have index := index_small small.cache color
    have most : 2 ^ c.cacheBits ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) small.cache
    have place : (280 + ((argb color * 506832829) % 2 ^ 32) >>> (32 - s.steps.cacheBits).toNat) % 2 ^ 32 = 280 + cacheIndex c.cacheBits color := by
      have shift : ((32 : Int) - s.steps.cacheBits).toNat = 32 - c.cacheBits := by rw [h.bits]; omega
      have same : ((argb color * 506832829) % 2 ^ 32) >>> (32 - c.cacheBits) = cacheIndex c.cacheBits color := by
        rw [Nat.shiftRight_eq_div_pow, cacheIndex, Nat.mul_comm]
      rw [shift, same]
      exact Nat.mod_eq_of_lt (by omega)
    have yes : s.steps.cacheBits ≠ 0 := by rw [h.bits]; omega
    rw [place]
    by_cases same : k = cacheIndex c.cacheBits color
    · subst same
      rw [ite_eq_left ⟨yes, rfl⟩]
      simp [hk]
    · rw [ite_eq_right (by omega), old]
      simp [Array.getElem!_eq_getD, Ne.symm same]

/-! ## Lengths and distances -/

theorem extra_eq (any : Any) (s : State) (p : Nat) (h : p < 40) : stepsExtra any s p = if p < 4 then 0 else (p - 2) / 2 := by
  unfold stepsExtra
  by_cases e : p < 4
  · simp [e]
  · have : (p + (2 ^ 32 - 2)) % 2 ^ 32 = p - 2 := by omega
    simp [e, this, Nat.shiftRight_eq_div_pow]

theorem number_eq (any : Any) (s : State) (p bits : Nat) (h : p < 40) :
    stepsNumber any s p bits = if p < 4 then p + 1 else (2 + p % 2) * 2 ^ ((p - 2) / 2) + bits % 2 ^ ((p - 2) / 2) + 1 := by
  have extra := extra_eq any s p h
  unfold stepsNumber
  simp only [extra]
  by_cases e : p < 4
  · simp only [e, decide_true, ite_true]
    have : (((1 <<< 0) % 2 ^ 32 + (2 ^ 32 - 1)) % 2 ^ 32) = 0 := by decide
    rw [this, Nat.and_zero]
    omega
  · simp only [e, decide_false, Bool.false_eq_true, ite_false]
    generalize hk : (p - 2) / 2 = k
    have k18 : k ≤ 18 := by omega
    have pow : 2 ^ k ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) k18
    have pos := Nat.two_pow_pos k
    have mask : ((1 <<< k) % 2 ^ 32 + (2 ^ 32 - 1)) % 2 ^ 32 = 2 ^ k - 1 := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]; omega
    have odd : p &&& 1 = p % 2 := Nat.and_two_pow_sub_one_eq_mod p 1
    have less := Nat.mod_lt bits pos
    rw [mask, Nat.and_two_pow_sub_one_eq_mod, odd, Nat.shiftLeft_eq]
    have two : (2 + p % 2) % 2 ^ 32 = 2 + p % 2 := by omega
    have most : (2 + p % 2) * 2 ^ k ≤ 3 * 2 ^ 18 := Nat.mul_le_mul (by omega) pow
    rw [two]
    omega

theorem value_ok {behind : Nat → Nat} {f : File} (right : Right behind f) (any : Any) (s : State) {p i v j : Nat} (small : p < 40)
    (h : readValue p f i = .ok (v, j)) : v = stepsNumber any s p (behind i) ∧ j = i + stepsExtra any s p := by
  rw [number_eq any s p _ small, extra_eq any s p small]
  unfold readValue at h
  by_cases e : p < 4
  · simp only [e, ite_true] at h ⊢
    cases h
    exact ⟨rfl, rfl⟩
  · simp only [e, ite_false] at h ⊢
    obtain ⟨b, k, hb, h⟩ := bind_ok h
    obtain ⟨bits, rfl⟩ := readBits_ok hb
    cases h
    rw [right i ((p - 2) / 2) b (by omega) bits]
    exact ⟨rfl, rfl⟩

/-! ## One codeword -/

theorem step_reads (any : Any) (c : Coding) (behind picture : Nat → Nat) (f : File) (s : State) {a i : Nat} (part : s.steps.part ≠ 5)
    (h : (codeFor (c.group s.steps.x s.steps.y) s.steps.part).read f s.steps.«at» = .ok (a, i)) :
    step any c behind picture f s = .ok (stepsSymbol any s a (i - s.steps.«at») (behind i) (picture s.steps.done) (distanceOf c.w (stepsNumber any s a (behind i)))) := by
  rw [step, ite_eq_right part, h]
  rfl

/-- What stays the same when only other fields change -/
theorem At.other {c : Coding} {d : Decoded} {s t : State} (h : At c d s) (w : t.steps.w = s.steps.w) (all : t.steps.all = s.steps.all)
    (done : t.steps.done = s.steps.done) (x : t.steps.x = s.steps.x) (y : t.steps.y = s.steps.y) (bits : t.steps.cacheBits = s.steps.cacheBits)
    (wrong : t.steps.wrong = s.steps.wrong) (cache : t.stepsCache = s.stepsCache) : At c d t :=
  ⟨by rw [w, h.w], by rw [all, h.all], by rw [done, h.done], by rw [x, h.x], by rw [y, h.y], by rw [bits, h.bits], by rw [wrong, h.wrong], h.size,
    by rw [cache]; exact h.cache⟩

/-- The pixel that comes next is the last one of these. -/
theorem push_last (c : Coding) (d : Decoded) (color : Color) : (d.push c color).pixels[d.pixels.size]! = color := by
  simp [Decoded.push]

theorem push_before (c : Coding) (d : Decoded) (color : Color) {n : Nat} (h : n < d.pixels.size) : (d.push c color).pixels[n]! = d.pixels[n]! := by
  simp [Decoded.push, Array.getElem!_eq_getD, Array.getElem?_push, Nat.ne_of_lt h]

theorem push_size (c : Coding) (d : Decoded) (color : Color) : (d.push c color).pixels.size = d.pixels.size + 1 := by
  simp [Decoded.push]

theorem copy_before (c : Coding) (distance : Nat) : ∀ (length : Nat) (d : Decoded) {n : Nat}, n < d.pixels.size → (d.copy c distance length).pixels[n]! = d.pixels[n]! := by
  intro length
  induction length with
  | zero => intro d n _; rfl
  | succ length ih =>
    intro d n h
    rw [Decoded.copy, ih _ (by rw [push_size]; omega), push_before c d _ h]

/-- One pixel of a copy, with p behind it -/
theorem copy_eq (any : Any) (s p : State) (v there : Nat) (hp : stepsPush any s v there = p) (fits : p.steps.copied + 1 < 2 ^ 32) :
    stepsCopy any s v there = { p with steps := { p.steps with copied := p.steps.copied + 1, part := if p.steps.copied + 1 = p.steps.count then 0 else p.steps.part } } := by
  have fits := Nat.mod_eq_of_lt fits
  unfold stepsCopy
  rw [hp]
  generalize (2 : Nat) ^ 32 = most at fits ⊢
  by_cases e : p.steps.copied + 1 = p.steps.count
  · simp only [fits, beq_iff_eq, ite_eq_left e]
  · simp only [fits, beq_iff_eq, ite_eq_right e]

theorem copy_step {c : Coding} (small : Small c) (any : Any) (behind picture : Nat → Nat) (f : File) (distance n : Nat) (one : 1 ≤ distance) {d : Decoded} {s : State}
    (h : At c d s) (part : s.steps.part = 5) (left : s.steps.copied + (n + 1) = s.steps.count) (few : s.steps.count < 2 ^ 32) (far : s.steps.distance = distance)
    (inside : distance ≤ d.pixels.size) (fits : d.pixels.size + (n + 1) ≤ c.w * c.h) (begins : Begins picture (d.copy c distance (n + 1))) :
    ∃ t, Reaches any c behind picture f s t ∧ At c (d.push c d.pixels[d.pixels.size - distance]!) t ∧ t.steps.part = (if n = 0 then 0 else 5) ∧
      t.steps.copied = s.steps.copied + 1 ∧ t.steps.count = s.steps.count ∧ t.steps.distance = distance ∧ t.steps.«at» = s.steps.«at» := by
  have size := copy_size c d distance
  have source : picture (s.steps.done - s.steps.distance) = argb d.pixels[d.pixels.size - distance]! := by
    rw [h.done, far, begins _ (by rw [size]; omega), colorAt, copy_before c distance _ d (by omega)]
  have there : picture s.steps.done = argb d.pixels[d.pixels.size - distance]! := by
    rw [h.done, begins _ (by rw [size]; omega), colorAt, Decoded.copy, copy_before c distance _ _ (by rw [push_size]; omega), push_last]
  generalize hv : d.pixels[d.pixels.size - distance]! = v at source there ⊢
  have now := push_at small (any := any) h (by omega) v
  obtain ⟨k1, k2, k3, k4, k5⟩ := push_keeps small any h (by omega) (argb v)
  have first : step any c behind picture f s = .ok (stepsCopy any s (argb v) (argb v)) := by
    rw [step, ite_eq_left part, source, there]; rfl
  generalize hp : stepsPush any s (argb v) (argb v) = p at now k1 k2 k3 k4 k5
  rw [copy_eq any s p _ _ hp (by omega)] at first
  refine ⟨_, .one first, now.other rfl rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, k3, k4.trans far, k1⟩
  · show (if p.steps.copied + 1 = p.steps.count then 0 else p.steps.part) = _
    rw [k2, part]
    by_cases e : n = 0
    · rw [ite_eq_left e, ite_eq_left (by omega)]
    · rw [ite_eq_right e, ite_eq_right (by omega)]
  · show p.steps.copied + 1 = _
    rw [k5]

/-- All pixels of a copy -/
theorem copy_reaches {c : Coding} (small : Small c) (any : Any) (behind picture : Nat → Nat) (f : File) (distance : Nat) (one : 1 ≤ distance) :
    ∀ (n : Nat) (d : Decoded) (s : State), At c d s → s.steps.part = 5 → s.steps.copied + (n + 1) = s.steps.count → s.steps.count < 2 ^ 32 → s.steps.distance = distance →
      distance ≤ d.pixels.size → d.pixels.size + (n + 1) ≤ c.w * c.h → Begins picture (d.copy c distance (n + 1)) →
      ∃ t, Reaches any c behind picture f s t ∧ At c (d.copy c distance (n + 1)) t ∧ t.steps.part = 0 ∧ t.steps.«at» = s.steps.«at» := by
  intro n
  induction n with
  | zero =>
    intro d s h part left few far inside fits begins
    obtain ⟨t, t1, t2, t3, _, _, _, t7⟩ := copy_step small any behind picture f distance 0 one h part left few far inside fits begins
    exact ⟨t, t1, t2, t3, t7⟩
  | succ n ih =>
    intro d s h part left few far inside fits begins
    obtain ⟨t, t1, t2, t3, t4, t5, t6, t7⟩ := copy_step small any behind picture f distance (n + 1) one h part left few far inside fits begins
    obtain ⟨u, u1, u2, u3, u4⟩ := ih _ t t2 (by rw [t3, ite_eq_right (by omega)]) (by omega) (by omega) t6 (by rw [push_size]; omega) (by rw [push_size]; omega) begins
    exact ⟨u, t1.trans u1, u2, u3, u4.trans t7⟩

theorem distance_positive (w code : Nat) (_ : 1 ≤ code) : 1 ≤ distanceOf w code := by
  unfold distanceOf
  split
  · omega
  · simp only; omega

/-! What a codeword changes, for each of the five codes -/

theorem green_literal (any : Any) (s : State) (a size b there near : Nat) (part : s.steps.part = 0) (h : a < 256) :
    stepsSymbol any s a size b there near =
      { s with steps := { s.steps with «at» := (s.steps.«at» + size) % 2 ^ 32, color := (a <<< 8) % 2 ^ 32, part := 1 } } := by
  simp [stepsSymbol, stepsGreen, part, h]

/-- These only look at the symbol. -/
theorem extra_any (any : Any) (s t : State) (p : Nat) : stepsExtra any t p = stepsExtra any s p := by unfold stepsExtra; rfl
theorem number_any (any : Any) (s t : State) (p b : Nat) : stepsNumber any t p b = stepsNumber any s p b := by unfold stepsNumber stepsExtra; rfl

theorem green_length (any : Any) (s : State) (a size b there near : Nat) (part : s.steps.part = 0) (h : 256 ≤ a) (h' : a < 280) :
    stepsSymbol any s a size b there near =
      { s with steps := { s.steps with
          «at» := ((s.steps.«at» + size) % 2 ^ 32 + stepsExtra any s (a - 256)) % 2 ^ 32
          count := stepsNumber any s (a - 256) b
          copied := 0
          part := 4 } } := by
  have e : a % 256 = a - 256 := by omega
  have n : decide (a < 256) = false := by simp; omega
  have m : decide (a < 280) = true := by simp; omega
  unfold stepsSymbol stepsGreen
  simp only [extra_any any s, number_any any s, e, n, m]
  generalize stepsExtra any s (a - 256) = extra
  generalize stepsNumber any s (a - 256) b = number
  generalize (2 : Nat) ^ 32 = most
  simp only [part, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false]

theorem green_cached (any : Any) (s : State) (a size b there near : Nat) (part : s.steps.part = 0) (h : 280 ≤ a) :
    stepsSymbol any s a size b there near =
      stepsPush any { s with steps := { s.steps with «at» := (s.steps.«at» + size) % 2 ^ 32 } } (s.stepsCache a) there := by
  have n : decide (a < 256) = false := by simp; omega
  have m : decide (a < 280) = false := by simp; omega
  unfold stepsSymbol stepsGreen
  generalize (s.steps.«at» + size) % 2 ^ 32 = place
  simp only [part, beq_self_eq_true, ite_true, n, m, Bool.false_eq_true, ite_false]

theorem red_step (any : Any) (s : State) (a size b there near : Nat) (part : s.steps.part = 1) : stepsSymbol any s a size b there near =
    { s with steps := { s.steps with «at» := (s.steps.«at» + size) % 2 ^ 32, color := s.steps.color ||| (a <<< 16) % 2 ^ 32, part := 2 } } := by
  simp [stepsSymbol, part]

theorem blue_step (any : Any) (s : State) (a size b there near : Nat) (part : s.steps.part = 2) : stepsSymbol any s a size b there near =
    { s with steps := { s.steps with «at» := (s.steps.«at» + size) % 2 ^ 32, color := s.steps.color ||| a, part := 3 } } := by
  simp [stepsSymbol, part]

theorem alpha_step (any : Any) (s : State) (a size b there near : Nat) (part : s.steps.part = 3) : stepsSymbol any s a size b there near =
    let p := stepsPush any { s with steps := { s.steps with «at» := (s.steps.«at» + size) % 2 ^ 32 } } (s.steps.color ||| (a <<< 24) % 2 ^ 32) there
    { p with steps := { p.steps with part := 0 } } := by
  simp [stepsSymbol, part]

/-- The nearby pixels have their own numbers, and `far` is how far away they are. -/
theorem distance_step (any : Any) (s : State) (a size b there w : Nat) (part : s.steps.part = 4) (small : stepsNumber any s a b < 2 ^ 32)
    (inside : distanceOf w (stepsNumber any s a b) ≤ s.steps.done) (fits : s.steps.done + s.steps.count ≤ s.steps.all) (all : s.steps.all < 2 ^ 32) :
    stepsSymbol any s a size b there (distanceOf w (stepsNumber any s a b)) =
      { s with steps := { s.steps with «at» := ((s.steps.«at» + size) % 2 ^ 32 + stepsExtra any s a) % 2 ^ 32, distance := distanceOf w (stepsNumber any s a b), part := 5 } } := by
  have far : (if (decide (stepsNumber any s a b > 120)) = true then (stepsNumber any s a b + (2 ^ 32 - 120)) % 2 ^ 32 else distanceOf w (stepsNumber any s a b)) =
      distanceOf w (stepsNumber any s a b) := by
    by_cases e : stepsNumber any s a b > 120
    · simp only [e, decide_true, ite_true, distanceOf]; omega
    · simp only [e, decide_false, Bool.false_eq_true, ite_false]
  have ok : (decide (distanceOf w (stepsNumber any s a b) > s.steps.done) || decide ((s.steps.done + s.steps.count) % 2 ^ 32 > s.steps.all)) = false := by simp; omega
  have p0 : ((4 : Int) == 0) = false := rfl
  have p1 : ((4 : Int) == 1) = false := rfl
  have p2 : ((4 : Int) == 2) = false := rfl
  have p3 : ((4 : Int) == 3) = false := rfl
  unfold stepsSymbol stepsDistance
  simp only [part, p0, p1, p2, p3, Bool.false_eq_true, ite_false, number_any any s, extra_any any s, far, ok]

/-- **Each symbol.** The program does what `readNext` does, if the picture begins with the pixels that are there then. -/
theorem next_reaches {c : Coding} (small : Small c) (any : Any) (behind picture : Nat → Nat) (f : File) (right : Right behind f) {d e : Decoded} {i j : Nat} {s : State}
    (h : readNext c d f i = .ok (e, j)) (hj : j < 2 ^ 32) (left : d.pixels.size < c.w * c.h) (begins : Begins picture e) (now : At c d s) (part : s.steps.part = 0)
    (hi : s.steps.«at» = i) : ∃ t, Reaches any c behind picture f s t ∧ At c e t ∧ t.steps.part = 0 ∧ t.steps.«at» = j ∧ e.pixels.size ≤ c.w * c.h := by
  have wide := small.all
  unfold readNext at h
  simp only at h
  obtain ⟨a, i1, ha, h⟩ := bind_ok h
  have a1 := read_forward f _ ha
  have green := small.green ha
  have most : cacheSize c.cacheBits ≤ 2 ^ 11 := by
    unfold cacheSize
    split
    · omega
    · exact Nat.pow_le_pow_right (by omega) small.cache
  have first := step_reads any c behind picture f s (a := a) (i := i1) (by rw [part]; decide) (by rw [part, hi, now.x, now.y]; exact ha)
  by_cases literal : a < 256
  · -- A literal
    simp only [literal, ite_true] at h
    obtain ⟨red, i2, h2, h⟩ := bind_ok h
    obtain ⟨blue, i3, h3, h⟩ := bind_ok h
    obtain ⟨alpha, i4, h4, h⟩ := bind_ok h
    have a2 := read_forward f _ h2
    have a3 := read_forward f _ h3
    have a4 := read_forward f _ h4
    have hr := small.red h2
    have hb := small.blue h3
    have hl := small.alpha h4
    have ends : (d.push c ⟨red.toUInt8, a.toUInt8, blue.toUInt8, alpha.toUInt8⟩, i4) = (e, j) := by injection h
    injection ends with same place
    subst same place
    rw [green_literal any s a _ _ _ _ part literal] at first
    have at1 : (s.steps.«at» + (i1 - s.steps.«at»)) % 2 ^ 32 = i1 := by omega
    rw [at1] at first
    generalize hs1 : ({ s with steps := { s.steps with «at» := i1, color := (a <<< 8) % 2 ^ 32, part := 1 } } : State) = s1 at first
    have now1 : At c d s1 := by subst hs1; exact now.other rfl rfl rfl rfl rfl rfl rfl rfl
    have second := step_reads any c behind picture f s1 (a := red) (i := i2) (by subst hs1; exact (by decide : (1 : Int) ≠ 5))
      (by rw [now1.x, now1.y]; subst hs1; exact h2)
    rw [red_step any s1 _ _ _ _ _ (by subst hs1; rfl)] at second
    have at2 : (s1.steps.«at» + (i2 - s1.steps.«at»)) % 2 ^ 32 = i2 := by have : s1.steps.«at» = i1 := by subst hs1; rfl
                                                                          omega
    rw [at2] at second
    generalize hs2 : ({ s1 with steps := { s1.steps with «at» := i2, color := s1.steps.color ||| (red <<< 16) % 2 ^ 32, part := 2 } } : State) = s2 at second
    have now2 : At c d s2 := by subst hs2; exact now1.other rfl rfl rfl rfl rfl rfl rfl rfl
    have third := step_reads any c behind picture f s2 (a := blue) (i := i3) (by subst hs2; exact (by decide : (2 : Int) ≠ 5))
      (by rw [now2.x, now2.y]; subst hs2; exact h3)
    rw [blue_step any s2 _ _ _ _ _ (by subst hs2; rfl)] at third
    have at3 : (s2.steps.«at» + (i3 - s2.steps.«at»)) % 2 ^ 32 = i3 := by have : s2.steps.«at» = i2 := by subst hs2; rfl
                                                                          omega
    rw [at3] at third
    generalize hs3 : ({ s2 with steps := { s2.steps with «at» := i3, color := s2.steps.color ||| blue, part := 3 } } : State) = s3 at third
    have now3 : At c d s3 := by subst hs3; exact now2.other rfl rfl rfl rfl rfl rfl rfl rfl
    have fourth := step_reads any c behind picture f s3 (a := alpha) (i := i4) (by subst hs3; exact (by decide : (3 : Int) ≠ 5))
      (by rw [now3.x, now3.y]; subst hs3; exact h4)
    rw [alpha_step any s3 _ _ _ _ _ (by subst hs3; rfl)] at fourth
    have at4 : (s3.steps.«at» + (i4 - s3.steps.«at»)) % 2 ^ 32 = i4 := by have : s3.steps.«at» = i3 := by subst hs3; rfl
                                                                          omega
    have color : s3.steps.color ||| (alpha <<< 24) % 2 ^ 32 = argb ⟨red.toUInt8, a.toUInt8, blue.toUInt8, alpha.toUInt8⟩ := by
      rw [← parts_color a red blue alpha literal hr hb hl]; subst hs3 hs2 hs1; rfl
    have there : picture s3.steps.done = argb ⟨red.toUInt8, a.toUInt8, blue.toUInt8, alpha.toUInt8⟩ := by
      rw [now3.done, begins _ (by rw [push_size]; omega), colorAt, push_last]
    simp only [at4, color, there] at fourth
    have placed : At c d { s3 with steps := { s3.steps with «at» := i4 } } := now3.other rfl rfl rfl rfl rfl rfl rfl rfl
    have now4 := push_at small (any := any) placed left
      ⟨red.toUInt8, a.toUInt8, blue.toUInt8, alpha.toUInt8⟩
    obtain ⟨k1, _⟩ := push_keeps small any placed left (argb ⟨red.toUInt8, a.toUInt8, blue.toUInt8, alpha.toUInt8⟩)
    exact ⟨_, (Reaches.one first).trans ((Reaches.one second).trans ((Reaches.one third).trans (.one fourth))), now4.other rfl rfl rfl rfl rfl rfl rfl rfl, rfl, k1,
      by rw [push_size]; omega⟩
  · simp only [literal, ite_false] at h
    by_cases length : a < 256 + 24
    · -- A copy
      simp only [length, ite_true] at h
      obtain ⟨n, i2, h2, h⟩ := bind_ok h
      obtain ⟨b, i3, h3, h⟩ := bind_ok h
      obtain ⟨far, i4, h4, h⟩ := bind_ok h
      obtain ⟨inside, h⟩ := rule_ok h
      obtain ⟨fits, h⟩ := rule_ok h
      have ends : (d.copy c (distanceOf c.w far) n, i4) = (e, j) := by injection h
      injection ends with same place
      subst same place
      have one := readValue_positive (a - 256) f i1 _ h2
      have far1 := readValue_positive b f i3 _ h4
      simp only at one far1
      have inside : distanceOf c.w far ≤ d.pixels.size := by simpa using inside
      have fits : d.pixels.size + n ≤ c.w * c.h := by simpa using fits
      have hb := small.distance h3
      obtain ⟨v1, e1⟩ := value_ok right any s (by omega) h2
      obtain ⟨v2, e2⟩ := value_ok right any s hb h4
      have a3 := read_forward f _ h3
      rw [green_length any s a _ _ _ _ part (by omega) length] at first
      have at1 : ((s.steps.«at» + (i1 - s.steps.«at»)) % 2 ^ 32 + stepsExtra any s (a - 256)) % 2 ^ 32 = i2 := by omega
      rw [at1, ← v1] at first
      generalize hs1 : ({ s with steps := { s.steps with «at» := i2, count := n, copied := 0, part := 4 } } : State) = s1 at first
      have now1 : At c d s1 := by subst hs1; exact now.other rfl rfl rfl rfl rfl rfl rfl rfl
      have second := step_reads any c behind picture f s1 (a := b) (i := i3) (by subst hs1; exact (by decide : (4 : Int) ≠ 5))
        (by rw [now1.x, now1.y]; subst hs1; exact h3)
      have number : stepsNumber any s1 b (behind i3) = far := (number_any any s s1 b _).trans v2.symm
      have farther : far < 2 ^ 32 := by
        rw [v2, number_eq any s b _ hb]
        split
        · omega
        · have pow : 2 ^ ((b - 2) / 2) ≤ 2 ^ 18 := Nat.pow_le_pow_right (by omega) (by omega)
          have less := Nat.mod_lt (behind i3) (Nat.two_pow_pos ((b - 2) / 2))
          have : (2 + b % 2) * 2 ^ ((b - 2) / 2) ≤ 3 * 2 ^ 18 := Nat.mul_le_mul (by omega) pow
          omega
      rw [distance_step any s1 b _ _ _ c.w (by subst hs1; rfl) (by rw [number]; exact farther) (by rw [number, now1.done]; exact inside)
        (by rw [now1.done, now1.all]; subst hs1; exact fits) (by rw [now1.all]; omega), number] at second
      have at2 : ((s1.steps.«at» + (i3 - s1.steps.«at»)) % 2 ^ 32 + stepsExtra any s1 b) % 2 ^ 32 = i4 := by
        have : s1.steps.«at» = i2 := by subst hs1; rfl
        have := extra_any any s s1 b
        omega
      rw [at2] at second
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      obtain ⟨t, t1, t2, t3, t4⟩ := copy_reaches small any behind picture f (distanceOf c.w far) (distance_positive c.w far far1) m d _
        (now1.other (t := { s1 with steps := { s1.steps with «at» := i4, distance := distanceOf c.w far, part := 5 } }) rfl rfl rfl rfl rfl rfl rfl rfl) rfl
        (by subst hs1; exact Nat.zero_add _) (by subst hs1; exact (by omega : m + 1 < 2 ^ 32)) rfl inside fits begins
      exact ⟨t, (Reaches.one first).trans ((Reaches.one second).trans t1), t2, t3, t4, by rw [copy_size]; exact fits⟩
    · -- A color from the cache
      simp only [length, ite_false] at h
      have ends : (d.push c d.cache[a - (256 + 24)]!, i1) = (e, j) := by injection h
      injection ends with same place
      subst same place
      rw [green_cached any s a _ _ _ _ part (by omega)] at first
      have at1 : (s.steps.«at» + (i1 - s.steps.«at»)) % 2 ^ 32 = i1 := by omega
      have cached := now.cache (a - 280) (by rw [now.size]; omega)
      rw [show 280 + (a - 280) = a by omega] at cached
      have there : picture s.steps.done = argb d.cache[a - 280]! := by
        rw [now.done, begins _ (by rw [push_size]; omega), colorAt, push_last]
      rw [at1, there, cached] at first
      have placed : At c d { s with steps := { s.steps with «at» := i1 } } := now.other rfl rfl rfl rfl rfl rfl rfl rfl
      have now1 := push_at small (any := any) placed left d.cache[a - 280]!
      obtain ⟨k1, k2, _⟩ := push_keeps small any placed left (argb d.cache[a - 280]!)
      exact ⟨_, .one first, now1, k2.trans part, k1, by rw [push_size]; omega⟩

/-! ## All of them -/

theorem readBits_forward {n : Nat} {f : File} {i a j : Nat} (h : readBits n f i = .ok (a, j)) : i ≤ j := by
  have := (readBits_ok h).2
  omega

theorem value_forward {p : Nat} {f : File} {i a j : Nat} (h : readValue p f i = .ok (a, j)) : i ≤ j := by
  unfold readValue at h
  split at h
  · cases h; exact Nat.le_refl _
  · obtain ⟨b, k, hb, h⟩ := bind_ok h
    have := readBits_forward hb
    cases h
    exact this

/-- A symbol only adds pixels, and it stands behind the one before. -/
theorem next_keeps {c : Coding} {d e : Decoded} {f : File} {i j : Nat} (h : readNext c d f i = .ok (e, j)) :
    i ≤ j ∧ d.pixels.size ≤ e.pixels.size ∧ ∀ n, n < d.pixels.size → e.pixels[n]! = d.pixels[n]! := by
  unfold readNext at h
  simp only at h
  obtain ⟨a, i1, ha, h⟩ := bind_ok h
  have a1 := read_forward f _ ha
  split at h
  · obtain ⟨red, i2, h2, h⟩ := bind_ok h
    obtain ⟨blue, i3, h3, h⟩ := bind_ok h
    obtain ⟨alpha, i4, h4, h⟩ := bind_ok h
    have a2 := read_forward f _ h2
    have a3 := read_forward f _ h3
    have a4 := read_forward f _ h4
    cases h
    exact ⟨by omega, by rw [push_size]; omega, fun n hn => push_before c d _ hn⟩
  · split at h
    · obtain ⟨n, i2, h2, h⟩ := bind_ok h
      obtain ⟨b, i3, h3, h⟩ := bind_ok h
      obtain ⟨far, i4, h4, h⟩ := bind_ok h
      obtain ⟨_, h⟩ := rule_ok h
      obtain ⟨_, h⟩ := rule_ok h
      have a2 := value_forward h2
      have a3 := read_forward f _ h3
      have a4 := value_forward h4
      cases h
      exact ⟨by omega, by rw [copy_size]; omega, fun n hn => copy_before c _ _ d hn⟩
    · cases h
      exact ⟨a1, by rw [push_size]; omega, fun n hn => push_before c d _ hn⟩

theorem rest_keeps (c : Coding) (f : File) : ∀ (steps : Nat) (d e : Decoded) (i j : Nat), readRest c steps d f i = .ok (e, j) →
    i ≤ j ∧ d.pixels.size ≤ e.pixels.size ∧ ∀ n, n < d.pixels.size → e.pixels[n]! = d.pixels[n]! := by
  intro steps
  induction steps with
  | zero => intro d e i j h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩
  | succ steps ih =>
    intro d e i j h
    unfold readRest at h
    split at h
    · obtain ⟨m, k, hm, h⟩ := bind_ok h
      obtain ⟨a1, a2, a3⟩ := next_keeps hm
      obtain ⟨b1, b2, b3⟩ := ih m e k j h
      exact ⟨by omega, by omega, fun n hn => by rw [b3 n (by omega), a3 n hn]⟩
    · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl⟩

theorem rest_reaches {c : Coding} (small : Small c) (any : Any) (behind picture : Nat → Nat) (f : File) (right : Right behind f) :
    ∀ (steps : Nat) (d e : Decoded) (i j : Nat) (s : State), readRest c steps d f i = .ok (e, j) → j < 2 ^ 32 → c.w * c.h ≤ d.pixels.size + steps →
      d.pixels.size ≤ c.w * c.h → Begins picture e → At c d s → s.steps.part = 0 → s.steps.«at» = i →
      ∃ t, Reaches any c behind picture f s t ∧ At c e t ∧ t.steps.part = 0 ∧ t.steps.«at» = j ∧ e.pixels.size = c.w * c.h := by
  intro steps
  induction steps with
  | zero =>
    intro d e i j s h _ enough most _ now part hi
    cases h
    exact ⟨s, ⟨0, rfl⟩, now, part, hi, by omega⟩
  | succ steps ih =>
    intro d e i j s h hj enough most begins now part hi
    unfold readRest at h
    split at h
    · next left =>
      obtain ⟨m, k, hm, h⟩ := bind_ok h
      obtain ⟨b1, b2, b3⟩ := rest_keeps c f steps m e k j h
      have grows := readNext_grows c d left f i _ hm
      obtain ⟨t, t1, t2, t3, t4, t5⟩ := next_reaches small any behind picture f right hm (by omega) left
        (fun n hn => by rw [begins n (by omega), colorAt, colorAt, b3 n hn]) now part hi
      obtain ⟨u, u1, u2⟩ := ih m e k j t h hj (by simp only at grows; omega) t5 begins t2 t3 t4
      exact ⟨u, t1.trans u1, u2⟩
    · next done =>
      cases h
      exact ⟨s, ⟨0, rfl⟩, now, part, hi, by omega⟩

/-- **The whole picture.** If `readPixels` gives a picture, the program accepts it: it gets to the last pixel and to the same bit,
    and nothing is wrong. The cache has to be empty before. -/
theorem reads_picture {c : Coding} (small : Small c) (any : Any) (behind : Nat → Nat) (f : File) (right : Right behind f) {i j : Nat} {g : Grid Color}
    (h : readPixels c f i = .ok (g, j)) (hj : j < 2 ^ 32) (s : State) (empty : ∀ k, k < cacheSize c.cacheBits → s.stepsCache (280 + k) = 0) :
    ∃ t, Reaches any c behind (fun n => argb g.values[n]!) f (stepsBegin any s i c.w (c.w * c.h) c.cacheBits) t ∧
      t.steps.wrong = 0 ∧ t.steps.done = c.w * c.h ∧ t.steps.part = 0 ∧ t.steps.«at» = j := by
  unfold readPixels at h
  obtain ⟨d, k, hd, h⟩ := bind_ok h
  cases h
  have wide := small.all
  have start : At c ⟨#[], .replicate (cacheSize c.cacheBits) ⟨0, 0, 0, 0⟩⟩ (stepsBegin any s i c.w (c.w * c.h) c.cacheBits) := by
    refine ⟨rfl, rfl, rfl, ?_, ?_, rfl, rfl, by simp, ?_⟩
    · simp [stepsBegin]
    · simp [stepsBegin]
    · intro k hk
      simp only [Array.size_replicate] at hk
      simp only [stepsBegin, empty k hk]
      simp [hk, argb]
  have full : d.pixels.size = c.w * c.h := by
    have := readRest_full c (c.w * c.h) ⟨#[], .replicate (cacheSize c.cacheBits) ⟨0, 0, 0, 0⟩⟩ (by simp) (by simp) f i _ hd
    simpa using this
  obtain ⟨t, t1, t2, t3, t4, _⟩ := rest_reaches small any behind (fun n => argb (Grid.make c.w c.h fun x y => d.pixels[y * c.w + x]!).values[n]!) f right (c.w * c.h) _ d i _ _ hd hj
    (by simp) (by simp) (by
      intro n hn
      have : n < c.w * c.h := by omega
      have back : n / c.w * c.w + n % c.w = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n c.w
      simp [Grid.make, colorAt, this, back]) start rfl rfl
  exact ⟨t, t1, t2.wrong, by rw [t2.done, full], t3, t4⟩

end Kotsubu.Spec.Vp8l.Steps
