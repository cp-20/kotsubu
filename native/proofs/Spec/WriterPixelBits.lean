import Spec.WriterPlain
import Spec.WriterWritten

/-! # The bits of the pixels

write_pixels() writes four codewords for each pixel: for green, red, blue and alpha. WriterPlain.lean says how many bits these are.
Here is where each of them is, and that nothing else in memory changes. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8lPlanPlain (lengths)

/-- From bit p on, there are the codewords for this rest of a pixel. -/
def PixelAt (codes : Nat → Nat → Nat) (v : Nat → Bool) (p r : Nat) : Prop :=
  Holds v p (codes 0 (r >>> 8 &&& 255) >>> 16) (codes 0 (r >>> 8 &&& 255) &&& 65535) ∧
  Holds v (p + codes 0 (r >>> 8 &&& 255) >>> 16) (codes 1 (r >>> 16 &&& 255) >>> 16) (codes 1 (r >>> 16 &&& 255) &&& 65535) ∧
  Holds v (p + codes 0 (r >>> 8 &&& 255) >>> 16 + codes 1 (r >>> 16 &&& 255) >>> 16) (codes 2 (r >>> 0 &&& 255) >>> 16) (codes 2 (r >>> 0 &&& 255) &&& 65535) ∧
  Holds v (p + codes 0 (r >>> 8 &&& 255) >>> 16 + codes 1 (r >>> 16 &&& 255) >>> 16 + codes 2 (r >>> 0 &&& 255) >>> 16) (codes 3 (r >>> 24 &&& 255) >>> 16) (codes 3 (r >>> 24 &&& 255) &&& 65535)

theorem Holds.moved {v w : Nat → Bool} {p c x n k : Nat} (h : Holds v p c x) (same : ∀ i < n, w (k + i) = v i) (inside : p + c ≤ n) : Holds w (k + p) c x := fun j hj => by
  rw [show k + p + j = k + (p + j) by omega, same (p + j) (by omega)]; exact h j hj

theorem PixelAt.moved {codes : Nat → Nat → Nat} {v w : Nat → Bool} {p r n k : Nat} (h : PixelAt codes v p r) (same : ∀ i < n, w (k + i) = v i)
    (inside : p + bitsOf (fun c v => codes c v >>> 16) r ≤ n) : PixelAt codes w (k + p) r := by
  obtain ⟨a, b, c, d⟩ := h
  simp only [bitsOf] at inside
  refine ⟨a.moved same (by omega), ?_, ?_, ?_⟩
  · have := b.moved (k := k) same (by omega); rw [show ∀ x, k + (p + x) = k + p + x from fun x => by omega] at this; exact this
  · have := c.moved (k := k) same (by omega); rw [show ∀ x y, k + (p + x + y) = k + p + x + y from fun x y => by omega] at this; exact this
  · have := d.moved (k := k) same (by omega); rw [show ∀ x y z, k + (p + x + y + z) = k + p + x + y + z from fun x y z => by omega] at this; exact this

/-- Nothing in front of this place changed, and no other array. -/
def Kept (start : Pointer) (before after : Memory) : Prop := ∀ b i, (b ≠ start.block ∨ i < start.place) → after b i = before b i

theorem Kept.spill {start : Pointer} {before memory : Memory} {b : Bits} (h : Kept start before memory) (block : b.out.block = start.block) (behind : start.place ≤ b.out.place) :
    Kept start before (spill memory b).1 := fun c i outside => by
  show (if c = b.out.block ∧ b.out.place ≤ i ∧ i < b.out.place + ((8 : Nat) : Int) then _ else memory c i) = before c i
  rw [if_neg]
  · exact h c i outside
  · rintro ⟨e, low, -⟩
    rcases outside with o | o
    · exact o (e.trans block)
    · omega

theorem Wrote.where_ {start : Pointer} {memory : Memory} {b : Bits} {n : Nat} {v : Nat → Bool} (is : Wrote start memory b n v) : b.out.block = start.block ∧ start.place ≤ b.out.place := by
  obtain ⟨k, block, place, -⟩ := is
  exact ⟨block, by omega⟩

/-- Each codeword of these values fits into its bits, of which there are at most 15. -/
def Short (codes : Nat → Nat → Nat) (r : Nat) : Prop := ∀ c < 4, ∀ s : Nat, (c = 0 ∧ s = 8 ∨ c = 1 ∧ s = 16 ∨ c = 2 ∧ s = 0 ∨ c = 3 ∧ s = 24) →
  codes c (r >>> s &&& 255) >>> 16 ≤ 15 ∧ codes c (r >>> s &&& 255) &&& 65535 < 2 ^ (codes c (r >>> s &&& 255) >>> 16)

namespace WritePixels

open CountRow (shift0 shift1 shift2 shift3)

/-- One pixel -/
theorem step_bits {s : State} {fuel stride at' x n : Nat} {pixels : Nat → Nat} {start : Pointer} {before : Memory} {v : Nat → Bool} (wrote : Wrote start s.memory s.b n v) (kept : Kept start before s.memory)
    (used : s.b.used ≤ 7) (short : Short s.p.codes (restOf pixels stride at' x))
    (now : s.x = x) (far : s.stride = stride) (begin : s.«at» = at') (row : s.row = (⟨pixels, 0⟩ : View).move ((at' : Nat) : Int)) :
    ∃ v', Wrote start (step1 fuel s).memory (step1 fuel s).b (n + bitsOf (fun c v => s.p.codes c v >>> 16) (restOf pixels stride at' x)) v' ∧ Kept start before (step1 fuel s).memory ∧
      (step1 fuel s).b.used ≤ 7 ∧ (∀ i < n, v' i = v i) ∧ PixelAt s.p.codes v' n (restOf pixels stride at' x) := by
  have rest : lessNear (s.row.move s.x) s.stride s.x ((decide (s.«at» > 0)).toNat : Int) = restOf pixels stride at' x := by rw [now, far, begin, row]; rfl
  simp only [step1, rest, shift0, shift1, shift2, shift3, codeAt]
  generalize restOf pixels stride at' x = r at short
  obtain ⟨h0, f0⟩ := short 0 (by omega) 8 (by omega)
  obtain ⟨h1, f1⟩ := short 1 (by omega) 16 (by omega)
  obtain ⟨h2, f2⟩ := short 2 (by omega) 0 (by omega)
  obtain ⟨h3, f3⟩ := short 3 (by omega) 24 (by omega)
  simp only [bitsOf, PixelAt]
  generalize s.p.codes 0 (r >>> 8 &&& 255) = g at h0 f0 ⊢
  generalize s.p.codes 1 (r >>> 16 &&& 255) = e at h1 f1 ⊢
  generalize s.p.codes 2 (r >>> 0 &&& 255) = b at h2 f2 ⊢
  generalize s.p.codes 3 (r >>> 24 &&& 255) = a at h3 f3 ⊢
  have w1 := wrote.put f0 (by omega)
  have u1 : (put s.b (g &&& 65535) (g >>> 16)).used = s.b.used + g >>> 16 := put_used (by omega)
  have w2 := w1.put f1 (by omega)
  have u2 : (put (put s.b (g &&& 65535) (g >>> 16)) (e &&& 65535) (e >>> 16)).used = s.b.used + g >>> 16 + e >>> 16 := by rw [put_used (by omega), u1]
  generalize put (put s.b (g &&& 65535) (g >>> 16)) (e &&& 65535) (e >>> 16) = b2 at u2 w2 ⊢
  have w3 := w2.spill (by omega)
  have k3 := kept.spill w2.where_.1 w2.where_.2
  have u3 := spill_used s.memory b2
  generalize spill s.memory b2 = c at u3 w3 k3 ⊢
  have w4 := w3.put f2 (by omega)
  have u4 : (put c.2 (b &&& 65535) (b >>> 16)).used = c.2.used + b >>> 16 := put_used (by omega)
  have w5 := w4.put f3 (by omega)
  have u5 : (put (put c.2 (b &&& 65535) (b >>> 16)) (a &&& 65535) (a >>> 16)).used = c.2.used + b >>> 16 + a >>> 16 := by rw [put_used (by omega), u4]
  generalize put (put c.2 (b &&& 65535) (b >>> 16)) (a &&& 65535) (a >>> 16) = b5 at u5 w5 ⊢
  have w6 := w5.spill (by omega)
  have k6 := k3.spill w5.where_.1 w5.where_.2
  have u6 := spill_used c.1 b5
  generalize spill c.1 b5 = d at u6 w6 k6 ⊢
  refine ⟨_, by rw [show n + (g >>> 16 + e >>> 16 + b >>> 16 + a >>> 16) = n + g >>> 16 + e >>> 16 + b >>> 16 + a >>> 16 by omega]; exact w6, k6, by omega, fun i hi => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [behind, show i < n + g >>> 16 + e >>> 16 + b >>> 16 by omega, show i < n + g >>> 16 + e >>> 16 by omega, show i < n + g >>> 16 by omega, hi, if_true]
  · exact (((Holds.new _ _ _ _).keep (Nat.le_refl _) _).keep (by omega) _).keep (by omega) _
  · exact ((Holds.new _ _ _ _).keep (Nat.le_refl _) _).keep (by omega) _
  · exact (Holds.new _ _ _ _).keep (Nat.le_refl _) _
  · exact Holds.new _ _ _ _

/-- **All bits of these pixels, each at its place.** The result is the number of complete bytes. -/
theorem wrote_bits {a : State} {stride at' first last n fuel : Nat} {start : Pointer} {v : Nat → Bool} (wrote : Wrote start a.memory a.b n v) (used : a.b.used ≤ 7)
    (short : ∀ x, first ≤ x → x < last → Short a.p.codes (restOf a.pixels stride at' x))
    (now : a.x = first) (stop : a.«end» = last) (less : first ≤ last) (far : a.stride = stride) (begin : a.«at» = at') (enough : last - first ≤ fuel) :
    ∃ v' m, Wrote start (run fuel a).memory (run fuel a).b m v' ∧ Kept start a.memory (run fuel a).memory ∧ (run fuel a).b.used ≤ 7 ∧ (∀ i < n, v' i = v i) ∧
      m + rowBits (lengths a.p) a.pixels stride at' first = n + rowBits (lengths a.p) a.pixels stride at' last ∧
      (∀ x p, first ≤ x → x < last → p + rowBits (lengths a.p) a.pixels stride at' first = n + rowBits (lengths a.p) a.pixels stride at' x → PixelAt a.p.codes v' p (restOf a.pixels stride at' x)) ∧
      (run fuel a).result = ((run fuel a).b.out.place - a.b.out.place).toNat % 2 ^ 32 := by
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => s.p = a.p ∧ s.stride = stride ∧ s.«at» = at' ∧ s.row = (⟨a.pixels, 0⟩ : View).move ((at' : Nat) : Int) ∧ s.«end» = last ∧ s.start = a.b.out ∧ s.b.used ≤ 7 ∧
      ∃ (x m : Nat) (v' : Nat → Bool), s.x = x ∧ first ≤ x ∧ x ≤ last ∧ Wrote start s.memory s.b m v' ∧ Kept start a.memory s.memory ∧ (∀ i < n, v' i = v i) ∧ a.b.out.place ≤ s.b.out.place ∧
        m + rowBits (lengths a.p) a.pixels stride at' first = n + rowBits (lengths a.p) a.pixels stride at' x ∧ n ≤ m ∧
        ∀ y p, first ≤ y → y < x → p + rowBits (lengths a.p) a.pixels stride at' first = n + rowBits (lengths a.p) a.pixels stride at' y → PixelAt a.p.codes v' p (restOf a.pixels stride at' y))
    (fun s => (s.«end» - s.x).toNat) (by
    rintro s ⟨sp, far, begin, row, stop, first', used, x, m, w, now, low, high, there, kept, old, place, sum, grew, each⟩ go
    simp only [more1, decide_eq_true_eq] at go
    have lt : x < last := by omega
    obtain ⟨w', there', kept', used', old', here⟩ := step_bits (fuel := fuel) (pixels := a.pixels) (before := a.memory) there kept used (by rw [sp]; exact short x low lt) now far begin row
    have further : s.b.out.place ≤ (step1 fuel s).b.out.place := by
      obtain ⟨k, -, p1, e1, -⟩ := there
      obtain ⟨k', -, p2, e2, -⟩ := there'
      omega
    have up : (step1 fuel s).x = s.x + 1 := rfl
    have same : (step1 fuel s).p = s.p ∧ (step1 fuel s).stride = s.stride ∧ (step1 fuel s).«at» = s.«at» ∧ (step1 fuel s).row = s.row ∧ (step1 fuel s).«end» = s.«end» ∧
      (step1 fuel s).start = s.start := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := same
    rw [sp] at there' here
    have next : rowBits (lengths a.p) a.pixels stride at' (x + 1) = rowBits (lengths a.p) a.pixels stride at' x + bitsOf (lengths a.p) (restOf a.pixels stride at' x) := rfl
    have bits : bitsOf (fun c v => a.p.codes c v >>> 16) (restOf a.pixels stride at' x) = bitsOf (lengths a.p) (restOf a.pixels stride at' x) := rfl
    rw [bits] at there'
    refine ⟨⟨s1.trans sp, s2.trans far, s3.trans begin, s4.trans row, s5.trans stop, s6.trans first', used', x + 1, _, w', by rw [up]; omega, by omega, by omega, there', kept',
      fun i hi => (old' i (by omega)).trans (old i hi), by omega, by omega, by omega, fun y p h1 h2 e => ?_⟩, by rw [up, s5]; omega⟩
    by_cases last' : y = x
    · subst last'
      obtain rfl : p = m := by omega
      exact here
    · have h := each y p h1 (by omega) e
      have grow : rowBits (lengths a.p) a.pixels stride at' (y + 1) ≤ rowBits (lengths a.p) a.pixels stride at' x := sumTo_small (by omega)
      have next' : rowBits (lengths a.p) a.pixels stride at' (y + 1) = rowBits (lengths a.p) a.pixels stride at' y + bitsOf (lengths a.p) (restOf a.pixels stride at' y) := rfl
      have bits' : bitsOf (fun c v => a.p.codes c v >>> 16) (restOf a.pixels stride at' y) = bitsOf (lengths a.p) (restOf a.pixels stride at' y) := rfl
      have := h.moved (w := w') (n := m) (k := 0) (fun i hi => by rw [Nat.zero_add]; exact old' i hi) (by rw [bits']; omega)
      rw [Nat.zero_add] at this; exact this) fuel
    { a with row := (⟨a.pixels, 0⟩ : View).move ((a.«at» : Nat) : Int), start := a.b.out }
    ⟨rfl, far, begin, by rw [← begin], stop, rfl, used, first, n, v, now, Nat.le_refl _, less, wrote, fun _ _ _ => rfl, fun _ _ => rfl, Int.le_refl _, rfl, Nat.le_refl _,
      fun y p h1 h2 _ => absurd h2 (by omega)⟩ (by (try simp only); omega)
  simp only [run]
  generalize loop fuel more1 (step1 fuel) _ = d at all ⊢
  obtain ⟨⟨-, -, -, -, stop', start', used', x, m, w, now', low, high, there, kept, old, place, sum, -, each⟩, over⟩ := all
  simp only [more1, decide_eq_false_iff_not] at over
  obtain rfl : x = last := by omega
  refine ⟨w, m, there, kept, used', old, sum, each, ?_⟩
  (try simp only); rw [start']; omega

end WritePixels

end Kotsubu.Spec.Writer.Followed
