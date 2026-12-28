import Spec.WriterPixelBits

/-! # The bits of the pixels in the output

WriterPixelBits.lean is about bits in an array. The simple way writes each piece of a row into the output, whose memory can move. Here
is what output.h promises about bytes, and then that all bits of all pixels are in the output, one behind the other. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8lPlanPlain (lengths)

/-- What output.h promises for each call. `bytes m o i` is byte i of all that was written so far, and `Fails` is what is true if there isn't enough memory. -/
structure Delivers (others : Given) (bytes : Memory → Output → Nat → Nat) (Fails : Prop) : Prop where
  write : ∀ c m o data n, ((others.outputWrite c m o data n).result ≠ 0 ∧ (others.outputWrite c m o data n).o.size = o.size + n ∧
      (∀ i < o.size, bytes (others.outputWrite c m o data n).memory (others.outputWrite c m o data n).o i = bytes m o i) ∧
      ∀ i < n, bytes (others.outputWrite c m o data n).memory (others.outputWrite c m o data n).o (o.size + i) = data i) ∨
    ((others.outputWrite c m o data n).result = 0 ∧ Fails)
  space : ∀ c m o n room, ((others.outputSpace c m o n room).result.null = false ∧ (others.outputSpace c m o n room).o.size = o.size ∧
      ∀ i < o.size, bytes (others.outputSpace c m o n room).memory (others.outputSpace c m o n room).o i = bytes m o i) ∨
    ((others.outputSpace c m o n room).result.null = true ∧ Fails)
  -- After writing only behind the place that output_space() gave, and no more than was asked for
  used : ∀ c m o n room, (others.outputSpace c m o n room).result.null = false → ∀ c' m' k, k ≤ n →
    Kept (others.outputSpace c m o n room).result (others.outputSpace c m o n room).memory m' →
    (others.outputUsed c' m' (others.outputSpace c m o n room).o k).o.size = (others.outputSpace c m o n room).o.size + k ∧
    (∀ i < (others.outputSpace c m o n room).o.size, bytes (others.outputUsed c' m' (others.outputSpace c m o n room).o k).memory (others.outputUsed c' m' (others.outputSpace c m o n room).o k).o i =
      bytes (others.outputSpace c m o n room).memory (others.outputSpace c m o n room).o i) ∧
    ∀ i < k, bytes (others.outputUsed c' m' (others.outputSpace c m o n room).o k).memory (others.outputUsed c' m' (others.outputSpace c m o n room).o k).o ((others.outputSpace c m o n room).o.size + i) =
      m' (others.outputSpace c m o n room).result.block ((others.outputSpace c m o n room).result.place + (i : Int))

/-- Behind `base` bytes there are n bits with these values. The last ones still wait. -/
def Sent (bytes : Nat → Nat) (size : Nat) (b : Bits) (base n : Nat) (v : Nat → Bool) : Prop :=
  ∃ k, size = base + k ∧ n = 8 * k + b.used ∧ (∀ i < 8 * k, (bytes (base + i / 8)).testBit (i % 8) = v i) ∧ ∀ i, b.bits.testBit i = (decide (i < b.used) && v (8 * k + i))

/-- The bits that wait are the first ones of a new piece. -/
theorem Sent.piece {bytes : Nat → Nat} {size base n : Nat} {b : Bits} {v : Nat → Bool} (h : Sent bytes size b base n v) (memory : Memory) (place : Pointer) :
    Wrote place memory { b with out := place } b.used (fun i => v (n - b.used + i)) := by
  obtain ⟨k, -, e, -, waits⟩ := h
  refine ⟨0, rfl, by simp, by simp, fun i hi => absurd hi (by omega), fun i => ?_⟩
  (try simp only)
  rw [waits i, show n - b.used + (8 * 0 + i) = 8 * k + i by omega]

/-- After it, they are behind the others. -/
theorem Sent.next {bytes bytes' : Nat → Nat} {size size' base n m k : Nat} {b b' : Bits} {v w : Nat → Bool} {place : Pointer} {memory : Memory} (h : Sent bytes size b base n v)
    (wrote : Wrote place memory b' m w) (first : ∀ i < b.used, w i = v (n - b.used + i)) (count : (k : Int) = b'.out.place - place.place) (is : size' = size + k)
    (old : ∀ i < size, bytes' i = bytes i) (new : ∀ i < k, bytes' (size + i) = memory place.block (place.place + (i : Int))) :
    Sent bytes' size' b' base (n - b.used + m) (fun i => if i < n - b.used then v i else w (i - (n - b.used))) ∧
      ∀ i < n, (fun i => if i < n - b.used then v i else w (i - (n - b.used))) i = v i := by
  obtain ⟨j, e1, e2, bits, waits⟩ := h
  obtain ⟨k', -, p, e3, bits', waits'⟩ := wrote
  obtain rfl : k' = k := by omega
  have n8 : n - b.used = 8 * j := by omega
  rw [n8] at first ⊢
  refine ⟨⟨j + k', by omega, by omega, fun i hi => ?_, fun i => ?_⟩, fun i hi => ?_⟩
  · show _ = if i < 8 * j then v i else w (i - 8 * j)
    by_cases low : i < 8 * j
    · rw [if_pos low, old _ (by omega)]; exact bits i low
    · rw [if_neg low, show base + i / 8 = size + (i / 8 - j) by omega, new _ (by omega)]
      have := bits' (i - 8 * j) (by omega)
      unfold bitFrom at this
      rw [show (i - 8 * j) / 8 = i / 8 - j by omega, show (i - 8 * j) % 8 = i % 8 by omega] at this
      exact this
  · rw [waits' i]
    show (_ && w (8 * k' + i)) = (_ && (if 8 * (j + k') + i < 8 * j then v (8 * (j + k') + i) else w (8 * (j + k') + i - 8 * j)))
    rw [if_neg (by omega), show 8 * (j + k') + i - 8 * j = 8 * k' + i by omega]
  · show (if i < 8 * j then v i else w (i - 8 * j)) = v i
    by_cases low : i < 8 * j
    · rw [if_pos low]
    · rw [if_neg low, first _ (by omega), show 8 * j + (i - 8 * j) = i by omega]

namespace WriteRow

attribute [local irreducible] WritePixels.run

/-- What is true after so many pixels of a row -/
structure Going (bytes : Memory → Output → Nat → Nat) (a : State) (stride at' base n : Nat) (v : Nat → Bool) (memory : Memory) (out : Output) (b : Bits) (x : Nat) : Prop where
  used : b.used ≤ 7
  kept : ∀ i < base, bytes memory out i = bytes a.memory a.out i
  sent : ∃ v', Sent (bytes memory out) out.size b base (n + rowBits (lengths a.p) a.pixels stride at' x) v' ∧ (∀ i < n, v' i = v i) ∧
    ∀ y < x, PixelAt a.p.codes v' (n + rowBits (lengths a.p) a.pixels stride at' y) (restOf a.pixels stride at' y)

set_option maxHeartbeats 1000000 in
theorem sent {others : Given} {bytes : Memory → Output → Nat → Nat} {Fails : Prop} (promised : Delivers others bytes Fails) {a : State} {stride at' w base n fuel : Nat} {v : Nat → Bool} (used : a.b.used ≤ 7)
    (before : Sent (bytes a.memory a.out) a.out.size a.b base n v) (short : ∀ x < w, Short a.p.codes (restOf a.pixels stride at' x)) (short' : ∀ c < 4, ∀ v < 256, lengths a.p c v ≤ 15)
    (width : a.w = w) (far : a.stride = stride) (begin : a.«at» = at') (enough : w ≤ fuel ∧ 128 ≤ fuel) :
    (run others fuel a).p = a.p ∧ (((run others fuel a).result = 0 ∧ Fails) ∨
      ((run others fuel a).result = 1 ∧ Going bytes a stride at' base n v (run others fuel a).memory (run others fuel a).out (run others fuel a).b w)) := by
  have all := loop_keeps (more := more1) (step := step1 others fuel)
    (fun s => s.p = a.p ∧ s.pixels = a.pixels ∧ s.stride = stride ∧ s.«at» = at' ∧ s.w = w ∧ ((s.returned = true ∧ s.result = 0 ∧ Fails) ∨
      (s.returned = false ∧ ∃ x : Nat, s.x = x ∧ x ≤ w ∧ Going bytes a stride at' base n v s.memory s.out s.b x)))
    (fun s => if s.returned then 0 else (s.w - s.x).toNat) (by
    rintro s ⟨sp, si, far, begin, width, state⟩ m
    simp only [more1, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at m
    obtain ⟨running, m⟩ := m
    rcases state with ⟨r, -⟩ | ⟨-, x, now, low, used, kept, v1, sent, old, each⟩
    · rw [running] at r; exact absurd r (by decide)
    have space := promised.space s.calls s.memory s.out 1032 (fun _ => unknown "write_row.room")
    have within := promised.used s.calls s.memory s.out 1032 (fun _ => unknown "write_row.room")
    simp only [step1, running, Bool.false_eq_true, ite_false]
    obtain ⟨g, named⟩ : ∃ g, others.outputSpace s.calls s.memory s.out 1032 (fun _ => unknown "write_row.room") = g := ⟨_, rfl⟩
    simp only [named] at space within ⊢
    rcases space with ⟨there, same, still⟩ | ⟨gone, fails⟩
    · simp only [there, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false]
      have stop : ∃ last : Nat, ((if (decide ((s.w - s.x) < 128)) then s.w else (s.x + 128)) : Int) = last ∧ x < last ∧ last ≤ w ∧ last - x ≤ 128 := by
        by_cases q : s.w - s.x < 128
        · exact ⟨w, by simp only [q, decide_true, ite_true]; exact width, by omega, by omega, by omega⟩
        · exact ⟨x + 128, by simp only [q, decide_false, Bool.false_eq_true, ite_false]; omega, by omega, by omega, by omega⟩
      obtain ⟨last, stop, l1, l2, l3⟩ := stop
      simp only [stop]
      have piece := WritePixels.wrote_bits (a := { s.writePixels with b := { s.b with out := g.result }, p := s.p, pixels := s.pixels, «at» := s.«at», stride := s.stride, x := s.x, «end» := (last : Int), memory := g.memory })
        (stride := stride) (at' := at') (first := x) (last := last) (fuel := fuel) (sent.piece g.memory g.result) used (by (try simp only); rw [sp, si]; exact fun y _ h => short y (by omega)) now rfl (by omega) far begin (by omega)
      generalize WritePixels.run fuel _ = z at piece ⊢
      obtain ⟨w', m', wrote, kept', used', first, sum, here, result⟩ := piece
      simp only [sp, si] at sum here
      (try simp only at first result kept')
      have far' := rowBits_far short' a.pixels stride at' x (last - x)
      rw [show x + (last - x) = last by omega] at far'
      -- So many complete bytes
      obtain ⟨k, count, few⟩ : ∃ k : Nat, (k : Int) = z.b.out.place - g.result.place ∧ m' = 8 * k + z.b.used := by
        obtain ⟨k, -, p, e, -⟩ := wrote
        exact ⟨k, by omega, e⟩
      have is : z.result = k := by rw [result]; omega
      obtain ⟨size', keep, new⟩ := within there (s.calls + 1) z.memory z.result (by rw [is]; omega) kept'
      generalize others.outputUsed (s.calls + 1) z.memory g.o z.result = u at size' keep new ⊢
      rw [is] at size' new
      rw [same] at size' keep new
      obtain ⟨joined, before'⟩ := sent.next wrote first count size' (fun i hi => (keep i hi).trans (still i hi)) new
      have waits : s.b.used ≤ n + rowBits (lengths a.p) a.pixels stride at' x := by obtain ⟨_, -, e, -⟩ := sent; omega
      have base' : base ≤ s.out.size := by obtain ⟨_, e, -⟩ := sent; omega
      have total : n + rowBits (lengths a.p) a.pixels stride at' x - s.b.used + m' = n + rowBits (lengths a.p) a.pixels stride at' last := by omega
      rw [total] at joined
      refine ⟨⟨sp, si, far, begin, width, Or.inr ⟨trivial, last, rfl, l2, used', fun i hi => ((keep i (by omega)).trans (still i (by omega))).trans (kept i hi), _, joined,
        fun i hi => (before' i (by omega)).trans (old i hi), fun y hy => ?_⟩⟩, by omega⟩
      have next : rowBits (lengths a.p) a.pixels stride at' (y + 1) = rowBits (lengths a.p) a.pixels stride at' y + bitsOf (lengths a.p) (restOf a.pixels stride at' y) := rfl
      have bits : bitsOf (fun c v => a.p.codes c v >>> 16) (restOf a.pixels stride at' y) = bitsOf (lengths a.p) (restOf a.pixels stride at' y) := rfl
      by_cases early : y < x
      · have grow : rowBits (lengths a.p) a.pixels stride at' (y + 1) ≤ rowBits (lengths a.p) a.pixels stride at' x := sumTo_small (by omega)
        have := (each y early).moved (k := 0) (n := n + rowBits (lengths a.p) a.pixels stride at' x)
          (w := fun i => if i < n + rowBits (lengths a.p) a.pixels stride at' x - s.b.used then v1 i else w' (i - (n + rowBits (lengths a.p) a.pixels stride at' x - s.b.used))) (fun i hi => by rw [Nat.zero_add]; exact before' i hi) (by rw [bits]; omega)
        rw [Nat.zero_add] at this; exact this
      · have grow : rowBits (lengths a.p) a.pixels stride at' x ≤ rowBits (lengths a.p) a.pixels stride at' y := sumTo_small (by omega)
        have grow' : rowBits (lengths a.p) a.pixels stride at' (y + 1) ≤ rowBits (lengths a.p) a.pixels stride at' last := sumTo_small (by omega)
        have h := here y (s.b.used + rowBits (lengths a.p) a.pixels stride at' y - rowBits (lengths a.p) a.pixels stride at' x) (by omega) hy (by omega)
        have := h.moved (k := n + rowBits (lengths a.p) a.pixels stride at' x - s.b.used) (n := m')
          (w := fun i => if i < n + rowBits (lengths a.p) a.pixels stride at' x - s.b.used then v1 i else w' (i - (n + rowBits (lengths a.p) a.pixels stride at' x - s.b.used)))
          (fun i _ => by (try simp only); rw [if_neg (by omega), Nat.add_sub_cancel_left]) (by rw [bits]; omega)
        rw [show n + rowBits (lengths a.p) a.pixels stride at' x - s.b.used + (s.b.used + rowBits (lengths a.p) a.pixels stride at' y - rowBits (lengths a.p) a.pixels stride at' x) =
          n + rowBits (lengths a.p) a.pixels stride at' y by omega] at this
        exact this
    · simp only [gone, Bool.not_true, Bool.not_false, ite_true]
      exact ⟨⟨sp, si, far, begin, width, Or.inl ⟨trivial, trivial, fails⟩⟩, by omega⟩) fuel
    { a with returned := false, x := 0 }
    ⟨rfl, rfl, far, begin, width, Or.inr ⟨rfl, 0, rfl, Nat.zero_le _, used, fun _ _ => rfl, v, before, fun _ _ => rfl, fun y h => absurd h (Nat.not_lt_zero y)⟩⟩
    (by simp only [Bool.false_eq_true, ite_false]; omega)
  simp only [run]
  generalize loop fuel more1 (step1 others fuel) _ = d at all ⊢
  obtain ⟨⟨dp, -, -, -, dw, state⟩, over⟩ := all
  rcases state with ⟨r, zero, fails⟩ | ⟨r, x, now, low, going⟩
  · simp only [r, ite_true]; exact ⟨dp, Or.inl ⟨zero, fails⟩⟩
  · simp only [more1, r, Bool.not_false, Bool.true_and, decide_eq_false_iff_not] at over
    obtain rfl : x = w := by omega
    simp only [r, Bool.false_eq_true, ite_false]
    exact ⟨dp, Or.inr ⟨trivial, going⟩⟩

end WriteRow

namespace WriteRows

attribute [local irreducible] WriteRow.run

/-- What is true after so many rows -/
structure Going (bytes : Memory → Output → Nat → Nat) (a : State) (stride w base n : Nat) (v : Nat → Bool) (memory : Memory) (out : Output) (b : Bits) (r : Nat) : Prop where
  used : b.used ≤ 7
  kept : ∀ i < base, bytes memory out i = bytes a.memory a.out i
  sent : ∃ v', Sent (bytes memory out) out.size b base (n + allBits (lengths a.p) a.pixels stride w r) v' ∧ (∀ i < n, v' i = v i) ∧
    ∀ q < r, ∀ y < w, PixelAt a.p.codes v' (n + allBits (lengths a.p) a.pixels stride w q + rowBits (lengths a.p) a.pixels stride (q * stride) y) (restOf a.pixels stride (q * stride) y)

/-- **All bits of all pixels are in the output**, or memory ran out. -/
theorem sent {others : Given} {bytes : Memory → Output → Nat → Nat} {Fails : Prop} (promised : Delivers others bytes Fails) {a : State} {stride w rows base n fuel : Nat} {v : Nat → Bool} (used : a.b.used ≤ 7)
    (before : Sent (bytes a.memory a.out) a.out.size a.b base n v) (short : ∀ q < rows, ∀ x < w, Short a.p.codes (restOf a.pixels stride (q * stride) x)) (short' : ∀ c < 4, ∀ v < 256, lengths a.p c v ≤ 15)
    (width : a.w = w) (far : a.stride = stride) (reach : a.reach = (rows - 1) * stride + w) (sizes : 1 ≤ w ∧ w ≤ stride ∧ stride ≤ 8192 ∧ 1 ≤ rows ∧ rows ≤ 8192) (enough : 10000 ≤ fuel) :
    ((run others fuel a).result = 0 ∧ Fails) ∨
      ((run others fuel a).result = 1 ∧ Going bytes a stride w base n v (run others fuel a).memory (run others fuel a).out (run others fuel a).b rows) := by
  obtain ⟨w1, ws, sm, r1, rm⟩ := sizes
  have wide : (rows - 1) * stride ≤ 8191 * 8192 := Nat.mul_le_mul (by omega) sm
  generalize top : (rows - 1) * stride = t at *
  have inside : ∀ {s : State}, s.reach = a.reach → s.w = w → (s.reach + (2 ^ 32 - (s.w % 2 ^ 32).toNat)) % 2 ^ 32 = t := by
    intro s e f; rw [e, f, reach]; omega
  have all := loop_keeps (more := more1) (step := step1 others fuel)
    (fun s => s.p = a.p ∧ s.pixels = a.pixels ∧ s.reach = a.reach ∧ s.stride = stride ∧ s.w = w ∧ ((s.returned = true ∧ s.result = 0 ∧ Fails) ∨
      (s.returned = false ∧ ∃ r : Nat, s.«at» = r * stride ∧ r ≤ rows ∧ Going bytes a stride w base n v s.memory s.out s.b r)))
    (fun s => if s.returned then 0 else rows - s.«at» / stride) (by
    rintro s ⟨sp, si, sr, far, width, state⟩ m
    simp only [more1, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, inside sr width] at m
    obtain ⟨running, m⟩ := m
    rcases state with ⟨r, -⟩ | ⟨-, r, now, low, used, kept, v1, sent, old, each⟩
    · rw [running] at r; exact absurd r (by decide)
    have small : r ≤ rows - 1 := Nat.le_of_mul_le_mul_right (by rw [← now, top]; exact m) (show 0 < stride by omega)
    have div : s.«at» / stride = r := by rw [now]; exact Nat.mul_div_cancel _ (by omega)
    have next : (s.«at» + (s.stride % 2 ^ 32).toNat) % 2 ^ 32 = (r + 1) * stride := by rw [far, Nat.succ_mul, ← now]; omega
    have div' : (r + 1) * stride / stride = r + 1 := Nat.mul_div_cancel _ (by omega)
    have row := WriteRow.sent promised (a := { s.writeRow with out := s.out, b := s.b, p := s.p, pixels := s.pixels, «at» := s.«at», stride := s.stride, w := s.w, memory := s.memory, calls := s.calls })
      (stride := stride) (at' := r * stride) (w := w) (fuel := fuel) used sent (by (try simp only); rw [sp, si]; exact short r (by omega)) (by (try simp only); rw [sp]; exact short') width far now (by omega)
    simp only [step1, running, Bool.false_eq_true, ite_false, next]
    generalize WriteRow.run others fuel _ = z at row ⊢
    rcases row.2 with ⟨zero, fails⟩ | ⟨one, used', kept', v2, sent', old', here⟩
    · simp only [zero, show (!((0 : Int) != 0)) = true from rfl, ite_true]
      exact ⟨⟨sp, si, sr, far, width, Or.inl ⟨trivial, trivial, fails⟩⟩, by rw [div]; omega⟩
    · simp only [sp, si] at sent' here
      (try simp only at kept')
      have more : allBits (lengths a.p) a.pixels stride w (r + 1) = allBits (lengths a.p) a.pixels stride w r + rowBits (lengths a.p) a.pixels stride (r * stride) w := rfl
      simp only [one, show (!((1 : Int) != 0)) = false from rfl, Bool.false_eq_true, ite_false]
      refine ⟨⟨sp, si, sr, far, width, Or.inr ⟨trivial, r + 1, rfl, by omega, used', fun i hi => (kept' i hi).trans (kept i hi), v2, by rw [more, ← Nat.add_assoc]; exact sent',
        fun i hi => (old' i (by omega)).trans (old i hi), fun q hq y hy => ?_⟩⟩, by rw [div, div']; omega⟩
      by_cases last : q = r
      · subst last; exact here y hy
      · have grow : allBits (lengths a.p) a.pixels stride w (q + 1) ≤ allBits (lengths a.p) a.pixels stride w r := sumTo_small (by omega)
        have more' : allBits (lengths a.p) a.pixels stride w (q + 1) = allBits (lengths a.p) a.pixels stride w q + rowBits (lengths a.p) a.pixels stride (q * stride) w := rfl
        have grow' : rowBits (lengths a.p) a.pixels stride (q * stride) (y + 1) ≤ rowBits (lengths a.p) a.pixels stride (q * stride) w := sumTo_small (by omega)
        have next' : rowBits (lengths a.p) a.pixels stride (q * stride) (y + 1) = rowBits (lengths a.p) a.pixels stride (q * stride) y + bitsOf (lengths a.p) (restOf a.pixels stride (q * stride) y) := rfl
        have bits : bitsOf (fun c v => a.p.codes c v >>> 16) (restOf a.pixels stride (q * stride) y) = bitsOf (lengths a.p) (restOf a.pixels stride (q * stride) y) := rfl
        have := (each q (by omega) y hy).moved (k := 0) (n := n + allBits (lengths a.p) a.pixels stride w r) (w := v2) (fun i hi => by rw [Nat.zero_add]; exact old' i hi) (by rw [bits]; omega)
        rw [Nat.zero_add] at this; exact this) fuel
    { a with returned := false, «at» := 0 }
    ⟨rfl, rfl, rfl, far, width, Or.inr ⟨rfl, 0, by simp, Nat.zero_le _, used, fun _ _ => rfl, v, before, fun _ _ => rfl, fun q h => absurd h (Nat.not_lt_zero q)⟩⟩
    (by simp only [Bool.false_eq_true, ite_false]; exact Nat.le_trans (Nat.sub_le _ _) (by omega))
  simp only [run]
  generalize loop fuel more1 (step1 others fuel) _ = d at all ⊢
  obtain ⟨⟨-, -, dr, -, dw, state⟩, over⟩ := all
  rcases state with ⟨r, zero, fails⟩ | ⟨r, k, now, low, going⟩
  · simp only [r, ite_true]; exact Or.inl ⟨zero, fails⟩
  · simp only [more1, r, Bool.not_false, Bool.true_and, decide_eq_false_iff_not, inside dr dw] at over
    obtain rfl : k = rows := by
      rcases Nat.lt_or_ge k rows with l | l
      · exact absurd (by rw [now, ← top]; exact Nat.mul_le_mul_right _ (by omega)) over
      · omega
    simp only [r, Bool.false_eq_true, ite_false]
    exact Or.inr ⟨trivial, going⟩

end WriteRows

end Kotsubu.Spec.Writer.Followed
