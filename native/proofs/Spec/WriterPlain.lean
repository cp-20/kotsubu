import Spec.WriterCoded

/-! # The simple way writes exactly the planned size, or memory ran out

`Vp8lWritePlain.run` is the C function vp8l_write_plain() in native/vp8l.c. It is given the plan that vp8l_plan_plain() made for the
same pixels. Then it only fails if a function of output.h failed, which happens when there is no memory. And if it doesn't
fail, the output has exactly as many bytes more as the plan says. -/

namespace Kotsubu.Spec.Writer.Followed

/-- What output.h promises for each call, as far as sizes are concerned. `Fails` is what is true if there isn't enough memory. -/
structure Promised (others : Given) (Fails : Prop) : Prop where
  write : ∀ c m o data n, ((others.outputWrite c m o data n).result ≠ 0 ∧ (others.outputWrite c m o data n).o.size = (o.size + n) % 2 ^ 32) ∨
    ((others.outputWrite c m o data n).result = 0 ∧ Fails)
  space : ∀ c m o n room, ((others.outputSpace c m o n room).result.null = false ∧ (others.outputSpace c m o n room).o.size = o.size) ∨
    ((others.outputSpace c m o n room).result.null = true ∧ Fails)
  -- No more than the room for which output_space() was asked
  used : ∀ c m o n room, (others.outputSpace c m o n room).result.null = false → ∀ c' m' k, k ≤ n →
    (others.outputUsed c' m' (others.outputSpace c m o n room).o k).o.size = ((others.outputSpace c m o n room).o.size + k) % 2 ^ 32

/-- A few pixels more take at most 60 bits each. -/
theorem rowBits_far {long : Nat → Nat → Nat} (h : ∀ c < 4, ∀ v < 256, long c v ≤ 15) (pixels : Nat → Nat) (stride at' x d : Nat) :
    rowBits long pixels stride at' (x + d) ≤ rowBits long pixels stride at' x + d * 60 := by
  have byte : ∀ r, r &&& 255 < 256 := fun r => Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have one : ∀ r, bitsOf long r ≤ 60 := by
    intro r
    have h0 := h 0 (by omega) _ (byte (r >>> 8))
    have h1 := h 1 (by omega) _ (byte (r >>> 16))
    have h2 := h 2 (by omega) _ (byte (r >>> 0))
    have h3 := h 3 (by omega) _ (byte (r >>> 24))
    simp only [bitsOf]; omega
  induction d with
  | zero => simp
  | succ d ih =>
    have := one (restOf pixels stride at' (x + d))
    show rowBits long pixels stride at' (x + d) + bitsOf long (restOf pixels stride at' (x + d)) ≤ _
    omega

theorem put_used {b : Bits} {x n : Nat} (h : b.used + n < 2 ^ 32) : (put b x n).used = b.used + n := Nat.mod_eq_of_lt h

theorem spill_place (memory : Memory) (b : Bits) : (spill memory b).2.out.place = b.out.place + ((b.used / 8 : Nat) : Int) := rfl

open Vp8lPlanPlain (lengths)

namespace WritePixels

open CountRow (shift0 shift1 shift2 shift3)

/-- The bits for a pixel come behind the others. -/
theorem step {s : State} {fuel stride at' x : Nat} {pixels : Nat → Nat} (used : s.b.used ≤ 7) (short : ∀ c < 4, ∀ v < 256, lengths s.p c v ≤ 15)
    (now : s.x = x) (far : s.stride = stride) (begin : s.«at» = at') (row : s.row = (⟨pixels, 0⟩ : View).move ((at' : Nat) : Int)) :
    ∃ n : Nat, (step1 fuel s).b.out.place = s.b.out.place + (n : Int) ∧ (step1 fuel s).b.used ≤ 7 ∧
      8 * n + (step1 fuel s).b.used = s.b.used + bitsOf (lengths s.p) (restOf pixels stride at' x) := by
  have rest : lessNear (s.row.move s.x) s.stride s.x ((decide (s.«at» > 0)).toNat : Int) = restOf pixels stride at' x := by rw [now, far, begin, row]; rfl
  have byte : ∀ r, r &&& 255 < 256 := fun r => Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  simp only [step1, rest, shift0, shift1, shift2, shift3, codeAt]
  generalize restOf pixels stride at' x = r
  have h0 := short 0 (by omega) _ (byte (r >>> 8))
  have h1 := short 1 (by omega) _ (byte (r >>> 16))
  have h2 := short 2 (by omega) _ (byte (r >>> 0))
  have h3 := short 3 (by omega) _ (byte (r >>> 24))
  simp only [bitsOf]
  simp only [lengths] at h0 h1 h2 h3 ⊢
  generalize s.p.codes 0 (r >>> 8 &&& 255) = g at h0 ⊢
  generalize s.p.codes 1 (r >>> 16 &&& 255) = e at h1 ⊢
  generalize s.p.codes 2 (r >>> 0 &&& 255) = b at h2 ⊢
  generalize s.p.codes 3 (r >>> 24 &&& 255) = a at h3 ⊢
  have u1 : (put s.b (g &&& 65535) (g >>> 16)).used = s.b.used + g >>> 16 := put_used (by omega)
  have u2 : (put (put s.b (g &&& 65535) (g >>> 16)) (e &&& 65535) (e >>> 16)).used = s.b.used + g >>> 16 + e >>> 16 := by rw [put_used (by omega), u1]
  have o2 : (put (put s.b (g &&& 65535) (g >>> 16)) (e &&& 65535) (e >>> 16)).out = s.b.out := rfl
  generalize put (put s.b (g &&& 65535) (g >>> 16)) (e &&& 65535) (e >>> 16) = b2 at u2 o2 ⊢
  have u3 := spill_used s.memory b2
  have o3 := spill_place s.memory b2
  generalize spill s.memory b2 = c at u3 o3 ⊢
  have u4 : (put c.2 (b &&& 65535) (b >>> 16)).used = c.2.used + b >>> 16 := put_used (by omega)
  have u5 : (put (put c.2 (b &&& 65535) (b >>> 16)) (a &&& 65535) (a >>> 16)).used = c.2.used + b >>> 16 + a >>> 16 := by rw [put_used (by omega), u4]
  have o5 : (put (put c.2 (b &&& 65535) (b >>> 16)) (a &&& 65535) (a >>> 16)).out = c.2.out := rfl
  generalize put (put c.2 (b &&& 65535) (b >>> 16)) (a &&& 65535) (a >>> 16) = b5 at u5 o5 ⊢
  have u6 := spill_used c.1 b5
  have o6 := spill_place c.1 b5
  generalize spill c.1 b5 = d at u6 o6 ⊢
  rw [o2] at o3
  rw [o5] at o6
  exact ⟨b2.used / 8 + b5.used / 8, by rw [o6, o3]; omega, by omega, by omega⟩

/-- **All bits of these pixels are written.** The result is the number of complete bytes. -/
theorem wrote {a : State} {stride at' first last fuel : Nat} (used : a.b.used ≤ 7) (short : ∀ c < 4, ∀ v < 256, lengths a.p c v ≤ 15)
    (now : a.x = first) (stop : a.«end» = last) (less : first ≤ last) (far : a.stride = stride) (begin : a.«at» = at') (enough : last - first ≤ fuel) :
    ∃ n : Nat, (run fuel a).result = n % 2 ^ 32 ∧ (run fuel a).b.used ≤ 7 ∧
      8 * n + (run fuel a).b.used + rowBits (lengths a.p) a.pixels stride at' first = a.b.used + rowBits (lengths a.p) a.pixels stride at' last := by
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => s.p = a.p ∧ s.stride = stride ∧ s.«at» = at' ∧ s.row = (⟨a.pixels, 0⟩ : View).move ((at' : Nat) : Int) ∧ s.«end» = last ∧ s.start = a.b.out ∧ s.b.used ≤ 7 ∧
      ∃ x n : Nat, s.x = x ∧ first ≤ x ∧ x ≤ last ∧ s.b.out.place = a.b.out.place + (n : Int) ∧
        8 * n + s.b.used + rowBits (lengths a.p) a.pixels stride at' first = a.b.used + rowBits (lengths a.p) a.pixels stride at' x)
    (fun s => (s.«end» - s.x).toNat) (by
    rintro s ⟨sp, far, begin, row, stop, start, used, x, n, now, low, high, place, sum⟩ m
    simp only [more1, decide_eq_true_eq] at m
    obtain ⟨k, place', used', sum'⟩ := step (fuel := fuel) (pixels := a.pixels) used (by rw [sp]; exact short) now far begin row
    have up : (step1 fuel s).x = s.x + 1 := rfl
    have same : (step1 fuel s).p = s.p ∧ (step1 fuel s).stride = s.stride ∧ (step1 fuel s).«at» = s.«at» ∧ (step1 fuel s).row = s.row ∧ (step1 fuel s).«end» = s.«end» ∧
      (step1 fuel s).start = s.start := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := same
    refine ⟨⟨s1.trans sp, s2.trans far, s3.trans begin, s4.trans row, s5.trans stop, s6.trans start, used', x + 1, n + k, by rw [up]; omega, by omega, by omega,
      by rw [place', place]; omega, ?_⟩, by rw [up, s5]; omega⟩
    rw [sp] at sum'
    show _ = a.b.used + (rowBits (lengths a.p) a.pixels stride at' x + bitsOf (lengths a.p) (restOf a.pixels stride at' x))
    omega) fuel
    { a with row := (⟨a.pixels, 0⟩ : View).move ((a.«at» : Nat) : Int), start := a.b.out }
    ⟨rfl, far, begin, by rw [← begin], stop, rfl, used, first, 0, now, Nat.le_refl _, less, by simp, by simp⟩ (by (try simp only); omega)
  simp only [run]
  generalize loop fuel more1 (step1 fuel) _ = d at all ⊢
  obtain ⟨⟨-, -, -, -, stop', start, used', x, n, now', low, high, place, sum⟩, over⟩ := all
  simp only [more1, decide_eq_false_iff_not] at over
  have e : x = last := by omega
  subst e
  exact ⟨n, by (try simp only); rw [place, start]; omega, used', sum⟩

end WritePixels

/-- What was added to an output with this size, and the bits that wait -/
def Added (size used bits : Nat) (out : Output) (b : Bits) : Prop :=
  b.used ≤ 7 ∧ ∃ n : Nat, out.size % 2 ^ 32 = (size + n) % 2 ^ 32 ∧ 8 * n + b.used = used + bits

namespace WriteRow

attribute [local irreducible] WritePixels.run

set_option maxHeartbeats 1000000 in
theorem wrote {others : Given} {Fails : Prop} (promised : Promised others Fails) {a : State} {stride at' w fuel : Nat} (used : a.b.used ≤ 7)
    (short : ∀ c < 4, ∀ v < 256, lengths a.p c v ≤ 15) (width : a.w = w) (far : a.stride = stride) (begin : a.«at» = at') (enough : w ≤ fuel ∧ 128 ≤ fuel) :
    (run others fuel a).p = a.p ∧ (((run others fuel a).result = 0 ∧ Fails) ∨
      ((run others fuel a).result = 1 ∧ Added a.out.size a.b.used (rowBits (lengths a.p) a.pixels stride at' w) (run others fuel a).out (run others fuel a).b)) := by
  have all := loop_keeps (more := more1) (step := step1 others fuel)
    (fun s => s.p = a.p ∧ s.pixels = a.pixels ∧ s.stride = stride ∧ s.«at» = at' ∧ s.w = w ∧ ((s.returned = true ∧ s.result = 0 ∧ Fails) ∨
      (s.returned = false ∧ ∃ x : Nat, s.x = x ∧ x ≤ w ∧ Added a.out.size a.b.used (rowBits (lengths a.p) a.pixels stride at' x) s.out s.b)))
    (fun s => if s.returned then 0 else (s.w - s.x).toNat) (by
    rintro s ⟨sp, si, far, begin, width, state⟩ m
    simp only [more1, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at m
    obtain ⟨running, m⟩ := m
    rcases state with ⟨r, -⟩ | ⟨-, x, now, low, used, n, size, sum⟩
    · rw [running] at r; exact absurd r (by decide)
    have space := promised.space s.calls s.memory s.out 1032 (fun _ => unknown "write_row.room")
    have within := promised.used s.calls s.memory s.out 1032 (fun _ => unknown "write_row.room")
    simp only [step1, running, Bool.false_eq_true, ite_false]
    obtain ⟨g, named⟩ : ∃ g, others.outputSpace s.calls s.memory s.out 1032 (fun _ => unknown "write_row.room") = g := ⟨_, rfl⟩
    simp only [named] at space within ⊢
    rcases space with ⟨there, same⟩ | ⟨gone, fails⟩
    · simp only [there, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_false]
      have stop : ∃ last : Nat, ((if (decide ((s.w - s.x) < 128)) then s.w else (s.x + 128)) : Int) = last ∧ x < last ∧ last ≤ w ∧ last - x ≤ 128 := by
        by_cases q : s.w - s.x < 128
        · exact ⟨w, by simp only [q, decide_true, ite_true]; exact width, by omega, by omega, by omega⟩
        · exact ⟨x + 128, by simp only [q, decide_false, Bool.false_eq_true, ite_false]; omega, by omega, by omega, by omega⟩
      obtain ⟨last, stop, l1, l2, l3⟩ := stop
      simp only [stop]
      have wrote := WritePixels.wrote (a := { s.writePixels with b := { s.b with out := g.result }, p := s.p, pixels := s.pixels, «at» := s.«at», stride := s.stride, x := s.x, «end» := (last : Int), memory := g.memory })
        (stride := stride) (at' := at') (first := x) (last := last) (fuel := fuel) used (by (try simp only); rw [sp]; exact short) now rfl (by omega) far begin (by omega)
      generalize WritePixels.run fuel _ = v at wrote ⊢
      obtain ⟨k, result, used', sum'⟩ := wrote
      simp only [sp, si] at sum'
      have far' := rowBits_far short a.pixels stride at' x (last - x)
      rw [show x + (last - x) = last by omega] at far'
      have more := within there (s.calls + 1) v.memory v.result (by rw [result]; omega)
      generalize others.outputUsed (s.calls + 1) v.memory g.o v.result = z at more ⊢
      refine ⟨⟨sp, si, far, begin, width, Or.inr ⟨trivial, last, rfl, l2, used', n + k, ?_, by omega⟩⟩, by omega⟩
      rw [more, result, same]; omega
    · simp only [gone, Bool.not_true, Bool.not_false, ite_true]
      exact ⟨⟨sp, si, far, begin, width, Or.inl ⟨trivial, trivial, fails⟩⟩, by omega⟩) fuel
    { a with returned := false, x := 0 }
    ⟨rfl, rfl, far, begin, width, Or.inr ⟨rfl, 0, rfl, Nat.zero_le _, used, 0, by simp, by simp [rowBits, sumTo]⟩⟩ (by simp only [Bool.false_eq_true, ite_false]; omega)
  simp only [run]
  generalize loop fuel more1 (step1 others fuel) _ = d at all ⊢
  obtain ⟨⟨dp, -, -, -, dw, state⟩, over⟩ := all
  rcases state with ⟨r, zero, fails⟩ | ⟨r, x, now, low, added⟩
  · simp only [r, ite_true]; exact ⟨dp, Or.inl ⟨zero, fails⟩⟩
  · simp only [more1, r, Bool.not_false, Bool.true_and, decide_eq_false_iff_not] at over
    have e : x = w := by omega
    subst e
    simp only [r, Bool.false_eq_true, ite_false]
    exact ⟨dp, Or.inr ⟨trivial, added⟩⟩

end WriteRow

namespace WriteRows

attribute [local irreducible] WriteRow.run

theorem wrote {others : Given} {Fails : Prop} (promised : Promised others Fails) {a : State} {stride w rows fuel : Nat} (used : a.b.used ≤ 7)
    (short : ∀ c < 4, ∀ v < 256, lengths a.p c v ≤ 15) (width : a.w = w) (far : a.stride = stride) (reach : a.reach = (rows - 1) * stride + w)
    (sizes : 1 ≤ w ∧ w ≤ stride ∧ stride ≤ 8192 ∧ 1 ≤ rows ∧ rows ≤ 8192) (enough : 10000 ≤ fuel) :
    ((run others fuel a).result = 0 ∧ Fails) ∨
      ((run others fuel a).result = 1 ∧ Added a.out.size a.b.used (allBits (lengths a.p) a.pixels stride w rows) (run others fuel a).out (run others fuel a).b) := by
  obtain ⟨w1, ws, sm, r1, rm⟩ := sizes
  have wide : (rows - 1) * stride ≤ 8191 * 8192 := Nat.mul_le_mul (by omega) sm
  generalize top : (rows - 1) * stride = t at *
  have inside : ∀ {s : State}, s.reach = a.reach → s.w = w → (s.reach + (2 ^ 32 - (s.w % 2 ^ 32).toNat)) % 2 ^ 32 = t := by
    intro s e f; rw [e, f, reach]; omega
  have all := loop_keeps (more := more1) (step := step1 others fuel)
    (fun s => s.p = a.p ∧ s.pixels = a.pixels ∧ s.reach = a.reach ∧ s.stride = stride ∧ s.w = w ∧ ((s.returned = true ∧ s.result = 0 ∧ Fails) ∨
      (s.returned = false ∧ ∃ r : Nat, s.«at» = r * stride ∧ r ≤ rows ∧ Added a.out.size a.b.used (allBits (lengths a.p) a.pixels stride w r) s.out s.b)))
    (fun s => if s.returned then 0 else rows - s.«at» / stride) (by
    rintro s ⟨sp, si, sr, far, width, state⟩ m
    simp only [more1, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, inside sr width] at m
    obtain ⟨running, m⟩ := m
    rcases state with ⟨r, -⟩ | ⟨-, r, now, low, used, n, size, sum⟩
    · rw [running] at r; exact absurd r (by decide)
    have small : r ≤ rows - 1 := Nat.le_of_mul_le_mul_right (by rw [← now, top]; exact m) (show 0 < stride by omega)
    have div : s.«at» / stride = r := by rw [now]; exact Nat.mul_div_cancel _ (by omega)
    have next : (s.«at» + (s.stride % 2 ^ 32).toNat) % 2 ^ 32 = (r + 1) * stride := by rw [far, Nat.succ_mul, ← now]; omega
    have div' : (r + 1) * stride / stride = r + 1 := Nat.mul_div_cancel _ (by omega)
    have row := WriteRow.wrote promised (a := { s.writeRow with out := s.out, b := s.b, p := s.p, pixels := s.pixels, «at» := s.«at», stride := s.stride, w := s.w, memory := s.memory, calls := s.calls })
      (stride := stride) (at' := r * stride) (w := w) (fuel := fuel) used (by (try simp only); rw [sp]; exact short) width far now (by omega)
    simp only [step1, running, Bool.false_eq_true, ite_false, next]
    generalize WriteRow.run others fuel _ = v at row ⊢
    simp only [sp, si] at row
    rcases row.2 with ⟨zero, fails⟩ | ⟨one, used', k, size', sum'⟩
    · simp only [zero, show (!((0 : Int) != 0)) = true from rfl, ite_true]
      exact ⟨⟨sp, si, sr, far, width, Or.inl ⟨trivial, trivial, fails⟩⟩, by rw [div]; omega⟩
    · simp only [one, show (!((1 : Int) != 0)) = false from rfl, Bool.false_eq_true, ite_false]
      refine ⟨⟨sp, si, sr, far, width, Or.inr ⟨trivial, r + 1, rfl, by omega, used', n + k, by omega, ?_⟩⟩, by rw [div, div']; omega⟩
      show _ = a.b.used + (allBits (lengths a.p) a.pixels stride w r + rowBits (lengths a.p) a.pixels stride (r * stride) w)
      omega) fuel
    { a with returned := false, «at» := 0 }
    ⟨rfl, rfl, rfl, far, width, Or.inr ⟨rfl, 0, by simp, Nat.zero_le _, used, 0, by simp, by simp [allBits, sumTo]⟩⟩ (by simp only [Bool.false_eq_true, ite_false]; exact Nat.le_trans (Nat.sub_le _ _) (by omega))
  simp only [run]
  generalize loop fuel more1 (step1 others fuel) _ = d at all ⊢
  obtain ⟨⟨-, -, dr, -, dw, state⟩, over⟩ := all
  rcases state with ⟨r, zero, fails⟩ | ⟨r, k, now, low, added⟩
  · simp only [r, ite_true]; exact Or.inl ⟨zero, fails⟩
  · simp only [more1, r, Bool.not_false, Bool.true_and, decide_eq_false_iff_not, inside dr dw] at over
    have e : k = rows := by
      rcases Nat.lt_or_ge k rows with l | l
      · exact absurd (by rw [now, ← top]; exact Nat.mul_le_mul_right _ (by omega)) over
      · omega
    subst e
    simp only [r, Bool.false_eq_true, ite_false]
    exact Or.inr ⟨trivial, added⟩

end WriteRows

namespace Vp8lWritePlain

attribute [local irreducible] WriteRows.run Vp8lPlanPlain.run

/-- **With a plan for the same pixels, vp8l_write_plain() only fails without memory, and otherwise it writes the planned size.** -/
theorem exact {others : Given} {Fails : Prop} (promised : Promised others Fails) {a : State} {q : Vp8lPlanPlain.State} {stride w h fuel fuel' : Nat}
    (width : a.w = w) (height : a.h = h) (far : a.stride = stride) (sizes : 1 ≤ w ∧ w ≤ stride ∧ stride ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192)
    (same : q.w = a.w ∧ q.h = a.h ∧ q.stride = a.stride ∧ q.pixels = a.pixels) (plan : a.p = (Vp8lPlanPlain.run fuel' q).p)
    (fits : a.out.size < 2 ^ 32) (enough : 10000 ≤ fuel) (enough' : 10000 ≤ fuel') :
    ((run others fuel a).result = 0 ∧ Fails) ∨ ((run others fuel a).result = 1 ∧ (run others fuel a).out.size % 2 ^ 32 = (a.out.size + a.p.size) % 2 ^ 32) := by
  have planned := Vp8lPlanPlain.planned (a := q) (stride := stride) (w := w) (h := h) (fuel := fuel') (same.1.trans width) (same.2.1.trans height) (same.2.2.1.trans far) sizes enough'
  rw [← plan, same.2.2.2] at planned
  obtain ⟨used, start, short, size⟩ := planned
  have w1 := sizes.1; have h1 := sizes.2.2.2.1
  have area : w * h ≤ 8192 * 8192 := Nat.mul_le_mul (by omega) (by omega)
  have wide : (h - 1) * stride ≤ 8191 * 8192 := Nat.mul_le_mul (by omega) (by omega)
  have reach := Vp8lPlanPlain.reach_is far width height sizes
  simp only [run, reach]
  have first := promised.write a.calls a.memory a.out a.p.head a.p.start
  generalize others.outputWrite a.calls a.memory a.out a.p.head a.p.start = f at first ⊢
  rcases first with ⟨fine, size1⟩ | ⟨zero, fails⟩
  · have c1 : (!(f.result != 0)) = false := by simpa using fine
    simp only [c1, Bool.false_eq_true, ite_false]
    have rows := WriteRows.wrote promised
      (a := { a.writeRows with out := f.o, b := { out := Pointer.nowhere, bits := a.p.bits, used := a.p.used }, p := a.p, pixels := a.pixels, reach := (h - 1) * stride + w, stride := a.stride, w := a.w, memory := f.memory, calls := a.calls + 1 }) (stride := stride) (w := w) (rows := h) (fuel := fuel) used short width far rfl sizes enough
    generalize WriteRows.run others fuel _ = g at rows ⊢
    (try simp only at rows)
    rcases rows with ⟨zero, fails⟩ | ⟨one, used2, n, size2, sum⟩
    · simp only [zero, show (!((0 : Int) != 0)) = true from rfl, ite_true]; exact Or.inl ⟨trivial, fails⟩
    · simp only [one, show (!((1 : Int) != 0)) = false from rfl, Bool.false_eq_true, ite_false]
      have last := promised.write g.calls g.memory g.out (fun _ => g.b.bits % 2 ^ 8) (decide (g.b.used > 0)).toNat
      generalize others.outputWrite g.calls g.memory g.out (fun _ => g.b.bits % 2 ^ 8) (decide (g.b.used > 0)).toNat = e at last ⊢
      rcases last with ⟨fine3, size3⟩ | ⟨zero, fails⟩
      · have c3 : (e.result != 0) = true := by simpa using fine3
        have waits : (decide (g.b.used > 0)).toNat = (g.b.used + 7) / 8 := by
          by_cases z : g.b.used > 0
          · simp only [z, decide_true, Bool.toNat_true]; omega
          · simp only [z, decide_false, Bool.toNat_false]; omega
        rw [waits] at size3
        have total : (a.p.used + allBits (lengths a.p) a.pixels stride w h + 7) / 8 = n + (g.b.used + 7) / 8 := by omega
        rw [total] at size
        have exact : e.o.size % 2 ^ 32 = (a.out.size + a.p.size) % 2 ^ 32 := by omega
        have equal : (e.o.size + (2 ^ 32 - a.out.size)) % 2 ^ 32 = a.p.size := by omega
        simp only [c3, equal, beq_self_eq_true, ite_true]; exact Or.inr ⟨trivial, exact⟩
      · simp only [zero, show ((0 : Int) != 0) = false from rfl, Bool.false_eq_true, ite_false]; exact Or.inl ⟨trivial, fails⟩
  · simp only [zero, show (!((0 : Int) != 0)) = true from rfl, ite_true]; exact Or.inl ⟨trivial, fails⟩

end Vp8lWritePlain

end Kotsubu.Spec.Writer.Followed
