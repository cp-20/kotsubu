import Spec.WriterListed

/-! # The simple way plans the size that its codes need

`Vp8lPlanPlain.run` is the C function vp8l_plan_plain() in native/vp8l.c. The size in its plan is that of the head, and then of
all bits that the codes in the plan take for the pixels. This is true for the codes that fit best and for those with 8 bits. -/

namespace Kotsubu.Spec.Writer.Followed

/-- A table of codes with at most 15 bits, and the bits for these uses modulo 2 ^ 32 -/
def Right (uses codes : Nat → Nat) (result : Nat) : Prop :=
  (∀ v, codes v >>> 16 ≤ 15) ∧ result = sumTo (fun v => uses v * (codes v >>> 16)) 256 % 2 ^ 32

theorem right_of {uses codes symbols some lengths : Nat → Nat} {n result : Nat} (list : FindSymbols.Listed uses symbols some n 256)
    (own : ∀ p < n, codes (symbols p) >>> 16 = lengths p) (others : ∀ v, (∀ p < n, symbols p ≠ v) → codes v >>> 16 ≤ 15)
    (small : ∀ p < n, lengths p ≤ 15) (is : result = sumTo (fun p => some p * lengths p) n % 2 ^ 32) : Right uses codes result := by
  refine ⟨fun v => ?_, ?_⟩
  · by_cases h : ∃ p < n, symbols p = v
    · obtain ⟨p, hp, rfl⟩ := h
      rw [own p hp]; exact small p hp
    · exact others v fun p hp e => h ⟨p, hp, e⟩
  · rw [is, list.sum fun v => codes v >>> 16, sumTo_same (f := fun p => some p * lengths p) (g := fun p => some p * (codes (symbols p) >>> 16)) fun p hp => by simp only [own p hp]]

namespace WriteAnyCode

-- Without this, Lean compares two calls by looking into them.
attribute [local irreducible] FindSymbols.run MakeLengths.run NumberCodes.run

/-- What the steps after find_symbols() know -/
def Found (a : State) (n : Nat) (s : State) : Prop :=
  s.n = n ∧ s.codes = a.codes ∧ s.entries = 256 ∧ FindSymbols.Listed a.uses s.symbols s.some n 256

theorem coded {a : State} {fuel : Nat} (size : a.size = 256) (entries : a.entries = 256) (empty : ∀ v, a.codes v = 0)
    (weight : sumTo a.uses 256 < 2 ^ 32 - 1) (enough : 2000 ≤ fuel) : Right a.uses (run fuel a).codes (run fuel a).result := by
  have none : ∀ v, a.codes v >>> 16 ≤ 15 := fun v => by rw [empty]; decide
  generalize is : run fuel a = d
  delta run at is
  -- Each step gets a name, and then only what is known about it stays. With all steps in one term, Lean needs minutes.
  extract_lets +onlyGivenNames o1 o2 o3 o k0 s1 s2 s3 s at is
  obtain ⟨n, fr, list⟩ := FindSymbols.listed (a := { o.findSymbols with uses := o.uses, size := o.size, symbols := o.symbols, some := o.some })
    (size := 256) (fuel := fuel) size (by decide) (by decide) enough
  have found : Found a n s := ⟨fr, rfl, entries, list⟩
  clear fr list
  clear_value o1 o2 o3 o s1 s2 s3 s
  have ⟨sn, codes, wide, list⟩ := found
  have n256 := list.many
  have low : ∀ p < n, s.symbols p < 256 := fun p hp => (list.inside p hp).1
  by_cases n0 : n = 0
  · subst n0
    rw [ite_eq_left (by rw [sn]; rfl)] at is
    subst is
    refine right_of (lengths := fun _ => 0) list (fun p hp => by omega) (fun v _ => ?_) (fun p hp => by omega) rfl
    show s.codes v >>> 16 ≤ 15
    rw [codes]; exact none v
  rw [ite_eq_right (by rw [sn]; simp; omega)] at is
  by_cases n1 : n = 1
  · subst n1
    have l0 := low 0 (by omega)
    have c1 : ((s.n == 1 || s.n == 2) && decide (((s.symbols (s.n - 1).toNat : Nat) : Int) < 256)) = true := by
      rw [sn]; simp; omega
    rw [ite_eq_left c1] at is
    subst is
    have c2 : (((1 : Nat) : Int) == 2) = false := rfl
    simp only [sn, c2, Bool.false_eq_true, ite_false, codes]
    refine right_of (lengths := fun _ => 0) list (fun p hp => ?_) (fun v _ => ?_) (fun p hp => by omega) rfl
    · (try simp only); split
      · decide
      · rw [empty]; decide
    · (try simp only); split
      · decide
      · exact none v
  by_cases n2 : n = 2
  · subst n2
    have l0 := low 0 (by omega)
    have l1 := low 1 (by omega)
    have less := list.order 0 1 (by omega) (by omega)
    have c1 : ((s.n == 1 || s.n == 2) && decide (((s.symbols (s.n - 1).toNat : Nat) : Int) < 256)) = true := by
      have : (((2 : Nat) : Int) - 1).toNat = 1 := rfl
      rw [sn, this]; simp; omega
    rw [ite_eq_left c1] at is
    subst is
    have c2 : (((2 : Nat) : Int) == 2) = true := rfl
    have first : s.symbols 0 &&& (((256 : Int) - 1) % 2 ^ 32).toNat = s.symbols 0 := (Nat.and_two_pow_sub_one_eq_mod _ 8).trans (Nat.mod_eq_of_lt (by omega))
    have one : ((((2 : Nat) : Int) - 1) * 2 ^ 16 % 2 ^ 32).toNat = 65536 := by decide
    simp only [sn, c2, ite_true, wide, codes, first, one, NumberCodes.low_symbol l1]
    refine right_of (lengths := fun _ => 1) list (fun p hp => ?_) (fun v hv => ?_) (fun p hp => by omega) (by simp only [sumTo, Nat.mul_one, Nat.zero_add])
    · rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl
      · simp only [show s.symbols 0 ≠ s.symbols 1 by omega, ite_true, ite_false]; decide
      · simp only [ite_true]; decide
    · simp only [Ne.symm (hv 0 (by omega)), Ne.symm (hv 1 (by omega)), ite_false]; exact none v
  have c1 : ((s.n == 1 || s.n == 2) && decide (((s.symbols (s.n - 1).toNat : Nat) : Int) < 256)) = false := by
    have h1 : ((n : Int) == 1) = false := by simp; omega
    have h2 : ((n : Int) == 2) = false := by simp; omega
    rw [sn, h1, h2]; rfl
  rw [ite_eq_right (by rw [c1]; decide)] at is
  have each : ∀ v < 256, a.uses v < 2 ^ 32 := fun v hv => by have := sumTo_has (f := a.uses) hv; omega
  have light : sumTo s.some n < 2 ^ 32 - 1 := by
    have := list.sum fun _ => 1
    simp only [Nat.mul_one] at this
    rw [← this]; exact weight
  extract_lets +onlyGivenNames q1 q2 q3 q4 q5 t1 k1 t2 t3 t4 t at is
  have same : t1 = s := ite_eq_right (by rw [sn]; simp; omega)
  have made := MakeLengths.made (a := { t1.makeLengths with uses := t1.some, n := t1.n, room := 2048, limit := 15, lengths := t1.lengths, counts := t1.counts })
    (most := 15) (n := n) (fuel := fuel) ⟨rfl, (congrArg State.n same).trans sn, Or.inr rfl, by omega, by omega, by omega, Or.inr rfl, by (try simp only); omega,
      fun i hi => by (try simp only); rw [same, (list.inside i hi).2.1]; exact each _ (low i hi), by (try simp only); rw [same]; exact light⟩ enough
  obtain ⟨range, -, -, bits⟩ := made
  have found : Found a n t1 := by rw [same]; exact found
  have found : Found a n t := found
  have range : ∀ p < n, 1 ≤ t.lengths p ∧ t.lengths p ≤ 15 := range
  have bits : t.bits = sumTo (fun p => t.some p * t.lengths p) n % 2 ^ 32 := bits
  clear_value t1 t2 t3 t4 t
  clear same
  have ⟨tn, codes, wide, list⟩ := found
  have low : ∀ p < n, t.symbols p < 256 := fun p hp => (list.inside p hp).1
  have numbered := NumberCodes.numbered (a := { t.makeByteCodes.numberCodes with symbols := t.symbols, n := t.n, lengths := t.lengths, limit := 15, counts := t.counts, codes := t.codes, size := 256 })
    (n := n) (fuel := fuel) tn rfl rfl n256 list.order low (fun p hp => (range p hp).2) enough
  extract_lets +onlyGivenNames k2 m1 m2 k3 m3 m4 k4 m5 m6 m7 u1 k5 u2 u3 u at is
  have c3 : (t.entries == 256) = true := by rw [wide]; rfl
  have made : u1.codes = (NumberCodes.run fuel { t.makeByteCodes.numberCodes with symbols := t.symbols, n := t.n, lengths := t.lengths, limit := 15, counts := t.counts, codes := t.codes, size := 256 }).codes :=
    (congrArg State.codes (ite_eq_left c3)).trans rfl
  have kept : u1.bits = t.bits := (congrArg State.bits (ite_eq_left c3)).trans rfl
  subst is
  show Right a.uses u1.codes u1.bits
  rw [made, kept]
  exact right_of (lengths := t.lengths) list numbered.1 (fun v hv => by rw [numbered.2 v hv]; show t.codes v >>> 16 ≤ 15; rw [codes]; exact none v)
    (fun p hp => (range p hp).2) bits

end WriteAnyCode

namespace WriteFlatCode

theorem eight {s l : State} {fuel : Nat} (is : loop fuel more1 (step1 fuel) s = l) (start : s.i = 0) (enough : 2000 ≤ fuel) : ∀ v < 256, l.codes v >>> 16 = 8 := by
  have all := loop_keeps (more := more1) (step := step1 fuel) (fun s => ∃ k : Nat, s.i = k ∧ ∀ v < k, s.codes v >>> 16 = 8) (fun s => (256 - s.i).toNat) (by
    rintro s ⟨k, now, done⟩ m
    simp only [more1, decide_eq_true_eq] at m
    have up : (step1 fuel s).i = s.i + 1 := rfl
    have at' : s.i.toNat = k := by omega
    refine ⟨⟨k + 1, by rw [up]; omega, fun v hv => ?_⟩, by rw [up]; omega⟩
    simp only [step1, at']
    split
    · exact ordered_length (by decide)
    · exact done v (by omega)) fuel s ⟨0, start, fun v hv => by omega⟩ (by omega)
  rw [is] at all
  obtain ⟨⟨k, now, done⟩, stop⟩ := all
  simp only [more1, decide_eq_false_iff_not] at stop
  exact fun v hv => done v (by omega)

theorem flat {a d : State} {fuel : Nat} (is : run fuel a = d) (enough : 2000 ≤ fuel) : ∀ v < 256, d.codes v >>> 16 = 8 := by
  simp only [run] at is
  exact eight is rfl enough

end WriteFlatCode

theorem spill_used (memory : Memory) (b : Bits) : (spill memory b).2.used = b.used % 8 := Nat.and_two_pow_sub_one_eq_mod b.used 3

/-- The end of the head: then come this many bits for the pixels. -/
theorem EndHead.ends {a d : EndHead.State} {fuel : Nat} (is : EndHead.run fuel a = d) :
    d.p.codes = a.p.codes ∧ d.p.used ≤ 7 ∧ d.p.start < 2 ^ 32 ∧ d.p.size = (d.p.start + ((d.p.used + a.pixels) % 2 ^ 32 + 7) % 2 ^ 32 / 8) % 2 ^ 32 := by
  subst is
  refine ⟨rfl, ?_, ?_, rfl⟩
  · exact Nat.le_trans (Nat.le_of_eq (spill_used a.memory (put a.b 1 4))) (by omega)
  · show ((_ : Int) % 2 ^ 32).toNat < 2 ^ 32
    omega

theorem allBits_same {long : Nat → Nat → Nat} {k : Nat} (h : ∀ c < 4, ∀ v < 256, long c v = k) (pixels : Nat → Nat) (stride w rows : Nat) :
    allBits long pixels stride w rows = rows * (w * (4 * k)) := by
  have byte : ∀ r, r &&& 255 < 256 := fun r => Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have one : ∀ r, bitsOf long r = 4 * k := by
    intro r
    simp only [bitsOf, h 0 (by omega) _ (byte _), h 1 (by omega) _ (byte _), h 2 (by omega) _ (byte _), h 3 (by omega) _ (byte _)]; omega
  have row : ∀ at', rowBits long pixels stride at' w = w * (4 * k) := fun at' => by
    rw [← sumTo_times]; exact sumTo_same fun _ _ => one _
  rw [← sumTo_times]
  exact sumTo_same fun _ _ => row _

namespace Vp8lPlanPlain

/-- The lengths of the codes in a plan -/
def lengths (p : Plain) : Nat → Nat → Nat := fun c v => p.codes c v >>> 16

/-- The bits for a channel -/
def share (uses codes : Nat → Nat → Nat) (c : Nat) : Nat := sumTo (fun v => uses c v * (codes c v >>> 16)) 256

theorem sumTo_four (f : Nat → Nat) : sumTo f 4 = f 0 + f 1 + f 2 + f 3 := by simp only [sumTo, Nat.zero_add]

theorem best {s d : State} {fuel : Nat} (is : loop fuel more1 (step1 fuel) s = d) (start : s.c = 0) (none : s.bits = 0) (empty : s.p.codes = fun _ => fun _ => 0)
    (light : ∀ c < 4, sumTo (s.uses c) 256 < 2 ^ 32 - 1) (enough : 2000 ≤ fuel) :
    d.raw = s.raw ∧ (∀ c < 4, ∀ v, lengths d.p c v ≤ 15) ∧ d.bits = weight (lengths d.p) s.uses % 2 ^ 32 := by
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun t => t.uses = s.uses ∧ t.raw = s.raw ∧ ∃ k : Nat, t.c = k ∧ k ≤ 4 ∧ (∀ c < k, ∀ v, t.p.codes c v >>> 16 ≤ 15) ∧ (∀ c, k ≤ c → ∀ v, t.p.codes c v = 0) ∧
      t.bits = sumTo (share s.uses t.p.codes) k % 2 ^ 32) (fun t => (4 - t.c).toNat) (by
    rintro t ⟨tu, tr, k, now, low, short, rest, bits⟩ m
    simp only [more1, decide_eq_true_eq] at m
    have lt : k < 4 := by omega
    have at' : t.c.toNat = k := by omega
    have up : (step1 fuel t).c = t.c + 1 := rfl
    have right := WriteAnyCode.coded (a := { t.writeByteCode.writeAnyCode with b := t.b, uses := t.uses t.c.toNat, size := 256, codes := t.p.codes t.c.toNat, entries := 256, memory := t.memory })
      (fuel := fuel) rfl rfl (rest t.c.toNat (by omega)) (by (try simp only); rw [tu, at']; exact light k lt) enough
    have new : (step1 fuel t).p.codes = fun c => if c = t.c.toNat then
        (WriteAnyCode.run fuel { t.writeByteCode.writeAnyCode with b := t.b, uses := t.uses t.c.toNat, size := 256, codes := t.p.codes t.c.toNat, entries := 256, memory := t.memory }).codes
        else t.p.codes c := rfl
    have sum : (step1 fuel t).bits = (t.bits +
        (WriteAnyCode.run fuel { t.writeByteCode.writeAnyCode with b := t.b, uses := t.uses t.c.toNat, size := 256, codes := t.p.codes t.c.toNat, entries := 256, memory := t.memory }).result) % 2 ^ 32 := rfl
    generalize WriteAnyCode.run fuel _ = x at right new sum
    simp only [at', tu] at right new
    refine ⟨⟨tu, tr, k + 1, by rw [up]; omega, lt, fun c hc v => ?_, fun c hc v => ?_, ?_⟩, by rw [up]; omega⟩
    · rw [new]; (try simp only)
      split
      · exact right.1 v
      · exact short c (by omega) v
    · rw [new]; simp only [show c ≠ k by omega, ite_false]; exact rest c (by omega) v
    · have before : sumTo (share s.uses (step1 fuel t).p.codes) k = sumTo (share s.uses t.p.codes) k := sumTo_same fun c hc => by
        simp only [share, new, show c ≠ k by omega, ite_false]
      have here : share s.uses (step1 fuel t).p.codes k = sumTo (fun v => s.uses k v * (x.codes v >>> 16)) 256 := by simp only [share, new, ite_true]
      simp only [sumTo]
      rw [sum, before, here, bits, right.2]
      exact (Nat.add_mod _ _ _).symm) fuel s
    ⟨rfl, rfl, 0, start, by omega, fun c hc => by omega, fun c _ v => by rw [empty], none⟩ (by omega)
  rw [is] at all
  obtain ⟨⟨-, dr, k, now, low, short, -, bits⟩, stop⟩ := all
  simp only [more1, decide_eq_false_iff_not] at stop
  have e : k = 4 := by omega
  subst e
  refine ⟨dr, short, ?_⟩
  rw [bits, sumTo_four]
  simp only [share, weight, lengths]

theorem eights {s d : State} {fuel : Nat} (is : loop fuel more2 (step2 fuel) s = d) (start : s.c = 0) (enough : 2000 ≤ fuel) :
    d.raw = s.raw ∧ ∀ c < 4, ∀ v < 256, lengths d.p c v = 8 := by
  have all := loop_keeps (more := more2) (step := step2 fuel)
    (fun t => t.raw = s.raw ∧ ∃ k : Nat, t.c = k ∧ k ≤ 4 ∧ ∀ c < k, ∀ v < 256, t.p.codes c v >>> 16 = 8) (fun t => (4 - t.c).toNat) (by
    rintro t ⟨tr, k, now, low, done⟩ m
    simp only [more2, decide_eq_true_eq] at m
    have at' : t.c.toNat = k := by omega
    have up : (step2 fuel t).c = t.c + 1 := rfl
    have right := WriteFlatCode.flat (a := { t.writeFlatCode with b := t.b, green := ((!(t.c != 0)).toNat : Int), codes := t.p.codes t.c.toNat, memory := t.memory }) (fuel := fuel) rfl enough
    have new : (step2 fuel t).p.codes = fun c => if c = t.c.toNat then
        (WriteFlatCode.run fuel { t.writeFlatCode with b := t.b, green := ((!(t.c != 0)).toNat : Int), codes := t.p.codes t.c.toNat, memory := t.memory }).codes else t.p.codes c := rfl
    generalize WriteFlatCode.run fuel _ = x at right new
    refine ⟨⟨tr, k + 1, by rw [up]; omega, by omega, fun c hc v hv => ?_⟩, by rw [up]; omega⟩
    rw [new]; (try simp only)
    split
    · exact right v hv
    · exact done c (by omega) v hv) fuel s ⟨rfl, 0, start, by omega, fun c hc => by omega⟩ (by omega)
  rw [is] at all
  obtain ⟨⟨dr, k, now, low, done⟩, stop⟩ := all
  simp only [more2, decide_eq_false_iff_not] at stop
  have e : k = 4 := by omega
  subst e
  exact ⟨dr, done⟩

/-- What a plan says about these pixels -/
structure Planned (p : Plain) (pixels : Nat → Nat) (stride w h : Nat) : Prop where
  used : p.used ≤ 7
  start : p.start < 2 ^ 32
  short : ∀ c < 4, ∀ v < 256, lengths p c v ≤ 15
  size : p.size = (p.start + (p.used + allBits (lengths p) pixels stride w h + 7) / 8) % 2 ^ 32

theorem reaches {w h stride : Nat} (hh : 1 ≤ h) : (if stride = w then w * h else (h - 1) * stride + w) = (h - 1) * stride + w := by
  split
  · next e =>
    subst e
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.mul_comm stride, Nat.succ_mul]
  · rfl

theorem weight_ones (uses : Nat → Nat → Nat) : weight ones uses = sumTo (uses 0) 256 + sumTo (uses 1) 256 + sumTo (uses 2) 256 + sumTo (uses 3) 256 := by
  have each : ∀ c, (fun v => uses c v * ones c v) = uses c := fun c => funext fun v => Nat.mul_one _
  simp only [weight, each]

/-- How C computes it, with numbers of 32 bits -/
theorem reach_is {x y z : Int} {stride w h : Nat} (far : x = stride) (width : y = w) (height : z = h)
    (sizes : 1 ≤ w ∧ w ≤ stride ∧ stride ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192) :
    ((if (x == y) then (((y % 2 ^ 32).toNat * (z % 2 ^ 32).toNat) % 2 ^ 32) else
      (((((((z % 2 ^ 32).toNat + (2 ^ 32 - 1)) % 2 ^ 32) * (x % 2 ^ 32).toNat) % 2 ^ 32) + (y % 2 ^ 32).toNat) % 2 ^ 32)) : Nat) = (h - 1) * stride + w := by
  have area : w * h ≤ 8192 * 8192 := Nat.mul_le_mul (by omega) (by omega)
  have wide : (h - 1) * stride ≤ 8191 * 8192 := Nat.mul_le_mul (by omega) (by omega)
  have ya : (y % 2 ^ 32).toNat = w := by omega
  have za : (z % 2 ^ 32).toNat = h := by omega
  have xa : (x % 2 ^ 32).toNat = stride := by omega
  have hb : (h + (2 ^ 32 - 1)) % 2 ^ 32 = h - 1 := by omega
  rw [ya, za, xa, hb, Nat.mod_eq_of_lt (show w * h < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show (h - 1) * stride < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show (h - 1) * stride + w < 2 ^ 32 by omega), ← reaches (w := w) (h := h) (stride := stride) (by omega)]
  by_cases e : stride = w
  · have same : (x == y) = true := beq_iff_eq.mpr (by omega)
    simp only [same, e, ite_true]
  · have other : (x == y) = false := beq_eq_false_iff_ne.mpr (by omega)
    simp only [other, e, Bool.false_eq_true, ite_false]

attribute [local irreducible] CountRows.run EndHead.run

theorem planned {a : State} {stride w h fuel : Nat} (width : a.w = w) (height : a.h = h) (far : a.stride = stride)
    (sizes : 1 ≤ w ∧ w ≤ stride ∧ stride ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192) (enough : 10000 ≤ fuel) : Planned (run fuel a).p a.pixels stride w h := by
  have w1 := sizes.1; have h1 := sizes.2.2.2.1
  have area : w * h ≤ 8192 * 8192 := Nat.mul_le_mul (by omega) (by omega)
  have wide : (h - 1) * stride ≤ 8191 * 8192 := Nat.mul_le_mul (by omega) (by omega)
  have wa : (a.w % 2 ^ 32).toNat = w := by omega
  have ha : (a.h % 2 ^ 32).toNat = h := by omega
  have reach := reach_is far width height sizes
  have zero : ∀ long, weight long (fun _ => fun _ => 0) = 0 := fun long => by
    simp only [weight, Nat.zero_mul, sumTo_times]
  have counted := CountRows.counted (a := { a.countRows with pixels := a.pixels, reach := (h - 1) * stride + w, stride := a.stride, w := a.w, uses := fun _ => fun _ => 0 })
    (stride := stride) (w := w) (rows := h) (fuel := fuel) width far rfl sizes (zero _) enough
  simp only [zero, Nat.zero_add] at counted
  -- simp only [run] would first make equations for the whole program, which takes minutes.
  delta run
  simp only [reach]
  generalize CountRows.run fuel _ = c at counted ⊢
  have number : weight ones c.uses = h * (w * 4) := by rw [counted]; exact allBits_same (k := 1) (fun _ _ _ _ => rfl) _ _ _ _
  have swap : h * (w * 4) = 4 * (w * h) := by rw [← Nat.mul_assoc, Nat.mul_comm h w, Nat.mul_comm]
  have light : ∀ k < 4, sumTo (c.uses k) 256 < 2 ^ 32 - 1 := by
    intro k hk
    have : sumTo (c.uses k) 256 ≤ weight ones c.uses := by
      rw [weight_ones]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> omega
    omega
  generalize e1 : loop fuel more1 (step1 fuel) _ = d1
  obtain ⟨raw1, short1, bits1⟩ := best e1 rfl rfl rfl light (by omega)
  (try simp only at raw1 bits1)
  rw [counted] at bits1
  generalize e2 : EndHead.run fuel _ = d2
  obtain ⟨codes2, used2, start2, size2⟩ := EndHead.ends e2
  (try simp only at codes2 size2)
  have same2 : lengths d2.p = lengths d1.p := funext fun k => funext fun v => by simp only [lengths, codes2]
  have most : allBits (lengths d1.p) a.pixels stride w h ≤ 8192 * (8192 * 60) :=
    Nat.le_trans (allBits_most (fun c hc v _ => short1 c hc v) a.pixels stride w h) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  generalize decide (d2.p.size > _) = large
  cases large
  case true =>
    simp only [ite_true]
    generalize e3 : loop fuel more2 (step2 fuel) _ = d3
    obtain ⟨raw3, eight⟩ := eights e3 rfl (by omega)
    (try simp only at raw3)
    generalize e4 : EndHead.run fuel _ = d4
    obtain ⟨codes4, used4, start4, size4⟩ := EndHead.ends e4
    (try simp only at codes4 size4)
    have same4 : lengths d4.p = lengths d3.p := funext fun k => funext fun v => by simp only [lengths, codes4]
    have bits4 := allBits_same (long := lengths d4.p) (k := 8) (by rw [same4]; exact eight) a.pixels stride w h
    have swap' : h * (w * (4 * 8)) = 32 * (w * h) := by rw [← Nat.mul_assoc, Nat.mul_comm h w, Nat.mul_comm]
    refine ⟨used4, start4, fun k hk v hv => ?_, ?_⟩
    · show lengths d4.p k v ≤ 15
      rw [same4, eight k hk v hv]; decide
    · show d4.p.size = (d4.p.start + (d4.p.used + allBits (lengths d4.p) a.pixels stride w h + 7) / 8) % 2 ^ 32
      rw [size4, bits4, swap', raw3, raw1, wa, ha]
      congr 3
      omega
  case false =>
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨used2, start2, fun k hk v _ => ?_, ?_⟩
    · show lengths d2.p k v ≤ 15
      rw [same2]; exact short1 k hk v
    · show d2.p.size = (d2.p.start + (d2.p.used + allBits (lengths d2.p) a.pixels stride w h + 7) / 8) % 2 ^ 32
      rw [size2, same2, bits1]
      congr 3
      omega

end Vp8lPlanPlain

end Kotsubu.Spec.Writer.Followed
