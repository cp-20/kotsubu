import Spec.WriterCoded
import Spec.WriterFlat
import Spec.WriterPixelsRead
import Spec.WriterOpaque

/-! # The head of a file that is written the simple way

vp8l_plan_plain() writes everything up to the first pixel: the size, two transforms with the picture of the predictors, and the five
codes. `planned_head` says that all of this is there, with codes that lead a reader to every value of every pixel. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code)

namespace Vp8lPlanPlain

/-- How many symbols the reader has for each channel -/
def mostOf (c : Nat) : Nat := if c = 0 then 280 else 256

/-- The first k codes are behind bit q, and lead a reader to each value that is used. -/
structure Codes (start : Pointer) (memory : Memory) (b : Bits) (q : Nat) (v : Nat → Bool) (codes uses : Nat → Nat → Nat) (k : Nat) (v' : Nat → Bool) (place : Nat → Nat) (code : Nat → Code) : Prop where
  first : place 0 = q
  grows : ∀ c < k, place c ≤ place (c + 1) ∧ place (c + 1) ≤ place c + 19000
  wrote : Wrote start memory b (place k) v'
  -- In front of the first code, a whole byte can wait.
  used : b.used ≤ 8
  old : ∀ i < q, v' i = v i
  reads : ∀ c < k, ∀ (f : File) (i : Nat), InFile f i (place c) (place (c + 1)) v' → Reads f (mostOf c) i (code c) (i + (place (c + 1) - place c))
  leads : ∀ c < k, Leads (codes c) (code c) (uses c) 256

theorem place_up {place : Nat → Nat} {k : Nat} (grows : ∀ c < k, place c ≤ place (c + 1) ∧ place (c + 1) ≤ place c + 19000) :
    ∀ c ≤ k, place 0 ≤ place c ∧ place c ≤ place 0 + 19000 * c ∧ place c ≤ place k := by
  have low : ∀ c ≤ k, place 0 ≤ place c ∧ place c ≤ place 0 + 19000 * c := by
    intro c
    induction c with
    | zero => intro _; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | succ c ih => intro h; have := ih (by omega); have := grows c (by omega); omega
  have high : ∀ d c, c + d = k → place c ≤ place k := by
    intro d
    induction d with
    | zero => intro c e; obtain rfl : c = k := by omega
              exact Nat.le_refl _
    | succ d ih => intro c e; have := ih (c + 1) (by omega); have := grows c (by omega); omega
  exact fun c h => ⟨(low c h).1, (low c h).2, high (k - c) c (by omega)⟩

/-- One code more -/
theorem Codes.more {start : Pointer} {memory memory' : Memory} {b b' : Bits} {q k stop : Nat} {v v' w : Nat → Bool} {codes codes' uses : Nat → Nat → Nat} {place : Nat → Nat} {code : Nat → Code} {next : Code}
    (h : Codes start memory b q v codes uses k v' place code) (one : CodeThere start memory' b' (place k) v' (codes' k) (uses k) 256 (mostOf k) w stop next) (same : ∀ c < k, codes' c = codes c) :
    Codes start memory' b' q v codes' uses (k + 1) w (fun c => if c = k + 1 then stop else place c) (fun c => if c = k then next else code c) := by
  have up := place_up h.grows
  refine ⟨by rw [if_neg (by omega)]; exact h.first, fun c hc => ?_, by rw [if_pos rfl]; exact one.wrote, Nat.le_succ_of_le one.used, fun i hi => ?_, fun c hc f i file => ?_, fun c hc => ?_⟩
  · by_cases last : c = k
    · subst last; rw [if_neg (by omega), if_pos rfl]; exact ⟨one.after, one.few⟩
    · rw [if_neg (by omega), if_neg (by omega)]; exact h.grows c (by omega)
  · have := (up k (Nat.le_refl _)).1
    rw [h.first] at this
    rw [one.old i (by omega)]; exact h.old i hi
  · by_cases last : c = k
    · subst last
      rw [if_neg (show c ≠ c + 1 by omega), if_pos rfl] at file ⊢
      rw [if_pos rfl]; exact one.reads f i file
    · simp only [last, show c ≠ k + 1 by omega, show c + 1 ≠ k + 1 by omega, if_false] at file ⊢
      refine h.reads c (by omega) f i fun j h1 h2 => ?_
      have := (up (c + 1) (by omega)).2.2
      rw [file j h1 h2, one.old j (by omega)]
  · by_cases last : c = k
    · subst last; rw [if_pos rfl]; exact one.leads
    · rw [if_neg last, same c (by omega)]; exact h.leads c (by omega)

/-- **The best codes for four channels** -/
theorem best_codes {s d : State} {start : Pointer} {q fuel : Nat} {v : Nat → Bool} (is : loop fuel more1 (step1 fuel) s = d) (begin : s.c = 0) (light : ∀ c < 4, sumTo (s.uses c) 256 < 2 ^ 32 - 1)
    (before : Wrote start s.memory s.b q v) (used : s.b.used ≤ 8) (enough : 2000 ≤ fuel) :
    (d.beforeCodes = s.beforeCodes ∧ d.«opaque» = s.«opaque») ∧ ∃ v' place code, Codes start d.memory d.b q v d.p.codes s.uses 4 v' place code := by
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun t => t.uses = s.uses ∧ (t.beforeCodes = s.beforeCodes ∧ t.«opaque» = s.«opaque») ∧ ∃ (k : Nat) (v' : Nat → Bool) (place : Nat → Nat) (code : Nat → Code), t.c = k ∧ k ≤ 4 ∧ Codes start t.memory t.b q v t.p.codes s.uses k v' place code) (fun t => (4 - t.c).toNat) (by
    rintro t ⟨tu, still, k, v', place, code, now, low, there⟩ m
    simp only [more1, decide_eq_true_eq] at m
    have lt : k < 4 := by omega
    have at' : t.c.toNat = k := by omega
    have up : (step1 fuel t).c = t.c + 1 := rfl
    obtain ⟨w, stop, next, one⟩ := WriteAnyCode.written (a := { t.writeByteCode.writeAnyCode with b := t.b, uses := t.uses t.c.toNat, size := 256, codes := t.p.codes t.c.toNat, entries := 256, memory := t.memory })
      (e := 8) (size := 256) (most := mostOf k) (fuel := fuel) (Or.inl ⟨rfl, rfl⟩) rfl (by decide) (by decide) (by unfold mostOf; split <;> omega) (by unfold mostOf; split <;> omega) (by decide)
      (by (try simp only); rw [tu, at']; exact light k lt) there.wrote (Nat.le_trans there.used (by decide)) enough
    have new : (step1 fuel t).p.codes = fun c => if c = t.c.toNat then
        (WriteAnyCode.run fuel { t.writeByteCode.writeAnyCode with b := t.b, uses := t.uses t.c.toNat, size := 256, codes := t.p.codes t.c.toNat, entries := 256, memory := t.memory }).codes
        else t.p.codes c := rfl
    have memory : (step1 fuel t).memory =
        (WriteAnyCode.run fuel { t.writeByteCode.writeAnyCode with b := t.b, uses := t.uses t.c.toNat, size := 256, codes := t.p.codes t.c.toNat, entries := 256, memory := t.memory }).memory := rfl
    have bits : (step1 fuel t).b =
        (WriteAnyCode.run fuel { t.writeByteCode.writeAnyCode with b := t.b, uses := t.uses t.c.toNat, size := 256, codes := t.p.codes t.c.toNat, entries := 256, memory := t.memory }).b := rfl
    generalize WriteAnyCode.run fuel _ = x at one new memory bits
    simp only [at', tu] at one new
    refine ⟨⟨tu, still, k + 1, _, _, _, by rw [up]; omega, lt, there.more (codes' := (step1 fuel t).p.codes) (by rw [memory, bits, new]; simp only [if_true]; exact one) (fun c hc => by
      rw [new]; simp only [show c ≠ k by omega, if_false])⟩, by rw [up]; omega⟩) fuel s
    ⟨rfl, ⟨rfl, rfl⟩, 0, v, fun _ => q, fun _ => default, begin, by omega, ⟨rfl, fun c h => absurd h (Nat.not_lt_zero c), before, used, fun _ _ => rfl, fun c h => absurd h (Nat.not_lt_zero c), fun c h => absurd h (Nat.not_lt_zero c)⟩⟩ (by omega)
  rw [is] at all
  obtain ⟨⟨-, still, k, v', place, code, now, low, there⟩, stop⟩ := all
  simp only [more1, decide_eq_false_iff_not] at stop
  obtain rfl : k = 4 := by omega
  exact ⟨still, v', place, code, there⟩

/-- **The codes with 8 bits for noise** -/
theorem flat_codes {s d : State} {start : Pointer} {uses : Nat → Nat → Nat} {q fuel : Nat} {v : Nat → Bool} (is : loop fuel more2 (step2 fuel) s = d) (begin : s.c = 0)
    (before : Wrote start s.memory s.b q v) (used : s.b.used ≤ 8) (enough : 2000 ≤ fuel) :
    d.«opaque» = s.«opaque» ∧ ∃ v' place code, Codes start d.memory d.b q v d.p.codes uses 4 v' place code := by
  have all := loop_keeps (more := more2) (step := step2 fuel)
    (fun t => t.«opaque» = s.«opaque» ∧ ∃ (k : Nat) (v' : Nat → Bool) (place : Nat → Nat) (code : Nat → Code), t.c = k ∧ k ≤ 4 ∧ Codes start t.memory t.b q v t.p.codes uses k v' place code) (fun t => (4 - t.c).toNat) (by
    rintro t ⟨still, k, v', place, code, now, low, there⟩ m
    simp only [more2, decide_eq_true_eq] at m
    have lt : k < 4 := by omega
    have at' : t.c.toNat = k := by omega
    have up : (step2 fuel t).c = t.c + 1 := rfl
    obtain ⟨w, stop, next, one⟩ := WriteFlatCode.written (a := { t.writeFlatCode with b := t.b, green := ((!(t.c != 0)).toNat : Int), codes := t.p.codes t.c.toNat, memory := t.memory })
      (most := mostOf k) (fuel := fuel) (uses := uses k) (by unfold mostOf; split <;> omega) (by unfold mostOf; split <;> omega) (by
        (try simp only)
        by_cases z : k = 0
        · left; rw [now, z]; decide
        · right; exact if_neg z) there.wrote (Nat.lt_of_le_of_lt there.used (by decide)) enough
    have new : (step2 fuel t).p.codes = fun c => if c = t.c.toNat then
        (WriteFlatCode.run fuel { t.writeFlatCode with b := t.b, green := ((!(t.c != 0)).toNat : Int), codes := t.p.codes t.c.toNat, memory := t.memory }).codes else t.p.codes c := rfl
    have memory : (step2 fuel t).memory = (WriteFlatCode.run fuel { t.writeFlatCode with b := t.b, green := ((!(t.c != 0)).toNat : Int), codes := t.p.codes t.c.toNat, memory := t.memory }).memory := rfl
    have bits : (step2 fuel t).b = (WriteFlatCode.run fuel { t.writeFlatCode with b := t.b, green := ((!(t.c != 0)).toNat : Int), codes := t.p.codes t.c.toNat, memory := t.memory }).b := rfl
    generalize WriteFlatCode.run fuel _ = x at one new memory bits
    simp only [at'] at new
    refine ⟨⟨still, k + 1, _, _, _, by rw [up]; omega, lt, there.more (codes' := (step2 fuel t).p.codes) (by rw [memory, bits, new]; simp only [if_true]; exact one) (fun c hc => by
      rw [new]; simp only [show c ≠ k by omega, if_false])⟩, by rw [up]; omega⟩) fuel s
    ⟨rfl, 0, v, fun _ => q, fun _ => default, begin, by omega, ⟨rfl, fun c h => absurd h (Nat.not_lt_zero c), before, used, fun _ _ => rfl, fun c h => absurd h (Nat.not_lt_zero c), fun c h => absurd h (Nat.not_lt_zero c)⟩⟩ (by omega)
  rw [is] at all
  obtain ⟨⟨still, k, v', place, code, now, low, there⟩, stop⟩ := all
  simp only [more2, decide_eq_false_iff_not] at stop
  obtain rfl : k = 4 := by omega
  exact ⟨still, v', place, code, there⟩

/-- The bits in front of the codes: each number of the head with its place -/
structure Front (v : Nat → Bool) (w h : Nat) (alpha : Nat) : Prop where
  magic : Holds v 0 8 47
  width : Holds v 8 14 (w - 1)
  height : Holds v 22 14 (h - 1)
  hint : Holds v 36 4 alpha
  green : Holds v 40 3 5
  predictor : Holds v 43 6 57
  cache : Holds v 49 1 0
  mean : Holds v 50 11 61
  none : ∀ j < 4, Holds v (61 + 4 * j) 4 1
  rest : Holds v 77 3 0

theorem Front.agree {v v' : Nat → Bool} {w h alpha : Nat} (f : Front v w h alpha) (same : ∀ i < 80, v' i = v i) : Front v' w h alpha :=
  ⟨f.magic.agree same (by omega), f.width.agree same (by omega), f.height.agree same (by omega), f.hint.agree same (by omega), f.green.agree same (by omega), f.predictor.agree same (by omega),
    f.cache.agree same (by omega), f.mean.agree same (by omega), fun j hj => (f.none j hj).agree same (by omega), f.rest.agree same (by omega)⟩

/-- What is written in front of the codes -/
def fronted (memory : Memory) (x y : Nat) (alpha : Nat) : Memory × Bits :=
  let after := spill memory (put (put (put (put ({ out := (⟨1, 0, false⟩ : Pointer), bits := 0, used := 0 } : Bits) 47 8) x 14) y 14) alpha 4)
  let next := spill after.1 (put (putZeros (put (put (put (put after.2 5 3) 57 6) 0 1) 61 11)) 1 4)
  (next.1, put next.2 0 3)

theorem front_there {memory : Memory} {w h alpha : Nat} (sizes : w ≤ 8192 ∧ h ≤ 8192) (small : alpha ≤ 1) :
    ∃ v, Wrote ⟨1, 0, false⟩ (fronted memory (w - 1) (h - 1) alpha).1 (fronted memory (w - 1) (h - 1) alpha).2 80 v ∧ (fronted memory (w - 1) (h - 1) alpha).2.used ≤ 8 ∧ Front v w h alpha := by
  have w0 := Wrote.nothing memory (b := { out := (⟨1, 0, false⟩ : Pointer), bits := 0, used := 0 }) rfl rfl (fun _ => false)
  have w1 := w0.put (x := 47) (c := 8) (by decide) (by simp)
  have w2 := w1.put (x := w - 1) (c := 14) (by omega) (by simp [put])
  have w3 := w2.put (x := h - 1) (c := 14) (by omega) (by simp [put])
  have w4 := w3.put (x := alpha) (c := 4) (by omega) (by simp [put])
  have u4 : (put (put (put (put ({ out := (⟨1, 0, false⟩ : Pointer), bits := 0, used := 0 } : Bits) 47 8) (w - 1) 14) (h - 1) 14) alpha 4).used = 40 := by simp [put]
  have w5 := w4.spill (by rw [u4]; decide)
  have u5 : (spill memory (put (put (put (put ({ out := (⟨1, 0, false⟩ : Pointer), bits := 0, used := 0 } : Bits) 47 8) (w - 1) 14) (h - 1) 14) alpha 4)).2.used = 0 := by
    show (put (put (put (put ({ out := (⟨1, 0, false⟩ : Pointer), bits := 0, used := 0 } : Bits) 47 8) (w - 1) 14) (h - 1) 14) alpha 4).used &&& 7 = 0
    rw [u4]; decide
  unfold fronted
  generalize spill memory (put (put (put (put ({ out := (⟨1, 0, false⟩ : Pointer), bits := 0, used := 0 } : Bits) 47 8) (w - 1) 14) (h - 1) 14) alpha 4) = a at w5 u5 ⊢
  obtain ⟨m, ⟨o, bits, used⟩⟩ := a
  (try simp only at u5)
  subst u5
  have w6 := w5.put (x := 5) (c := 3) (by decide) (by simp)
  have w7 := w6.put (x := 57) (c := 6) (by decide) (by simp [put])
  have w8 := w7.put (x := 0) (c := 1) (by decide) (by simp [put])
  have w9 := w8.put (x := 61) (c := 11) (by decide) (by simp [put])
  have w10 := w9.put (x := 1) (c := 4) (by decide) (by simp [put])
  have w11 := w10.put (x := 1) (c := 4) (by decide) (by simp [put])
  have w12 := w11.put (x := 1) (c := 4) (by decide) (by simp [put])
  have w13 := w12.put (x := 1) (c := 4) (by decide) (by simp [put])
  have u13 : (put (putZeros (put (put (put (put ({ out := o, bits := bits, used := 0 } : Bits) 5 3) 57 6) 0 1) 61 11)) 1 4).used = 37 := by simp [put, putZeros]
  have w14 := w13.spill (Nat.lt_of_le_of_lt (Nat.le_of_eq u13) (by decide))
  have u14 : (spill m (put (putZeros (put (put (put (put ({ out := o, bits := bits, used := 0 } : Bits) 5 3) 57 6) 0 1) 61 11)) 1 4)).2.used = 5 := by
    show (put (putZeros (put (put (put (put ({ out := o, bits := bits, used := 0 } : Bits) 5 3) 57 6) 0 1) 61 11)) 1 4).used &&& 7 = 5
    rw [u13]; decide
  have w15 := w14.put (x := 0) (c := 3) (by decide) (Nat.le_trans (Nat.le_of_eq (congrArg (· + 3) u14)) (by decide))
  refine ⟨_, w15, Nat.le_of_eq ((WriteLengths.put_total (Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg (· + 3) u14)) (by decide))).trans (congrArg (· + 3) u14)), ?_⟩
  constructor
  case none =>
    intro j hj
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> repeat first | exact Holds.new _ _ _ _ | refine Holds.keep ?_ (by decide) _
  all_goals repeat first | exact Holds.new _ _ _ _ | refine Holds.keep ?_ (by decide) _

/-- The same bits are there, also after others were written behind them. -/
theorem again {start : Pointer} {m m' : Memory} {b b' : Bits} {q n : Nat} {v v' : Nat → Bool} (one : Wrote start m b q v) (two : Wrote start m' b' n v') (more : q ≤ n) (used : b'.used ≤ 7)
    (old : ∀ i < q, v' i = v i) : Wrote start m' b q v := by
  obtain ⟨k, e1, e2, e3, -, waits⟩ := one
  obtain ⟨k', -, -, e4, bits, -⟩ := two
  exact ⟨k, e1, e2, e3, fun i hi => (bits i (by omega)).trans (old i (by omega)), waits⟩

/-- The distances have a code, too: that for the symbol 0. The bits in the last byte wait in the plan. -/
theorem ended {a d : EndHead.State} {q fuel : Nat} {v : Nat → Bool} (is : EndHead.run fuel a = d) (head : a.head = ⟨1, 0, false⟩) (before : Wrote ⟨1, 0, false⟩ a.memory a.b q v) (used : a.b.used ≤ 8)
    (small : q < 2 ^ 30) : ∃ v' b, Wrote ⟨1, 0, false⟩ d.memory b (q + 4) v' ∧ (∀ i < q, v' i = v i) ∧ Holds v' q 4 1 ∧ b.used ≤ 7 ∧ q + 4 = 8 * d.p.start + d.p.used ∧ d.p.used ≤ 7 ∧
      (∀ i < 8 * d.p.start, (d.memory 1 ((i / 8 : Nat) : Int)).testBit (i % 8) = v' i) ∧ (∀ i, d.p.bits.testBit i = (decide (i < d.p.used) && v' (8 * d.p.start + i))) ∧ d.p.codes = a.p.codes := by
  subst is
  have w1 := before.put (x := 1) (c := 4) (by decide) (by omega)
  have u1 : (put a.b 1 4).used = a.b.used + 4 := WriteLengths.put_total (by omega)
  have w2 := w1.spill (by omega)
  have u2 : (spill a.memory (put a.b 1 4)).2.used ≤ 7 := Nat.and_le_right
  have start : (EndHead.run fuel a).p.start = (((spill a.memory (put a.b 1 4)).2.out.place - a.head.place) % 2 ^ 32).toNat := rfl
  have rest : (EndHead.run fuel a).p.bits = (spill a.memory (put a.b 1 4)).2.bits ∧ (EndHead.run fuel a).p.used = (spill a.memory (put a.b 1 4)).2.used ∧
    (EndHead.run fuel a).memory = (spill a.memory (put a.b 1 4)).1 ∧ (EndHead.run fuel a).p.codes = a.p.codes := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨r1, r2, r3, r4⟩ := rest
  rw [head] at start
  generalize spill a.memory (put a.b 1 4) = e at w2 u2 start r1 r2 r3
  have w3 := w2
  obtain ⟨k, block, place, sum, bits, waits⟩ := w3
  (try simp only at start place)
  have k' : (EndHead.run fuel a).p.start = k := by rw [start]; omega
  rw [r1, r2, r3, k']
  refine ⟨_, e.2, w2, fun i hi => by simp only [behind, hi, if_true], Holds.new _ _ _ _, u2, sum, u2, fun i hi => ?_, waits, r4⟩
  have := bits i hi
  unfold bitFrom at this
  rw [Int.zero_add] at this; exact this

/-- What the head of a plan says to a reader -/
structure Headed (p : Plain) (pixels : Nat → Nat) (stride w h : Nat) (alpha : Nat) (n : Nat) (v : Nat → Bool) (place : Nat → Nat) (code : Nat → Code) : Prop where
  size : n = 8 * p.start + p.used
  few : n ≤ 100000
  used : p.used ≤ 7
  bits : ∀ i < 8 * p.start, (p.head (i / 8)).testBit (i % 8) = v i
  waits : ∀ i, p.bits.testBit i = (decide (i < p.used) && v (8 * p.start + i))
  front : Front v w h alpha
  first : place 0 = 80
  grows : ∀ c < 4, place c ≤ place (c + 1)
  reads : ∀ c < 4, ∀ (f : File) (i : Nat), InFile f i (place c) (place (c + 1)) v → Reads f (mostOf c) i (code c) (i + (place (c + 1) - place c))
  distance : Holds v (place 4) 4 1 ∧ n = place 4 + 4
  leads : ∀ c < 4, ∀ r < h, ∀ x < w, ∀ s : Nat, (c = 0 ∧ s = 8 ∨ c = 1 ∧ s = 16 ∨ c = 2 ∧ s = 0 ∨ c = 3 ∧ s = 24) →
    let r' := restOf pixels stride (r * stride) x >>> s &&& 255
    p.codes c r' >>> 16 ≤ 15 ∧ p.codes c r' &&& 65535 < 2 ^ (p.codes c r' >>> 16) ∧
      ∀ (f : File) (i : Nat), (∀ j < p.codes c r' >>> 16, lowBit f (i + j) = .ok ((p.codes c r' &&& 65535).testBit j).toNat) → (code c).read f i = .ok (r', i + p.codes c r' >>> 16)

/-- Each value of each pixel was counted. -/
theorem all_used {uses : Nat → Nat → Nat} {pixels : Nat → Nat} {stride w h : Nat} (counted : ∀ long, weight long uses = allBits long pixels stride w h) :
    ∀ c < 4, ∀ r < h, ∀ x < w, ∀ s : Nat, (c = 0 ∧ s = 8 ∨ c = 1 ∧ s = 16 ∨ c = 2 ∧ s = 0 ∨ c = 3 ∧ s = 24) → uses c (restOf pixels stride (r * stride) x >>> s &&& 255) ≠ 0 := by
  intro c _ r hr x hx s which none
  let long : Nat → Nat → Nat := fun k v => if k = c ∧ v = restOf pixels stride (r * stride) x >>> s &&& 255 then 1 else 0
  have zero : weight long uses = 0 := by
    have each : ∀ k, sumTo (fun v => uses k v * long k v) 256 = 0 := fun k => sumTo_none fun v _ => by
      by_cases e : k = c ∧ v = restOf pixels stride (r * stride) x >>> s &&& 255
      · rw [e.1, e.2, none, Nat.zero_mul]
      · simp only [long, e, if_false, Nat.mul_zero]
    simp only [weight, each]
  have one : 1 ≤ bitsOf long (restOf pixels stride (r * stride) x) := by
    simp only [bitsOf]
    have here : long c (restOf pixels stride (r * stride) x >>> s &&& 255) = 1 := if_pos ⟨rfl, rfl⟩
    rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have row : bitsOf long (restOf pixels stride (r * stride) x) ≤ rowBits long pixels stride (r * stride) w := sumTo_has (f := fun x => bitsOf long (restOf pixels stride (r * stride) x)) hx
  have all : rowBits long pixels stride (r * stride) w ≤ allBits long pixels stride w h := sumTo_has (f := fun r => rowBits long pixels stride (r * stride) w) hr
  rw [counted long] at zero
  omega

attribute [local irreducible] CountRows.run EndHead.run

/-- **The head of the simple way, as a reader sees it** -/
theorem planned_head {a : State} {stride w h fuel : Nat} (width : a.w = w) (height : a.h = h) (far : a.stride = stride)
    (sizes : 1 ≤ w ∧ w ≤ stride ∧ stride ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192) (words : ∀ j, a.pixels j < 2 ^ 32) (enough : 10000 ≤ fuel) :
    ∃ alpha n v place code, alpha ≤ 1 ∧ (alpha = 0 ↔ ∀ r < h, ∀ x < w, a.pixels (r * stride + x) >>> 24 = 255) ∧ Headed (run fuel a).p a.pixels stride w h alpha n v place code := by
  have w1 := sizes.1; have h1 := sizes.2.2.2.1
  have area : w * h ≤ 8192 * 8192 := Nat.mul_le_mul (by omega) (by omega)
  have wa : ((a.w - 1) % 2 ^ 64).toNat = w - 1 := by omega
  have ha : ((a.h - 1) % 2 ^ 64).toNat = h - 1 := by omega
  have reach := reach_is far width height sizes
  have zero : ∀ long, weight long (fun _ => fun _ => 0) = 0 := fun long => by
    simp only [weight, Nat.zero_mul, sumTo_times]
  have counted := CountRows.counted (a := { a.countRows with pixels := a.pixels, reach := (h - 1) * stride + w, stride := a.stride, w := a.w, uses := fun _ => fun _ => 0 })
    (stride := stride) (w := w) (rows := h) (fuel := fuel) width far rfl sizes (zero _) enough
  simp only [zero, Nat.zero_add] at counted
  have clear := CountRows.opaque_is (a := { a.countRows with pixels := a.pixels, reach := (h - 1) * stride + w, stride := a.stride, w := a.w, uses := fun _ => fun _ => 0 })
    (stride := stride) (w := w) (rows := h) (fuel := fuel) width far rfl sizes words enough
  delta run
  simp only [reach, wa, ha]
  generalize CountRows.run fuel _ = c at counted clear ⊢
  have none : (c.result != 255).toNat = 0 ↔ ∀ r < h, ∀ x < w, a.pixels (r * stride + x) >>> 24 = 255 := by
    rw [← clear]
    by_cases e : c.result = 255
    · simp [e]
    · have : (c.result != 255) = true := by simpa using e
      simp [this, e]
  have cover := all_used counted
  have number : weight ones c.uses = h * (w * 4) := by rw [counted]; exact allBits_same (k := 1) (fun _ _ _ _ => rfl) _ _ _ _
  have swap : h * (w * 4) = 4 * (w * h) := by rw [← Nat.mul_assoc, Nat.mul_comm h w, Nat.mul_comm]
  have light : ∀ k < 4, sumTo (c.uses k) 256 < 2 ^ 32 - 1 := by
    intro k hk
    have : sumTo (c.uses k) 256 ≤ weight ones c.uses := by
      rw [weight_ones]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> omega
    omega
  have bit : (c.result != 255).toNat ≤ 1 := by cases (c.result != 255) <;> decide
  obtain ⟨v0, wrote0, used0, front0⟩ := front_there (memory := a.memory.clear 1) (w := w) (h := h) (alpha := (c.result != 255).toNat) ⟨by omega, by omega⟩ bit
  generalize e1 : loop fuel more1 (step1 fuel) _ = d1
  obtain ⟨⟨before1, opaque1⟩, v1, place1, code1, there1⟩ := best_codes e1 rfl light wrote0 used0 (by omega)
  replace before1 : d1.beforeCodes = (fronted (a.memory.clear 1) (w - 1) (h - 1) (c.result != 255).toNat).2 := before1
  replace opaque1 : d1.«opaque» = c.result := opaque1
  (try simp only at there1)
  have up1 := place_up there1.grows 4 (Nat.le_refl _)
  rw [there1.first] at up1
  generalize e2 : EndHead.run fuel _ = d2
  obtain ⟨v2, b2, wrote2, old2, dist2, used2, sum2, few2, bits2, waits2, codes2⟩ := ended e2 rfl there1.wrote there1.used (by omega)
  (try simp only at codes2)
  -- Both kinds of codes, once they are complete
  have whole : ∀ (d : EndHead.State) (codes : Nat → Nat → Nat) (v v' : Nat → Bool) (place : Nat → Nat) (code : Nat → Code) (b : Bits) (m : Memory), Codes ⟨1, 0, false⟩ m b 80 v0 codes c.uses 4 v place code →
      (∀ i < place 4, v' i = v i) → Holds v' (place 4) 4 1 → place 4 + 4 = 8 * d.p.start + d.p.used → d.p.used ≤ 7 →
      (∀ i < 8 * d.p.start, (d.memory 1 ((i / 8 : Nat) : Int)).testBit (i % 8) = v' i) → (∀ i, d.p.bits.testBit i = (decide (i < d.p.used) && v' (8 * d.p.start + i))) → d.p.codes = codes →
      Headed { { d.p with alpha := ((c.result != 255).toNat : Int) } with head := fun i => d.memory 1 (i : Nat) } a.pixels stride w h (c.result != 255).toNat (place 4 + 4) v' place code := by
    intro d codes v v' place code b m there old dist sum few bits waits same
    have up := place_up there.grows
    have up4 := up 4 (Nat.le_refl _)
    rw [there.first] at up4
    refine ⟨sum, by omega, few, bits, waits, front0.agree fun i hi => (old i (by omega)).trans (there.old i hi), there.first, fun k hk => (there.grows k hk).1, fun k hk f i file => ?_, ⟨dist, rfl⟩, fun k hk r hr x hx s which => ?_⟩
    · refine there.reads k hk f i fun j j1 j2 => ?_
      have := (up (k + 1) (by omega)).2.2
      rw [file j j1 j2, old j (by omega)]
    · (try simp only)
      rw [same]
      exact there.leads k hk _ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide)) (cover k hk r hr x hx s which)
  generalize decide (d2.p.size > _) = large
  cases large
  case true =>
    simp only [if_true]
    generalize e3 : loop fuel more2 (step2 fuel) _ = d3
    have back := again wrote0 wrote2 (by omega) used2 (fun i hi => (old2 i (by omega)).trans (there1.old i hi))
    rw [← before1] at back used0
    obtain ⟨opaque3, v3, place3, code3, there3⟩ := flat_codes (uses := c.uses) e3 rfl back used0 (by omega)
    replace opaque3 : d3.«opaque» = c.result := opaque3.trans opaque1
    have up3 := place_up there3.grows 4 (Nat.le_refl _)
    rw [there3.first] at up3
    generalize e4 : EndHead.run fuel _ = d4
    obtain ⟨v4, b4, -, old4, dist4, -, sum4, few4, bits4, waits4, codes4⟩ := ended e4 rfl there3.wrote there3.used (by omega)
    rw [opaque3]
    exact ⟨_, _, v4, place3, code3, bit, none, whole d4 _ v3 v4 place3 code3 _ _ there3 old4 dist4 sum4 few4 bits4 waits4 codes4⟩
  case false =>
    simp only [Bool.false_eq_true, if_false]
    rw [opaque1]
    exact ⟨_, _, v2, place1, code1, bit, none, whole d2 _ v1 v2 place1 code1 _ _ there1 old2 dist2 sum2 few2 bits2 waits2 codes2⟩

end Vp8lPlanPlain

end Kotsubu.Spec.Writer.Followed
