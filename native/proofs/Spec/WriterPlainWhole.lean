import Spec.WriterPlainRead
import Spec.Files
import Spec.Strict

/-! # The simple way is lossless

`lossless` is about the two C functions of the simple way, one after the other: vp8l_plan_plain() makes a plan for some pixels, and
vp8l_write_plain() writes it. If memory doesn't run out, the new bytes are a file from which `readVp8l`, the definition of the
format, reads the same pixels, and the bytes before them stay. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (readImage)
open Vp8lPlanPlain (lengths)

/-- The file with these n bytes -/
def fileOf (bytes : Nat → Nat) (n : Nat) : File := ⟨Array.ofFn fun i : Fin n => (bytes i).toUInt8⟩

theorem fileOf_size (bytes : Nat → Nat) (n : Nat) : (fileOf bytes n).size = n := by
  show (Array.ofFn _).size = n
  exact Array.size_ofFn

theorem fileOf_bit {bytes : Nat → Nat} {n i : Nat} (inside : i < 8 * n) : lowBit (fileOf bytes n) i = .ok ((bytes (i / 8)).testBit (i % 8)).toNat := by
  have at' : i / 8 < (fileOf bytes n).size := by rw [fileOf_size]; omega
  have value : byte (fileOf bytes n) (i / 8) = .ok (bytes (i / 8) % 256) := by
    unfold byte
    rw [dif_pos at']
    have : (fileOf bytes n)[i / 8] = (bytes (i / 8)).toUInt8 := by
      show (Array.ofFn _)[i / 8] = _
      exact Array.getElem_ofFn _
    rw [this]; simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
  simp only [lowBit, value, bind, Except.bind, pure, Except.pure]
  congr 1
  rw [Nat.toNat_testBit]
  have split : 2 ^ 8 = 2 ^ (i % 8) * (2 * 2 ^ (7 - i % 8)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  rw [show (256 : Nat) = 2 ^ 8 from rfl, split, Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

theorem zero_bits {f : File} {i n : Nat} (h : ∀ j < n, lowBit f (i + j) = .ok 0) : lowBits f i n = .ok 0 :=
  number_read (Nat.two_pow_pos n) fun j hj => by rw [h j hj, Nat.zero_testBit]; rfl

/-- The payload of a VP8L chunk with this picture. It keeps all rules of the format, and nothing follows the last pixel: the other bits of the last byte are 0. -/
structure Holding (p : Picture) (f : File) : Prop where
  reads : readVp8l f = .ok p
  strict : Webp.strictVp8l f = .ok ()
  clean : ∃ stop, readImage f 0 = .ok (p, stop) ∧ f.size = (stop + 7) / 8 ∧ ∀ i, stop ≤ i → i < 8 * f.size → lowBit f i = .ok 0

/-- The bit in the head says whether any pixel isn't opaque. -/
theorem alpha_shown_in {pixels : Nat → Nat} {stride w h alpha : Nat} (words : ∀ r < h, ∀ x < w, pixels (r * stride + x) < 2 ^ 32) (hint : alpha = 0 ↔ ∀ r < h, ∀ x < w, pixels (r * stride + x) >>> 24 = 255) (small : alpha ≤ 1) :
    (if (pictureOf pixels stride w h).values.any (fun c => c.a ≠ 255) then 1 else 0) = alpha := by
  have value : ∀ x, ((colorOf x).a = 255) = (x >>> 24 % 256 = 255) := fun x => by
    apply propext
    rw [← UInt8.toNat_inj, Nat.shiftRight_eq_div_pow]
    simp only [colorOf, Nat.toUInt8_eq, UInt8.toNat_ofNat']
    rw [show x / 16777216 % 256 % 2 ^ 8 = x / 2 ^ 24 % 256 by omega]; rfl
  by_cases all : ∀ r < h, ∀ x < w, pixels (r * stride + x) >>> 24 = 255
  · rw [hint.mpr all, if_neg]
    rw [Array.any_eq_true]
    rintro ⟨i, hi, no⟩
    simp only [pictureOf, Grid.make, Array.size_ofFn] at hi
    simp only [pictureOf, Grid.make, Array.getElem_ofFn, ne_eq, value, decide_eq_true_eq] at no
    have some : 0 < w := by
      rcases Nat.eq_zero_or_pos w with z | z
      · rw [z, Nat.zero_mul] at hi; omega
      · exact z
    rw [all (i / w) (Nat.div_lt_of_lt_mul hi) (i % w) (Nat.mod_lt _ some)] at no
    exact no rfl
  · have one : alpha = 1 := by
      have : alpha ≠ 0 := fun z => all (hint.mp z)
      omega
    rw [one, if_pos]
    rw [Array.any_eq_true]
    simp only [Classical.not_forall] at all
    obtain ⟨r, hr, x, hx, no⟩ := all
    have inside : r * w + x < w * h := by
      have : (r + 1) * w ≤ h * w := Nat.mul_le_mul_right _ hr
      rw [Nat.succ_mul, Nat.mul_comm h] at this; omega
    obtain ⟨down, across⟩ := place_of (y := r) hx
    refine ⟨r * w + x, by simp only [pictureOf, Grid.make, Array.size_ofFn]; exact inside, ?_⟩
    simp only [pictureOf, Grid.make, Array.getElem_ofFn, ne_eq, value, decide_eq_true_eq, down, across]
    have few := words r hr x hx
    rw [Nat.mod_eq_of_lt (by rw [Nat.shiftRight_eq_div_pow]; omega)]; exact no

theorem alpha_shown {pixels : Nat → Nat} {stride w h alpha : Nat} (words : ∀ j, pixels j < 2 ^ 32) (hint : alpha = 0 ↔ ∀ r < h, ∀ x < w, pixels (r * stride + x) >>> 24 = 255) (small : alpha ≤ 1) :
    (if (pictureOf pixels stride w h).values.any (fun c => c.a ≠ 255) then 1 else 0) = alpha := by
  exact alpha_shown_in (fun _ _ _ _ => words _) hint small

namespace Vp8lWritePlain

attribute [local irreducible] WriteRows.run Vp8lPlanPlain.run

/-- **A file of the simple way has exactly the pixels that were given**, or memory ran out. -/
theorem lossless {others : Given} {bytes : Memory → Output → Nat → Nat} {Fails : Prop} (promised : Delivers others bytes Fails) {a : State} {q : Vp8lPlanPlain.State} {stride w h fuel fuel' : Nat}
    (width : a.w = w) (height : a.h = h) (far : a.stride = stride) (sizes : 1 ≤ w ∧ w ≤ stride ∧ stride ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192) (words : ∀ j, a.pixels j < 2 ^ 32)
    (same : q.w = a.w ∧ q.h = a.h ∧ q.stride = a.stride ∧ q.pixels = a.pixels) (plan : a.p = (Vp8lPlanPlain.run fuel' q).p)
    (fits : a.out.size < 2 ^ 32) (enough : 10000 ≤ fuel) (enough' : 10000 ≤ fuel') :
    ((run others fuel a).result = 0 ∧ Fails) ∨
      ((run others fuel a).result = 1 ∧ (run others fuel a).out.size = a.out.size + a.p.size ∧
        (∀ i < a.out.size, bytes (run others fuel a).memory (run others fuel a).out i = bytes a.memory a.out i) ∧
        Holding (pictureOf a.pixels stride w h) (fileOf (fun i => bytes (run others fuel a).memory (run others fuel a).out (a.out.size + i)) a.p.size)) := by
  have planned := Vp8lPlanPlain.planned (a := q) (stride := stride) (w := w) (h := h) (fuel := fuel') (same.1.trans width) (same.2.1.trans height) (same.2.2.1.trans far) sizes enough'
  obtain ⟨alpha, n, v, place, code, small, hint, head⟩ := Vp8lPlanPlain.planned_head (a := q) (stride := stride) (w := w) (h := h) (fuel := fuel') (same.1.trans width) (same.2.1.trans height) (same.2.2.1.trans far) sizes (by rw [same.2.2.2]; exact words) enough'
  rw [← plan, same.2.2.2] at planned head
  rw [same.2.2.2] at hint
  obtain ⟨used, -, short', size⟩ := planned
  have w1 := sizes.1; have h1 := sizes.2.2.2.1
  have reach := Vp8lPlanPlain.reach_is far width height sizes
  have most : allBits (lengths a.p) a.pixels stride w h ≤ 8192 * (8192 * 60) :=
    Nat.le_trans (allBits_most short' a.pixels stride w h) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
  have headSize := head.size
  have headFew := head.few
  have short : ∀ r < h, ∀ x < w, Short a.p.codes (restOf a.pixels stride (r * stride) x) := fun r hr x hx c hc s which => by
    have := head.leads c hc r hr x hx s which
    exact ⟨this.1, this.2.1⟩
  simp only [run, reach]
  have first := promised.write a.calls a.memory a.out a.p.head a.p.start
  generalize others.outputWrite a.calls a.memory a.out a.p.head a.p.start = f at first ⊢
  rcases first with ⟨fine, size1, kept1, new1⟩ | ⟨zero, fails⟩
  · have c1 : (!(f.result != 0)) = false := by simpa using fine
    simp only [c1, Bool.false_eq_true, if_false]
    have begun : Sent (bytes f.memory f.o) f.o.size { out := Pointer.nowhere, bits := a.p.bits, used := a.p.used } a.out.size n v :=
      ⟨a.p.start, size1, headSize, fun i hi => by rw [new1 _ (by omega)]; exact head.bits i hi, head.waits⟩
    have rows := WriteRows.sent promised
      (a := { a.writeRows with out := f.o, b := { out := Pointer.nowhere, bits := a.p.bits, used := a.p.used }, p := a.p, pixels := a.pixels, reach := (h - 1) * stride + w, stride := a.stride, w := a.w, memory := f.memory, calls := a.calls + 1 })
      (stride := stride) (w := w) (rows := h) (base := a.out.size) (n := n) (v := v) (fuel := fuel) used begun short short' width far rfl sizes enough
    generalize WriteRows.run others fuel _ = g at rows ⊢
    rcases rows with ⟨zero, fails⟩ | ⟨one, used2, kept2, v', sent, old, there⟩
    · simp only [zero, show (!((0 : Int) != 0)) = true from rfl, if_true]; exact Or.inl ⟨trivial, fails⟩
    · (try simp only at kept2 sent there)
      simp only [one, show (!((1 : Int) != 0)) = false from rfl, Bool.false_eq_true, if_false]
      have last := promised.write g.calls g.memory g.out (fun _ => g.b.bits % 2 ^ 8) (decide (g.b.used > 0)).toNat
      generalize others.outputWrite g.calls g.memory g.out (fun _ => g.b.bits % 2 ^ 8) (decide (g.b.used > 0)).toNat = e at last ⊢
      rcases last with ⟨fine3, size3, kept3, new3⟩ | ⟨zero, fails⟩
      · have c3 : (e.result != 0) = true := by simpa using fine3
        obtain ⟨k, full, sum, bits, waits⟩ := sent
        have waiting : (decide (g.b.used > 0)).toNat = (g.b.used + 7) / 8 := by
          by_cases z : g.b.used > 0
          · simp only [z, decide_true, Bool.toNat_true]; omega
          · simp only [z, decide_false, Bool.toNat_false]; omega
        rw [waiting] at size3 new3
        have exact' : a.p.size = k + (g.b.used + 7) / 8 := by omega
        have equal : (e.o.size + (2 ^ 32 - a.out.size)) % 2 ^ 32 = a.p.size := by omega
        simp only [c3, equal, beq_self_eq_true, if_true]
        refine Or.inr ⟨trivial, by omega, fun i hi => ((kept3 i (by omega)).trans (kept2 i hi)).trans (kept1 i hi), ?_⟩
        -- Each bit of the new file
        have stop : (n + allBits (lengths a.p) a.pixels stride w h + 7) / 8 = a.p.size := by omega
        have value : ∀ i < 8 * a.p.size, lowBit (fileOf (fun i => bytes e.memory e.o (a.out.size + i)) a.p.size) i = .ok (decide (i < n + allBits (lengths a.p) a.pixels stride w h) && v' i).toNat := by
          intro i hi
          rw [fileOf_bit hi]
          (try simp only)
          by_cases low : i < 8 * k
          · rw [kept3 _ (by omega), bits i low, show decide (i < n + allBits (lengths a.p) a.pixels stride w h) = true from decide_eq_true (by omega), Bool.true_and]
          · have here := new3 0 (by omega)
            rw [show a.out.size + i / 8 = g.out.size + 0 by omega, here, Nat.testBit_mod_two_pow, waits (i % 8), show 8 * k + i % 8 = i by omega,
              show decide (i % 8 < 8) = true from decide_eq_true (by omega), Bool.true_and]
            congr 3
            exact decide_eq_decide.mpr (by omega)
        have file : InFile (fileOf (fun i => bytes e.memory e.o (a.out.size + i)) a.p.size) 0 0 (n + allBits (lengths a.p) a.pixels stride w h) v' := fun j _ hj => by
          rw [show 0 + (j - 0) = j by omega, value j (by omega), decide_eq_true hj, Bool.true_and]
        obtain ⟨back, codes, bit⟩ := reads_back head ⟨w1, sizes.2.1, by omega, h1, sizes.2.2.2.2⟩ small words file old there rfl
        have zeros : ∀ i, n + allBits (lengths a.p) a.pixels stride w h ≤ i → i < 8 * a.p.size → lowBit (fileOf (fun i => bytes e.memory e.o (a.out.size + i)) a.p.size) i = .ok 0 := fun i h1 h2 => by
          rw [value i h2, decide_eq_false (by omega), Bool.false_and]; rfl
        refine ⟨?_, ?_, _, back, by rw [fileOf_size]; exact stop.symm, fun i h1 h2 => zeros i h1 (by rw [fileOf_size] at h2; exact h2)⟩
        · simp only [readVp8l, back, bind, Except.bind, pure, Except.pure]
        · have shown := alpha_shown words hint small
          have rest := zero_bits (f := fileOf (fun i => bytes e.memory e.o (a.out.size + i)) a.p.size) (i := n + allBits (lengths a.p) a.pixels stride w h) (n := 8 * a.p.size - (n + allBits (lengths a.p) a.pixels stride w h))
            fun j hj => zeros _ (by omega) (by omega)
          simp only [Webp.strictVp8l, back, bind, Except.bind, pure, Except.pure, show (pictureOf a.pixels stride w h).h = h from rfl, show (pictureOf a.pixels stride w h).w = w from rfl, codes, bit, shown, rule, decide_true, if_true,
            fileOf_size, stop, rest]
      · simp only [zero, show ((0 : Int) != 0) = false from rfl, Bool.false_eq_true, if_false]; exact Or.inl ⟨trivial, fails⟩
  · simp only [zero, show (!((0 : Int) != 0)) = true from rfl, if_true]; exact Or.inl ⟨trivial, fails⟩

end Vp8lWritePlain

/-! ## The promises can be kept

If no output could keep the promises of `Delivers`, the theorem would say nothing. This one does: it has a single array that is long
enough, so memory never runs out. -/

def simplest : Given where
  outputWrite := fun _ m o data n => { o := { o with size := o.size + n }, memory := fun b i => if b = 2 ∧ (o.size : Int) ≤ i ∧ i < ((o.size + n : Nat) : Int) then data (i - o.size).toNat else m b i, result := 1 }
  outputSpace := fun _ m o _ room => { o := o, room := room, memory := m, result := ⟨2, (o.size : Int), false⟩ }
  outputUsed := fun _ m o k => { o := { o with size := o.size + k }, memory := m }

theorem simplest_delivers : Delivers simplest (fun m _ i => m 2 (i : Nat)) False where
  write := fun c m o data n => by
    refine Or.inl ⟨show (1 : Int) ≠ 0 from by decide, rfl, fun i hi => ?_, fun i hi => ?_⟩
    · show (if (2 : Nat) = 2 ∧ (o.size : Int) ≤ (i : Int) ∧ (i : Int) < ((o.size + n : Nat) : Int) then _ else m 2 i) = m 2 i
      rw [if_neg (by omega)]
    · show (if (2 : Nat) = 2 ∧ (o.size : Int) ≤ ((o.size + i : Nat) : Int) ∧ ((o.size + i : Nat) : Int) < ((o.size + n : Nat) : Int) then data (((o.size + i : Nat) : Int) - o.size).toNat else _) = data i
      rw [if_pos (by omega)]; congr 1; omega
  space := fun c m o n room => Or.inl ⟨rfl, rfl, fun _ _ => rfl⟩
  used := fun c m o n room _ c' m' k _ kept => ⟨rfl, fun i hi => kept 2 (i : Nat) (Or.inr (by have hi : i < o.size := hi; show ((i : Nat) : Int) < (o.size : Int); omega)), fun i _ => by
    show m' 2 ((o.size + i : Nat) : Int) = m' 2 ((o.size : Int) + (i : Int)); rw [Int.natCast_add]⟩

/-- With such an output, vp8l_write_plain() never fails. -/
theorem simplest_lossless {a : Vp8lWritePlain.State} {q : Vp8lPlanPlain.State} {stride w h : Nat} (width : a.w = w) (height : a.h = h) (far : a.stride = stride)
    (sizes : 1 ≤ w ∧ w ≤ stride ∧ stride ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192) (words : ∀ j, a.pixels j < 2 ^ 32) (same : q.w = a.w ∧ q.h = a.h ∧ q.stride = a.stride ∧ q.pixels = a.pixels)
    (plan : a.p = (Vp8lPlanPlain.run 10000 q).p) (empty : a.out.size = 0) :
    Holding (pictureOf a.pixels stride w h) (fileOf (fun i => (Vp8lWritePlain.run simplest 10000 a).memory 2 (i : Nat)) a.p.size) := by
  rcases Vp8lWritePlain.lossless simplest_delivers width height far sizes words same plan (by rw [empty]; decide) (Nat.le_refl _) (Nat.le_refl _) with ⟨-, no⟩ | ⟨-, -, -, holds⟩
  · exact absurd no id
  · rw [empty] at holds
    simp only [Nat.zero_add] at holds
    exact holds

end Kotsubu.Spec.Writer.Followed
