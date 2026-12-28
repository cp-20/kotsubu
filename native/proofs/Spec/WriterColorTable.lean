import Spec.WriterColorRead
import Spec.WriterIndexCodes

/-! # The head of a file with a table of colors

`WriteTableHead.run` is the C function write_table_head() in native/vp8l.c. It writes the size of the picture, whether a pixel isn't
opaque, and the table of colors. `written` says that a reader finds each of these there. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code Group readPixels)
open Vp8lPlanPlain (Codes mostOf place_up)

/-- From bit q on, there is an image with the differences of n colors: its codes, and then its pixels. -/
structure TableAt (q : Nat) (v : Nat → Bool) (colors : Nat → Nat) (n stop : Nat) : Prop where
  after : q ≤ stop
  few : stop ≤ q + 120000
  reads : ∀ (f : File) (i : Nat), InFile f i q stop v → ∃ g next, Vp8l.readGroup 0 f i = .ok (g, next) ∧ Vp8l.strictGroup f 0 i = .ok next ∧
    readPixels { w := n, h := 1, cacheBits := 0, group := fun _ _ => g } f next = .ok (.make n 1 fun x y => colorOf (differenceAt colors (y * n + x)), i + (stop - q))

namespace WriteColors

/-- In front of the first color -/
def begun (fuel : Nat) (s : State) : State :=
  let s := { s with codes := unknown "write_colors.codes" }
  let s := { s with writeColorCodes := WriteColorCodes.run fuel { s.writeColorCodes with b := s.b, colors := s.colors, n := s.n, codes := s.codes, memory := s.memory } }
  let s := { s with memory := s.writeColorCodes.memory }
  let s := { s with b := s.writeColorCodes.b }
  let s := { s with codes := s.writeColorCodes.codes }
  let s := { s with b := (put s.b 1 4) }
  let s := { s with t := s.b }
  let s := { s with last := 0 }
  { s with i := 0 }

def close (s : State) : State := { s with memory := (spill s.memory s.t).1, t := (spill s.memory s.t).2, b := (spill s.memory s.t).2 }

theorem run_is (fuel : Nat) (a : State) : run fuel a = close (loop fuel more1 (step1 fuel) (begun fuel a)) := rfl

/-- **write_colors() writes the differences of all colors**, and nothing else. -/
theorem written {a : State} {start : Pointer} {q n fuel : Nat} {v : Nat → Bool} (number : a.n = n) (few : n ≤ 256) (before : Wrote start a.memory a.b q v) (low : a.b.used ≤ 8) (enough : 2000 ≤ fuel) :
    ∃ v' stop, Wrote start (run fuel a).memory (run fuel a).b stop v' ∧ (run fuel a).b.used ≤ 7 ∧ (∀ i < q, v' i = v i) ∧ TableAt q v' a.colors n stop := by
  obtain ⟨v1, place, code, codes⟩ := WriteColorCodes.written (a := { a.writeColorCodes with b := a.b, colors := a.colors, n := a.n, codes := unknown "write_colors.codes", memory := a.memory }) (n := n) (fuel := fuel) number few before low enough
  have b1 : (begun fuel a).t = put (WriteColorCodes.run fuel { a.writeColorCodes with b := a.b, colors := a.colors, n := a.n, codes := unknown "write_colors.codes", memory := a.memory }).b 1 4 := rfl
  have b2 : (begun fuel a).memory = (WriteColorCodes.run fuel { a.writeColorCodes with b := a.b, colors := a.colors, n := a.n, codes := unknown "write_colors.codes", memory := a.memory }).memory := rfl
  have b3 : (begun fuel a).codes = (WriteColorCodes.run fuel { a.writeColorCodes with b := a.b, colors := a.colors, n := a.n, codes := unknown "write_colors.codes", memory := a.memory }).codes := rfl
  have b4 : (begun fuel a).colors = a.colors ∧ (begun fuel a).n = a.n ∧ (begun fuel a).i = 0 ∧ (begun fuel a).last = 0 := ⟨rfl, rfl, rfl, rfl⟩
  rw [run_is]
  generalize begun fuel a = s at b1 b2 b3 b4 ⊢
  replace codes : Codes start (WriteColorCodes.run fuel { a.writeColorCodes with b := a.b, colors := a.colors, n := a.n, codes := unknown "write_colors.codes", memory := a.memory }).memory
    (WriteColorCodes.run fuel { a.writeColorCodes with b := a.b, colors := a.colors, n := a.n, codes := unknown "write_colors.codes", memory := a.memory }).b q v
    (WriteColorCodes.run fuel { a.writeColorCodes with b := a.b, colors := a.colors, n := a.n, codes := unknown "write_colors.codes", memory := a.memory }).codes (usesOf a.colors n) 4 v1 place code := codes
  generalize WriteColorCodes.run fuel _ = t at codes b1 b2 b3
  obtain ⟨c1, c2, c3, c4⟩ := b4
  have up := place_up codes.grows
  have p0 := codes.first
  have p4 := up 4 (Nat.le_refl _)
  -- The code for distances
  have used := codes.used
  have zero := codes.wrote.put (x := 1) (c := 4) (by decide) (by omega)
  have short : ∀ i < n, ∀ c < 4, longAt s.codes s.colors i c ≤ 15 ∧ s.codes c (changeAt s.colors i c) &&& 65535 < 2 ^ longAt s.codes s.colors i c := fun i hi c hc => by
    rw [b3, c1]
    have := codes.leads c hc (changeAt a.colors i c) (change_small _ _ _) (Followed.used hi)
    exact ⟨this.1, this.2.1⟩
  obtain ⟨d, isd⟩ : ∃ d, loop fuel more1 (step1 fuel) s = d := ⟨_, rfl⟩
  obtain ⟨v2, all⟩ := all_colors (a := s) (n := n) (p := place 4 + 4) (old := behind (place 4) v1 1) (start := start) (c2.trans number) short c3 c4 (by rw [b1, b2]; exact zero) (by rw [b1, WriteLengths.put_total (by omega)]; omega) (by omega) isd
  rw [b3, c1] at all
  rw [isd]
  have last := all.wrote.spill (by have := all.used; omega)
  have old : ∀ i < place 4, v2 i = v1 i := fun i hi => by rw [all.old i (by omega)]; simp only [behind, hi, if_true]
  have total : ∀ i, bitsOf (fun c v => t.codes c v >>> 16) (differenceAt a.colors i) = sumTo (longAt t.codes a.colors i) 4 := fun i => by
    obtain ⟨d0, d1, d2, d3⟩ := difference_parts a.colors i
    simp only [bitsOf, d0, d1, d2, d3, sumTo, longAt]; omega
  have bits : ∀ k, sumTo (fun k => bitsOf (fun c v => t.codes c v >>> 16) (differenceAt a.colors k)) k = sumTo (fun i => sumTo (longAt t.codes a.colors i) 4) k := fun k => sumTo_same fun j _ => total j
  have most : sumTo (fun i => sumTo (longAt t.codes a.colors i) 4) n ≤ n * 60 := by
    rw [← sumTo_times]
    refine sumTo_less fun i hi => ?_
    have h : ∀ c < 4, longAt t.codes a.colors i c ≤ 15 := fun c hc => by have := (short i hi c hc).1; rw [b3, c1] at this; exact this
    have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
    simp only [sumTo]; omega
  refine ⟨v2, _, last, seven _, fun i hi => by rw [old i (by omega)]; exact codes.old i hi, by omega, by omega, fun f i file => ?_⟩
  -- The five codes
  have part : ∀ c < 4, Reads f (mostOf c) (i + (place c - q)) (code c) (i + (place (c + 1) - q)) := fun c hc => by
    have g := codes.grows c hc
    have u := up c (by omega); have u' := up (c + 1) (by omega)
    have := codes.reads c hc f (i + (place c - q)) ((file.behind (p := place c) (by omega)).front (p := place (c + 1)) (by omega) fun j hj => old j (by omega))
    rw [show i + (place c - q) + (place (c + 1) - place c) = i + (place (c + 1) - q) by omega] at this
    exact this
  have r0 := part 0 (by omega); have r1 := part 1 (by omega); have r2 := part 2 (by omega); have r3 := part 3 (by omega)
  rw [p0, Nat.sub_self, Nat.add_zero] at r0
  have r4 := zero_read (size := 40) file ((Holds.new v1 (place 4) 4 1).agree (n := place 4 + 4) (fun j hj => all.old j hj) (Nat.le_refl _)) (by omega) (by omega) (by decide)
  obtain ⟨group, strict⟩ := five_codes (g := ⟨code 0, code 1, code 2, code 3, .symbol 0⟩) r0 r1 r2 r3 r4
  refine ⟨_, _, group, strict, ?_⟩
  have pixels := numbers_read (w := n) (h := 1) (g := ⟨code 0, code 1, code 2, code 3, .symbol 0⟩) (codes := t.codes) (r := differenceAt a.colors) (file.behind (p := place 4 + 4) (by omega)) (fun k hk => ?_) (fun k hk => ?_)
    (by rw [Nat.mul_one, bits]; exact Nat.le_refl _)
  · rw [pixels, Nat.mul_one, bits]; congr 2; omega
  · -- Where the codewords are
    rw [Nat.mul_one] at hk
    obtain ⟨d0, d1, d2, d3⟩ := difference_parts a.colors k
    have e := all.each k hk
    have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega); have e3 := e 3 (by omega)
    have s1 : sumTo (longAt t.codes a.colors k) 1 = longAt t.codes a.colors k 0 := Nat.zero_add _
    have s2 : sumTo (longAt t.codes a.colors k) 2 = longAt t.codes a.colors k 0 + longAt t.codes a.colors k 1 := by rw [← s1]; rfl
    have s3 : sumTo (longAt t.codes a.colors k) 3 = longAt t.codes a.colors k 0 + longAt t.codes a.colors k 1 + longAt t.codes a.colors k 2 := by rw [← s2]; rfl
    rw [show sumTo (longAt t.codes a.colors k) 0 = 0 from rfl, Nat.add_zero] at e0
    rw [s1] at e1
    rw [s2, ← Nat.add_assoc] at e2
    rw [s3, ← Nat.add_assoc, ← Nat.add_assoc] at e3
    unfold PixelAt
    rw [bits, d0, d1, d2, d3]
    exact ⟨e0, e1, e2, e3⟩
  · rw [Nat.mul_one] at hk
    obtain ⟨d0, d1, d2, d3⟩ := difference_parts a.colors k
    intro c hc s which f i at'
    have leads := fun c hc => (codes.leads c hc (changeAt a.colors k c) (change_small _ _ _) (Followed.used hk)).2.2
    rcases which with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [d0] at at' ⊢; exact leads 0 (by omega) f i at'
    · rw [d1] at at' ⊢; exact leads 1 (by omega) f i at'
    · rw [d2] at at' ⊢; exact leads 2 (by omega) f i at'
    · rw [d3] at at' ⊢; exact leads 3 (by omega) f i at'

end WriteColors

/-- The numbers in front of the table -/
structure TableFront (v : Nat → Bool) (w h alpha n : Nat) : Prop where
  magic : Holds v 0 8 47
  width : Holds v 8 14 (w - 1)
  height : Holds v 22 14 (h - 1)
  hint : Holds v 36 4 alpha
  table : Holds v 40 12 (7 + 8 * (n - 1))

theorem TableFront.agree {v v' : Nat → Bool} {w h alpha n : Nat} (f : TableFront v w h alpha n) (same : ∀ i < 52, v' i = v i) : TableFront v' w h alpha n :=
  ⟨f.magic.agree same (by omega), f.width.agree same (by omega), f.height.agree same (by omega), f.hint.agree same (by omega), f.table.agree same (by omega)⟩

/-- **write_table_head() writes the size and the table of colors.** Its bits are the first ones of the file. -/
theorem WriteTableHead.written {a : WriteTableHead.State} {start : Pointer} {w h n fuel : Nat} {v : Nat → Bool} (width : a.w = w) (height : a.h = h) (count : a.count = n) (sizes : 1 ≤ w ∧ w ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192)
    (few : 1 ≤ n ∧ n ≤ 256) (before : Wrote start a.memory a.b 0 v) (used : a.b.used = 0) (enough : 2000 ≤ fuel) :
    ∃ v' stop, Wrote start (WriteTableHead.run fuel a).memory (WriteTableHead.run fuel a).b stop v' ∧ (WriteTableHead.run fuel a).b.used ≤ 7 ∧
      TableFront v' w h (!(a.opaque != 0)).toNat n ∧ TableAt 52 v' a.colors n stop := by
  have x : ((a.w - 1) % 2 ^ 64).toNat = w - 1 := by omega
  have y : ((a.h - 1) % 2 ^ 64).toNat = h - 1 := by omega
  have table : 7 ||| (((((a.count % 2 ^ 32).toNat + (2 ^ 32 - 1)) % 2 ^ 32) <<< 3) % 2 ^ 32) = 7 + 8 * (n - 1) := by
    have less : ((a.count % 2 ^ 32).toNat + (2 ^ 32 - 1)) % 2 ^ 32 = n - 1 := by omega
    rw [less, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show (n - 1) * 2 ^ 3 < 2 ^ 32 by omega)]
    have := Nat.shiftLeft_add_eq_or_of_lt (show 7 < 2 ^ 3 by decide) (n - 1)
    rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← this, Nat.shiftLeft_eq]; omega
  have alpha : (!(a.opaque != 0)).toNat ≤ 1 := by cases (!(a.opaque != 0)) <;> decide
  have u1 : (put a.b 47 8).used = 8 := by rw [WriteLengths.put_total (by omega), used]
  have u2 : (put (put a.b 47 8) (w - 1) 14).used = 22 := by rw [WriteLengths.put_total (by omega), u1]
  have u3 : (put (put (put a.b 47 8) (w - 1) 14) (h - 1) 14).used = 36 := by rw [WriteLengths.put_total (by omega), u2]
  have u4 : (put (put (put (put a.b 47 8) (w - 1) 14) (h - 1) 14) (!(a.opaque != 0)).toNat 4).used = 40 := by rw [WriteLengths.put_total (by omega), u3]
  have p1 := before.put (x := 47) (c := 8) (by decide) (by omega)
  have p2 := p1.put (x := w - 1) (c := 14) (by omega) (by omega)
  have p3 := p2.put (x := h - 1) (c := 14) (by omega) (by omega)
  have p4 := p3.put (x := (!(a.opaque != 0)).toNat) (c := 4) (by omega) (by omega)
  have s1 := p4.spill (by omega)
  have u5 : (spill a.memory (put (put (put (put a.b 47 8) (w - 1) 14) (h - 1) 14) (!(a.opaque != 0)).toNat 4)).2.used ≤ 7 := seven _
  have p5 := s1.put (x := 7 + 8 * (n - 1)) (c := 12) (by omega) (by omega)
  have u6 := WriteLengths.put_total (b := (spill a.memory (put (put (put (put a.b 47 8) (w - 1) 14) (h - 1) 14) (!(a.opaque != 0)).toNat 4)).2) (x := 7 + 8 * (n - 1)) (c := 12) (by omega)
  have s2 := p5.spill (by omega)
  have run : WriteTableHead.run fuel a = (let s := { a with b := (put a.b 47 8) }
      let s := { s with b := (put s.b ((s.w - 1) % 2 ^ 64).toNat 14) }
      let s := { s with b := (put s.b ((s.h - 1) % 2 ^ 64).toNat 14) }
      let s := { s with b := (put s.b (!(s.opaque != 0)).toNat 4) }
      let after := spill s.memory s.b
      let s := { s with memory := after.1 }
      let s := { s with b := after.2 }
      let s := { s with b := (put s.b (7 ||| (((((s.count % 2 ^ 32).toNat + (2 ^ 32 - 1)) % 2 ^ 32) <<< 3) % 2 ^ 32)) 12) }
      let after := spill s.memory s.b
      let s := { s with memory := after.1 }
      let s := { s with b := after.2 }
      let s := { s with writeColors := WriteColors.run fuel { s.writeColors with b := s.b, colors := s.colors, n := s.count, memory := s.memory } }
      let s := { s with memory := s.writeColors.memory }
      { s with b := s.writeColors.b }) := rfl
  rw [run]
  simp only [x, y, table]
  obtain ⟨v', stop, wrote, low, old, colors⟩ := WriteColors.written (a := { a.writeColors with
      b := (spill (spill a.memory (put (put (put (put a.b 47 8) (w - 1) 14) (h - 1) 14) (!(a.opaque != 0)).toNat 4)).1 (put (spill a.memory (put (put (put (put a.b 47 8) (w - 1) 14) (h - 1) 14) (!(a.opaque != 0)).toNat 4)).2 (7 + 8 * (n - 1)) 12)).2,
      colors := a.colors, n := a.count,
      memory := (spill (spill a.memory (put (put (put (put a.b 47 8) (w - 1) 14) (h - 1) 14) (!(a.opaque != 0)).toNat 4)).1 (put (spill a.memory (put (put (put (put a.b 47 8) (w - 1) 14) (h - 1) 14) (!(a.opaque != 0)).toNat 4)).2 (7 + 8 * (n - 1)) 12)).1 })
    (n := n) (fuel := fuel) (q := 52) count few.2 s2 (Nat.le_trans (seven _) (by decide)) enough
  refine ⟨v', stop, wrote, low, TableFront.agree ?_ old, colors⟩
  constructor
  all_goals repeat first | exact Holds.new _ _ _ _ | refine Holds.keep ?_ (by decide) _

end Kotsubu.Spec.Writer.Followed
