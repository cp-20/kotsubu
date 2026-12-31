import Spec.WriterColorTable
import Spec.WriterPlainWhole
import Spec.WriterGoes

/-! # A reader gets the picture from its table of colors

A file with a table begins with the size and the colors. Behind them are the codes for the indices, and then the indices.
`table_reads` says that a reader who finds these parts gets a picture whose pixels have the colors of their indices. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code Group readImage readBits widthBits undoColorIndexing)

/-- The index of a pixel. A value of the image has those of several neighbors if there are few colors, the leftmost one in the lowest bits. -/
def indexAt (n w : Nat) (value : Nat → Nat) (x y : Nat) : Nat :=
  value (y * Vp8l.divRoundUp w (2 ^ widthBits n) + x / 2 ^ widthBits n) / 2 ^ (8 / 2 ^ widthBits n * (x % 2 ^ widthBits n)) % 2 ^ (8 / 2 ^ widthBits n)

theorem value_at {w h : Nat} {value : Nat → Nat → Color} {x y : Nat} (hx : x < w) (hy : y < h) : (Grid.make w h value).at x y = value x y := by
  have inside : y * w + x < w * h := by
    have : (y + 1) * w ≤ h * w := Nat.mul_le_mul_right _ hy
    rw [Nat.succ_mul] at this; rw [Nat.mul_comm w]; omega
  have size : (Grid.make w h value).values.size = w * h := Array.size_ofFn
  simp only [Grid.at, Grid.get?, show (Grid.make w h value).w = w from rfl, show (Grid.make w h value).h = h from rfl, hx, hy, and_self, if_true, Array.getElem?_eq_getElem (show y * w + x < _ by rw [size]; exact inside), Option.getD_some]
  simp only [Grid.make, Array.getElem_ofFn]
  rw [Nat.mul_comm y w, Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero]

/-- Every pixel uses a byte in the packed image, including the partial byte at the right edge. -/
theorem index_byte {w h x y bits : Nat} (hx : x < w) (hy : y < h) :
    y * Vp8l.divRoundUp w (2 ^ bits) + x / 2 ^ bits < Vp8l.divRoundUp w (2 ^ bits) * h := by
  have column := round_up (bits := bits) hx
  let row := Vp8l.divRoundUp w (2 ^ bits)
  calc
    _ < (y + 1) * row := by rw [Nat.succ_mul]; exact Nat.add_lt_add_left column _
    _ ≤ h * row := Nat.mul_le_mul_right _ hy
    _ = row * h := Nat.mul_comm _ _

/-- **Each pixel gets the color of its index.** -/
theorem colors_back {colors value pixels : Nat → Nat} {n w h stride : Nat} (small : ∀ k < Vp8l.divRoundUp w (2 ^ widthBits n) * h, value k < 256)
    (says : ∀ y < h, ∀ x < w, indexAt n w value x y < n ∧ colors (indexAt n w value x y) = pixels (y * stride + x)) :
    undoColorIndexing ((List.range' 0 n).map fun j => colorOf (colors j)).toArray w (.make (Vp8l.divRoundUp w (2 ^ widthBits n)) h fun x y => indexColor (value (y * Vp8l.divRoundUp w (2 ^ widthBits n) + x))) = pictureOf pixels stride w h := by
  have count : ((List.range' 0 n).map fun j => colorOf (colors j)).toArray.size = n := by simp
  unfold undoColorIndexing pictureOf
  simp only [count, show ∀ (a b : Nat) (g : Nat → Nat → Color), (Grid.make a b g).h = b from fun _ _ _ => rfl]
  simp only [Grid.make, Grid.mk.injEq, true_and]
  apply Array.ext
  · simp only [Array.size_ofFn]
  · intro j h1 h2
    simp only [Array.size_ofFn] at h2
    simp only [Array.getElem_ofFn]
    have some : 0 < w := by
      rcases Nat.eq_zero_or_pos w with z | z
      · rw [z, Nat.zero_mul] at h2; omega
      · exact z
    have hy : j / w < h := Nat.div_lt_of_lt_mul h2
    have hx : j % w < w := Nat.mod_lt _ some
    obtain ⟨low, is⟩ := says (j / w) hy (j % w) hx
    have pixel := value_at (value := fun x y => indexColor (value (y * Vp8l.divRoundUp w (2 ^ widthBits n) + x))) (round_up (bits := widthBits n) hx) hy
    simp only [Grid.make] at pixel
    rw [pixel]
    have green : ∀ s, s < 256 → (indexColor s).g.toNat = s := fun s hs => by
      show s.toUInt8.toNat = s
      simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']; omega
    rw [green _ (small _ (index_byte (bits := widthBits n) hx hy))]
    show (((List.range' 0 n).map fun j => colorOf (colors j)).toArray[indexAt n w value (j % w) (j / w)]?).getD _ = _
    rw [← is]
    simp [low]

/-- The steps of a reader for a table of colors -/
theorem table_transform {f : File} {i m w h next stop : Nat} {g : Group} {d : Grid Color} (size : lowBits f i 8 = .ok m) (cache : lowBits f (i + 8) 1 = .ok 0) (group : Vp8l.readGroup 0 f (i + 8 + 1) = .ok (g, next))
    (pixels : Vp8l.readPixels { w := m + 1, h := 1, cacheBits := 0, group := fun _ _ => g } f next = .ok (d, stop)) :
    Vp8l.readTransform w h 3 f i = .ok ((.colorIndexing (Vp8l.colorTable d.values.toList) w, Vp8l.divRoundUp w (2 ^ widthBits (m + 1))), stop) := by
  simp only [Vp8l.readTransform, Vp8l.readEntropyCodedImage, readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, size, no_cache cache, group, pixels]

theorem strict_table {f : File} {h steps w i next inner : Nat} {t : Vp8l.Transform} (one : lowBits f i 1 = .ok 1) (kind : lowBits f (i + 1) 2 = .ok 3) (image : Vp8l.strictEntropyCodedImage f (i + 3 + 8) = .ok ())
    (this : Vp8l.readTransform w h 3 f (i + 3) = .ok ((t, inner), next)) (more : Vp8l.strictCodes f h steps inner next = .ok ()) : Vp8l.strictCodes f h (steps + 1) w i = .ok () := by
  simp only [Vp8l.strictCodes, bind, Except.bind, pure, Except.pure, one_bit one, kind, this, image, more, if_true, if_false, show ((1 : Nat) = 0) = False by simp, show ((3 : Nat) ≠ 2) = True by simp]

/-- The bits in front of the codes for the indices: the size, the table, and that nothing else is there -/
structure TableHead (v : Nat → Bool) (colors : Nat → Nat) (w h alpha n q : Nat) : Prop where
  front : TableFront v w h alpha n
  table : TableAt 52 v colors n q
  last : Holds v q 2 0
  group : Holds v (q + 2) 1 0

theorem TableAt.agree {v v' : Nat → Bool} {colors : Nat → Nat} {q n stop : Nat} (t : TableAt q v colors n stop) (same : ∀ i < stop, v' i = v i) : TableAt q v' colors n stop :=
  ⟨t.after, t.few, fun f i file => t.reads f i (file.front (Nat.le_refl _) same)⟩

theorem TableHead.agree {v v' : Nat → Bool} {colors : Nat → Nat} {w h alpha n q : Nat} (t : TableHead v colors w h alpha n q) (same : ∀ i < q + 3, v' i = v i) : TableHead v' colors w h alpha n q := by
  have := t.table.after
  exact ⟨t.front.agree fun i hi => same i (by omega), t.table.agree fun i hi => same i (by omega), t.last.agree same (by omega), t.group.agree same (by omega)⟩

/-- **From these parts, the definition of the format reads the picture.** The reader stops behind the last index. -/
theorem table_reads {f : File} {v : Nat → Bool} {colors value pixels : Nat → Nat} {w h stride alpha n q next stop : Nat} {g : Group} (file : InFile f 0 0 stop v) (head : TableHead v colors w h alpha n q)
    (sizes : 1 ≤ w ∧ w ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192) (count : 1 ≤ n ∧ n ≤ 256) (hint : alpha ≤ 1) (words : ∀ i < n, colors i < 2 ^ 32) (inside : q + 3 ≤ stop)
    (group : Vp8l.readGroup 0 f (q + 3) = .ok (g, next)) (strict : Vp8l.strictGroup f 0 (q + 3) = .ok next)
    (main : Vp8l.readPixels { w := Vp8l.divRoundUp w (2 ^ widthBits n), h, cacheBits := 0, group := fun _ _ => g } f next = .ok (.make (Vp8l.divRoundUp w (2 ^ widthBits n)) h fun x y => indexColor (value (y * Vp8l.divRoundUp w (2 ^ widthBits n) + x)), stop))
    (small : ∀ k < Vp8l.divRoundUp w (2 ^ widthBits n) * h, value k < 256) (says : ∀ y < h, ∀ x < w, indexAt n w value x y < n ∧ colors (indexAt n w value x y) = pixels (y * stride + x)) :
    readImage f 0 = .ok (pictureOf pixels stride w h, stop) ∧ Vp8l.strictCodes f h 5 w 40 = .ok () ∧ lowBit f 36 = .ok alpha := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have after := head.table.after
  have front := head.front
  have alphaBits := front.hint.split (c := 1) (d := 3)
  have version : alpha / 2 ^ 1 = 0 := by omega
  rw [version] at alphaBits
  have t1 := front.table.split (c := 1) (d := 11)
  have t2 := t1.2.split (c := 2) (d := 9)
  have t3 := t2.2.split (c := 8) (d := 1)
  rw [show (7 + 8 * (m + 1 - 1)) % 2 ^ 1 = 1 by omega] at t1
  rw [show (7 + 8 * (m + 1 - 1)) / 2 ^ 1 % 2 ^ 2 = 3 by omega] at t2
  rw [show (7 + 8 * (m + 1 - 1)) / 2 ^ 1 / 2 ^ 2 % 2 ^ 8 = m by omega, show (7 + 8 * (m + 1 - 1)) / 2 ^ 1 / 2 ^ 2 / 2 ^ 8 = 0 by omega] at t3
  have last := head.last.split (c := 1) (d := 1)
  have m1 : lowBits f 0 8 = .ok 47 := file.number front.magic (by omega) (by omega) (by decide)
  have m2 : lowBits f 8 14 = .ok (w - 1) := file.number front.width (by omega) (by omega) (by omega)
  have m3 : lowBits f 22 14 = .ok (h - 1) := file.number front.height (by omega) (by omega) (by omega)
  have m4 : lowBits f 36 1 = .ok (alpha % 2 ^ 1) := file.number alphaBits.1 (by omega) (by omega) (by omega)
  have m5 : lowBits f 37 3 = .ok 0 := file.number alphaBits.2 (by omega) (by omega) (by decide)
  have m6 : lowBits f 40 1 = .ok 1 := file.number t1.1 (by omega) (by omega) (by decide)
  have m7 : lowBits f 41 2 = .ok 3 := file.number t2.1 (by omega) (by omega) (by decide)
  have m8 : lowBits f 43 8 = .ok m := file.number t3.1 (by omega) (by omega) (by omega)
  have m9 : lowBits f 51 1 = .ok 0 := file.number t3.2 (by omega) (by omega) (by decide)
  have z1 : lowBits f q 1 = .ok 0 := by have := file.number last.1 (by omega) (by omega) (by decide); rwa [Nat.zero_add, Nat.sub_zero] at this
  have z2 : lowBits f (q + 1) 1 = .ok 0 := by have := file.number last.2 (by omega) (by omega) (by decide); rwa [Nat.zero_add, Nat.sub_zero] at this
  have z3 : lowBits f (q + 1 + 1) 1 = .ok 0 := by have := file.number head.group (by omega) (by omega) (by decide); rwa [Nat.zero_add, Nat.sub_zero] at this
  -- The table
  obtain ⟨g', p, group', strict', image'⟩ := head.table.reads f 52 ((file.behind (p := 52) (by omega)).front (by omega) fun _ _ => rfl)
  rw [show 52 + (q - 52) = q by omega] at image'
  have transform := table_transform (w := w) (h := h) m8 m9 group' image'
  rw [table_is words] at transform
  have transforms := next_transform (steps := 4) (used := []) m6 m7 rfl transform (no_transform (steps := 3) (h := h) z1)
  have picture : Vp8l.strictEntropyCodedImage f 51 = .ok () := by
    simp only [Vp8l.strictEntropyCodedImage, no_cache m9, show (51 : Nat) + 1 = 52 from rfl, strict', bind, Except.bind, pure, Except.pure]
  have image : Vp8l.readSpatiallyCodedImage (Vp8l.divRoundUp w (2 ^ widthBits (m + 1))) h f (q + 1) = .ok (.make (Vp8l.divRoundUp w (2 ^ widthBits (m + 1))) h fun x y => indexColor (value (y * Vp8l.divRoundUp w (2 ^ widthBits (m + 1)) + x)), stop) := by
    simp only [Vp8l.readSpatiallyCodedImage, Vp8l.readGroups, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, no_cache z2, no_groups z3, show q + 1 + 1 + 1 = q + 3 by omega, group, main]
  refine ⟨?_, strict_table m6 m7 picture transform (strict_image z1 z2 z3 strict), by rw [one_bit m4]; congr 1; omega⟩
  simp only [readImage, Vp8l.readImageStream, readBits, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure, m1, show (0 : Nat) + 8 = 8 from rfl, m2, show (8 : Nat) + 14 = 22 from rfl, m3,
    show (22 : Nat) + 14 = 36 from rfl, m4, show (36 : Nat) + 1 = 37 from rfl, m5, show (37 : Nat) + 3 = 40 from rfl, rule, decide_true, if_true, lifted, show w - 1 + 1 = w by omega, show h - 1 + 1 = h by omega, transforms, image]
  exact congrArg (fun p => Except.ok (p, stop)) (colors_back small says)

end Kotsubu.Spec.Writer.Followed
