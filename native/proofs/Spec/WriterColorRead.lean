import Spec.WriterColorCodes

/-! # A reader gets the table of colors

The file has the differences of the colors as an image with a single row. `colors_read` says that a reader gets this image from the
codewords of write_colors(), and `table_is` that adding the differences up gives the colors. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code Coding Decoded Group readNext readRest readPixels)

/-- An image whose pixels have these numbers, one behind the other. The reader stops behind the last one. -/
theorem numbers_read {f : File} {i p stop w h : Nat} {v : Nat → Bool} {codes : Nat → Nat → Nat} {g : Group} {r : Nat → Nat} (file : InFile f i p stop v)
    (there : ∀ k < w * h, PixelAt codes v (p + sumTo (fun k => bitsOf (fun c v => codes c v >>> 16) (r k)) k) (r k)) (leads : ∀ k < w * h, LeadsTo codes g (r k))
    (end' : p + sumTo (fun k => bitsOf (fun c v => codes c v >>> 16) (r k)) (w * h) ≤ stop) :
    readPixels { w, h, cacheBits := 0, group := fun _ _ => g } f i = .ok (.make w h fun x y => colorOf (r (y * w + x)), i + sumTo (fun k => bitsOf (fun c v => codes c v >>> 16) (r k)) (w * h)) := by
  let c : Coding := { w, h, cacheBits := 0, group := fun _ _ => g }
  let bits := fun k => bitsOf (fun c v => codes c v >>> 16) (r k)
  have all : ∀ steps k (d : Decoded), k + steps = w * h → d.pixels.size = k → (∀ j < k, d.pixels[j]! = colorOf (r j)) →
      ∃ d' : Decoded, readRest c steps d f (i + sumTo bits k) = .ok (d', i + sumTo bits (w * h)) ∧ ∀ j < w * h, d'.pixels[j]! = colorOf (r j) := by
    intro steps
    induction steps with
    | zero =>
      intro k d e _ same
      obtain rfl : k = w * h := by omega
      exact ⟨d, rfl, same⟩
    | succ steps ih =>
      intro k d e size same
      have lt : k < w * h := by omega
      have next : sumTo bits (k + 1) = sumTo bits k + bitsOf (fun c v => codes c v >>> 16) (r k) := rfl
      have grow : sumTo bits (k + 1) ≤ sumTo bits (w * h) := sumTo_small (by omega)
      have end'' : p + sumTo bits (w * h) ≤ stop := end'
      have one := pixel_read (c := c) (d := d) file (there k lt) (leads k lt) (fun _ _ => rfl) (Nat.le_add_right _ _) (by show p + sumTo bits k + _ ≤ stop; omega)
      rw [show i + (p + sumTo (fun k => bitsOf (fun c v => codes c v >>> 16) (r k)) k - p) = i + sumTo bits k by show i + (p + sumTo bits k - p) = _; omega,
        show i + (p + sumTo (fun k => bitsOf (fun c v => codes c v >>> 16) (r k)) k + bitsOf (fun c v => codes c v >>> 16) (r k) - p) = i + sumTo bits (k + 1) by show i + (p + sumTo bits k + _ - p) = _; omega] at one
      obtain ⟨d', reads, same'⟩ := ih (k + 1) (d.push c (colorOf (r k))) (by omega) (by show (d.pixels.push _).size = k + 1; rw [Array.size_push, size]) (fun j hj => by
        show (d.pixels.push _)[j]! = _
        rw [push_at size]
        by_cases e : j = k
        · rw [if_pos e, e]
        · rw [if_neg e]; exact same j (by omega))
      refine ⟨d', ?_, same'⟩
      have go : d.pixels.size < c.w * c.h := by rw [size]; exact lt
      simp only [readRest, go, if_true, bind, ReaderT.bind, StateT.bind, Except.bind, one]
      exact reads
  obtain ⟨d, reads, same⟩ := all (w * h) 0 ⟨#[], .replicate (Vp8l.cacheSize 0) ⟨0, 0, 0, 0⟩⟩ (by omega) rfl (fun j hj => absurd hj (Nat.not_lt_zero j))
  rw [show i + sumTo bits 0 = i from rfl] at reads
  simp only [readPixels, bind, ReaderT.bind, StateT.bind, Except.bind, pure, ReaderT.pure, StateT.pure, Except.pure]
  rw [show readRest c (w * h) _ f i = _ from reads]
  (try simp only)
  congr 2
  simp only [Grid.make, Grid.mk.injEq, true_and]
  apply Array.ext
  · simp only [Array.size_ofFn]
  · intro j h1 h2
    simp only [Array.size_ofFn] at h2
    simp only [Array.getElem_ofFn]
    rw [show j / w * w + j % w = j by rw [Nat.mul_comm]; exact Nat.div_add_mod j w]
    exact same j h2

/-- The four differences of color i as one number, like a pixel -/
def differenceAt (colors : Nat → Nat) (i : Nat) : Nat := word (changeAt colors i 2) (changeAt colors i 0) (changeAt colors i 1) (changeAt colors i 3)

theorem difference_parts (colors : Nat → Nat) (i : Nat) : differenceAt colors i >>> 8 &&& 255 = changeAt colors i 0 ∧ differenceAt colors i >>> 16 &&& 255 = changeAt colors i 1 ∧
    differenceAt colors i >>> 0 &&& 255 = changeAt colors i 2 ∧ differenceAt colors i >>> 24 &&& 255 = changeAt colors i 3 := by
  have h0 := change_small colors i 0; have h1 := change_small colors i 1; have h2 := change_small colors i 2; have h3 := change_small colors i 3
  simp only [byte_shift, differenceAt, word]
  generalize changeAt colors i 0 = a at *; generalize changeAt colors i 1 = b at *; generalize changeAt colors i 2 = c at *; generalize changeAt colors i 3 = d at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem byte_add {p x : Nat} (hp : p ≤ 2 ^ 32) : (p % 256).toUInt8 + (((x + (2 ^ 32 - p)) % 2 ^ 32) % 256).toUInt8 = (x % 256).toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_add, Nat.toUInt8_eq, UInt8.toNat_ofNat']
  omega

/-- A difference leads from the color before to this one. -/
theorem add_difference {colors : Nat → Nat} {n : Nat} (words : ∀ i < n, colors i < 2 ^ 32) (i : Nat) (inside : i < n) : Vp8l.add (colorOf (previous colors i)) (colorOf (differenceAt colors i)) = colorOf (colors i) := by
  obtain ⟨p0, p1, p2, p3⟩ := difference_parts colors i
  simp only [byte_shift] at p0 p1 p2 p3
  have before : previous colors i < 2 ^ 32 := by cases i with
    | zero => show 0 < 2 ^ 32; decide
    | succ i => exact words i (by omega)
  have mask : ∀ y, y &&& 255 = y % 256 := fun y => Nat.and_two_pow_sub_one_eq_mod y 8
  have shift : channelShift[0]! = 8 ∧ channelShift[1]! = 16 ∧ channelShift[2]! = 0 ∧ channelShift[3]! = 24 := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨s0, s1, s2, s3⟩ := shift
  simp only [changeAt, mask, s0, s1, s2, s3, Nat.shiftRight_eq_div_pow] at p0 p1 p2 p3
  simp only [Vp8l.add, Vp8l.each, colorOf]
  have e0 : differenceAt colors i / 256 % 256 = _ := p0
  have e1 : differenceAt colors i / 65536 % 256 = _ := p1
  have e2 : differenceAt colors i % 256 = (colors i + (2 ^ 32 - previous colors i)) % 2 ^ 32 % 256 := by
    have := p2
    simp only [Nat.pow_zero, Nat.div_one] at this
    exact this
  have e3 : differenceAt colors i / 16777216 % 256 = _ := p3
  rw [e0, e1, e2, e3]
  congr 1
  · exact byte_add (Nat.le_trans (Nat.div_le_self _ _) (Nat.le_of_lt before))
  · exact byte_add (Nat.le_trans (Nat.div_le_self _ _) (Nat.le_of_lt before))
  · exact byte_add (Nat.le_of_lt before)
  · exact byte_add (Nat.le_trans (Nat.div_le_self _ _) (Nat.le_of_lt before))

theorem sums {colors : Nat → Nat} {n : Nat} (words : ∀ i < n, colors i < 2 ^ 32) : ∀ m k, k + m ≤ n → ((List.range' k m).map fun j => colorOf (differenceAt colors j)).scanl Vp8l.add (colorOf (previous colors k)) =
    colorOf (previous colors k) :: (List.range' k m).map fun j => colorOf (colors j) := by
  intro m
  induction m with
  | zero => intro k _; rfl
  | succ m ih =>
    intro k span
    rw [List.range'_succ, List.map_cons, List.map_cons, List.scanl_cons, add_difference words k (by omega)]
    have := ih (k + 1) (by omega)
    rw [show previous colors (k + 1) = colors k from rfl] at this
    rw [this]

/-- **Adding the differences up gives the colors.** -/
theorem table_is {colors : Nat → Nat} {n : Nat} (words : ∀ i < n, colors i < 2 ^ 32) :
    Vp8l.colorTable (Grid.make n 1 fun x y => colorOf (differenceAt colors (y * n + x))).values.toList = ((List.range' 0 n).map fun j => colorOf (colors j)).toArray := by
  have list : (Grid.make n 1 fun x y => colorOf (differenceAt colors (y * n + x))).values.toList = (List.range' 0 n).map fun j => colorOf (differenceAt colors j) := by
    apply List.ext_getElem
    · simp [Grid.make]
    · intro j h1 h2
      simp only [Grid.make, Array.getElem_toList, Array.getElem_ofFn, List.getElem_map, List.getElem_range']
      rw [show j / n * n + j % n = j by rw [Nat.mul_comm]; exact Nat.div_add_mod j n]
      simp
  unfold Vp8l.colorTable
  rw [list]
  have := sums words n 0 (by omega)
  rw [show colorOf (previous colors 0) = ⟨0, 0, 0, 0⟩ by show colorOf 0 = _; simp [colorOf]] at this
  rw [this]; rfl

end Kotsubu.Spec.Writer.Followed
