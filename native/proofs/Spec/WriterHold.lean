import Spec.WriterPlainRead
import Spec.WriterPlainWhole

/-! # The frame that changes nothing

If nothing moves for a longer time than one frame can say, or if a file needs a frame that shows the same as before, repeat_frame() in
native/webp.c writes `hold`: eight bytes that never change. A reader gets a single pixel from them, and it is transparent. -/

namespace Kotsubu.Spec.Writer.Followed

/-- The payload of `hold` in native/webp.c -/
def holdBytes : File := ⟨#[0x2f, 0, 0, 0, 0x10, 0x88, 0x88, 0x08]⟩

/-- One transparent pixel -/
def clear : Picture := pictureOf (fun _ => 0) 1 1 1

set_option maxRecDepth 20000 in
theorem hold_read : Vp8l.readImage holdBytes 0 = .ok (clear, 63) := by rfl

/-- **These bytes are a transparent pixel**, and they keep the strict rules. -/
theorem hold_right : Holding clear holdBytes := by
  have rules : Vp8l.strictCodes holdBytes 1 5 1 40 = .ok () := strict_image (stop := 63) rfl rfl rfl rfl
  have shown := alpha_shown (pixels := fun _ => 0) (stride := 1) (w := 1) (h := 1) (alpha := 1) (fun _ => by decide)
    ⟨fun no => absurd no (by decide), fun all => absurd (all 0 (by decide) 0 (by decide)) (by decide)⟩ (by decide)
  have hint : lowBit holdBytes 36 = .ok 1 := rfl
  have size : holdBytes.size = (63 + 7) / 8 := rfl
  have rest : lowBits holdBytes 63 (8 * ((63 + 7) / 8) - 63) = .ok 0 := rfl
  refine ⟨?_, ?_, 63, hold_read, size, fun i low high => ?_⟩
  · simp only [readVp8l, hold_read, bind, Except.bind, pure, Except.pure]
  · skip
    simp only [Webp.strictVp8l, hold_read, clear, bind, Except.bind, pure, Except.pure, show (pictureOf (fun _ => 0) 1 1 1).h = 1 from rfl, show (pictureOf (fun _ => 0) 1 1 1).w = 1 from rfl, rules, hint, shown, rule, decide_true, if_true,
      size, rest]
  · replace high : i < 64 := high
    obtain rfl : i = 63 := by omega
    rfl

end Kotsubu.Spec.Writer.Followed
