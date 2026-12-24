import Spec.Vp8

/-! # WebP files (RFC 9649) -/

namespace Kotsubu.Spec

/-- The simplest container only: the header of a RIFF file, and then a VP8 chunk
    (2.4, 2.5). A chunk with an odd size has another byte behind it. -/
def readWebp (f : File) : Read Movie := do
  let size ← little f 4 4
  let length ← little f 16 4
  if !hasAt f 12 (ascii "VP8 ") || size != 12 + length + length % 2 then .error (.undefined "Webp")
  let video ← readVp8 (← part f 20 length)
  return { w := video.w, h := video.h, steps := [{ place := ⟨0, 0, video.w, video.h⟩, image := .video video }] }

end Kotsubu.Spec
