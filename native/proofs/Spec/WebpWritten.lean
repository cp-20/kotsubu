import Spec.WebpChunks
import Spec.Strict

/-! # What a program reads from an animated WebP file that we write

The writer puts a head at the start of the file, and then one frame after the other. `written` says: if a file has
these bytes at these places, the definition reads exactly the size, the places, the times and the plays that they
stand for, and the pictures that are in the payloads. Nothing here knows what a payload contains. -/

namespace Kotsubu.Spec.Webp.Written

open Places (at0 at0_small)
open GifPlaces (at0_extract)

/- ---- Bytes at a place ---- -/

/-- The file has these bytes from place p on. -/
def Has (f : File) : Nat → List Nat → Prop
  | p, [] => p ≤ f.size
  | p, b :: more => p < f.size ∧ at0 f p = b ∧ Has f (p + 1) more

/-- A number of n bytes, whose first byte counts the least, and then more -/
def low : (n v : Nat) → List Nat → List Nat
  | 0, _, more => more
  | n + 1, v, more => v % 256 :: low n (v / 256) more

theorem byte_at {f : File} {p : Nat} (less : p < f.size) : byte f p = .ok (at0 f p) := by
  simp [byte, at0, less]

theorem Has.byte {f : File} {p b : Nat} {more : List Nat} (has : Has f p (b :: more)) : byte f p = .ok b := by
  obtain ⟨less, rfl, _⟩ := has
  exact byte_at less

theorem Has.inside {f : File} : ∀ {l : List Nat} {p : Nat}, Has f p l → p + l.length ≤ f.size
  | [], p, has => has
  | _ :: more, p, has => by
    have := Has.inside has.2.2
    simp only [List.length_cons]
    omega

theorem Has.little {f : File} : ∀ {n v p : Nat} {more : List Nat}, Has f p (low n v more) → v < 256 ^ n → little f p n = .ok v
  | 0, v, p, more, _, small => by
    have : v = 0 := by simpa using small
    simp [Spec.little, this]
  | n + 1, v, p, more, has, small => by
    have less : v / 256 < 256 ^ n := by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [Nat.pow_succ] using small
    have rest := Has.little (n := n) has.2.2 less
    simp only [Spec.little, Has.byte has, rest, bind, Except.bind, pure, Except.pure]
    congr 1
    omega

theorem Has.skip {f : File} : ∀ {n v p : Nat} {more : List Nat}, Has f p (low n v more) → Has f (p + n) more
  | 0, _, _, _, has => has
  | n + 1, v, p, more, has => by
    have := Has.skip (n := n) has.2.2
    rwa [show p + (n + 1) = p + 1 + n by omega]

/-- The same bytes in a part of the file -/
theorem Has.within {f : File} {o n : Nat} (room : o + n ≤ f.size) : ∀ {l : List Nat} {i : Nat}, Has f (o + i) l → i + l.length ≤ n →
    Has (f.extract o (o + n)) i l
  | [], i, _, less => by
    simp only [Has, ByteArray.size_extract]
    simp only [List.length_nil] at less
    omega
  | b :: more, i, has, less => by
    simp only [List.length_cons] at less
    refine ⟨by rw [ByteArray.size_extract]; omega, ?_, Has.within room (i := i + 1) has.2.2 (by omega)⟩
    rw [at0_extract f o n i room (by omega)]
    exact has.2.1

/- ---- Chunks ---- -/

theorem rule_true {name : String} {holds : Bool} (h : holds = true) : rule name holds = .ok () := by simp [rule, h]

theorem part_at {f : File} {i n : Nat} (inside : i + n ≤ f.size) : part f i n = .ok (f.extract i (i + n)) := by
  simp only [part, rule_true (decide_eq_true inside), bind, Except.bind, pure, Except.pure]

/-- The chunk at place p, if the ones behind it are known -/
theorem chunk {f : File} {p a b c d n steps : Nat} {more : List Nat} {others : List Chunk} (has : Has f p (a :: b :: c :: d :: low 4 n more))
    (small : n < 2 ^ 32) (inside : p + 8 + n + n % 2 ≤ f.size) (rest : readChunks f steps (p + 8 + n + n % 2) = .ok others) :
    readChunks f (steps + 1) p = .ok ({ fourCC := [a, b, c, d], payload := f.extract (p + 8) (p + 8 + n) } :: others) := by
  have h1 := has.2.2
  have h2 := h1.2.2
  have h3 := h2.2.2
  have h4 : Has f (p + 4) (low 4 n more) := h3.2.2
  have names : (List.range 4).mapM (fun k => byte f (p + k)) = .ok [a, b, c, d] := by
    rw [show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.mapM_cons, List.mapM_nil, show byte f (p + 0) = .ok a from has.byte, show byte f (p + 1) = .ok b from h1.byte,
      show byte f (p + 2) = .ok c from h2.byte, show byte f (p + 3) = .ok d from h3.byte, bind, Except.bind, pure, Except.pure]
  have size := h4.little small
  unfold readChunks
  rw [ite_eq_right (by omega), names]
  simp only [size, part_at (show p + 8 + n ≤ f.size by omega), rule_true (decide_eq_true inside), rest, bind, Except.bind, pure, Except.pure]

section
variable {f : File} {o n : Nat} (whole : o + n = f.size)
include whole

theorem byte_within (j : Nat) : byte (f.extract o (o + n)) j = byte f (o + j) := by
  have size : (f.extract o (o + n)).size = n := by rw [ByteArray.size_extract]; omega
  by_cases less : j < n
  · rw [byte_at (by omega), byte_at (by omega), at0_extract f o n j (by omega) less]
  · simp [byte, size, show ¬o + j < f.size by omega, less]

theorem little_within : ∀ m j : Nat, little (f.extract o (o + n)) j m = little f (o + j) m
  | 0, _ => rfl
  | m + 1, j => by simp only [little, byte_within whole, little_within m (j + 1), Nat.add_assoc]

theorem part_within (j m : Nat) : part (f.extract o (o + n)) j m = part f (o + j) m := by
  have size : (f.extract o (o + n)).size = n := by rw [ByteArray.size_extract]; omega
  by_cases less : j + m ≤ n
  · rw [part_at (by omega), part_at (by omega), ByteArray.extract_extract, Nat.min_eq_left (by omega), Nat.add_assoc]
  · simp [part, rule, size, show ¬o + j + m ≤ f.size by omega, less, bind, Except.bind]

/-- The last part of a file has the same chunks as the file. -/
theorem chunks_within : ∀ steps i : Nat, readChunks (f.extract o (o + n)) steps i = readChunks f steps (o + i)
  | 0, _ => rfl
  | steps + 1, i => by
    have size : (f.extract o (o + n)).size = n := by rw [ByteArray.size_extract]; omega
    unfold readChunks
    simp only [size, byte_within whole, little_within whole, part_within whole, chunks_within steps, Nat.add_assoc,
      show (i = n) = (o + i = f.size) from propext ⟨fun h => by omega, fun h => by omega⟩,
      show ∀ m : Nat, (i + m ≤ n) = (o + (i + m) ≤ f.size) from fun m => propext ⟨fun h => by omega, fun h => by omega⟩]
end

/- ---- One frame ---- -/

/-- What the writer wants to show, and the bytes of the payload for its picture -/
structure Frame where
  place : Rect
  time : Nat
  front : Bool
  image : Image
  size : Nat

def Frame.step (w : Frame) : Step := { place := w.place, image := w.image, front := w.front, after := .keep, time := w.time }

/-- The numbers of a frame that such a file can have -/
structure Frame.Good (w : Frame) (width height : Nat) : Prop where
  corner : w.place.x % 2 = 0 ∧ w.place.y % 2 = 0
  sides : 1 ≤ w.place.w ∧ 1 ≤ w.place.h
  inside : w.place.x + w.place.w ≤ width ∧ w.place.y + w.place.h ≤ height
  time : w.time < 2 ^ 24
  size : w.size + 16 < 2 ^ 32 ∧ w.size % 2 = 0

/-- The 24 bytes in front of a payload -/
def Frame.head (w : Frame) : List Nat :=
  65 :: 78 :: 77 :: 70 :: low 4 (16 + w.size) (low 3 (w.place.x / 2) (low 3 (w.place.y / 2) (low 3 (w.place.w - 1) (low 3 (w.place.h - 1)
    (low 3 w.time [if w.front then 0 else 2])))))

/-- These bytes are a picture of this size, and nothing else. This is all that a frame needs to know about its payload. -/
def Shows (payload : File) (w h : Nat) (image : Image) : Prop :=
  ∃ chunks, readChunks payload payload.size 0 = .ok chunks ∧ (chunks.all fun c => c.is "ALPH" || c.is "VP8 " || c.is "VP8L" || c.place.isNone) = true ∧
    readFrame chunks = .ok (w, h, image)

/-- The frame w is at place p. -/
structure Frame.At (w : Frame) (f : File) (width height p : Nat) : Prop where
  good : w.Good width height
  head : Has f p w.head
  inside : p + 24 + w.size ≤ f.size
  payload : Shows (f.extract (p + 24) (p + 24 + w.size)) w.place.w w.place.h w.image

theorem low_length : ∀ (n v : Nat) (more : List Nat), (low n v more).length = n + more.length
  | 0, _, _ => by simp [low]
  | n + 1, _, _ => by simp only [low, List.length_cons, low_length n]; omega

theorem Frame.At.reads {w : Frame} {f : File} {width height p : Nat} (here : w.At f width height p) (wide : width ≤ 2 ^ 24) (high : height ≤ 2 ^ 24) :
    readAnimationFrame width height (f.extract (p + 8) (p + 8 + (16 + w.size))) = .ok w.step := by
  obtain ⟨⟨⟨evenX, evenY⟩, ⟨someW, someH⟩, ⟨insideX, insideY⟩, short, small, even⟩, head, inside, chunks, all, only, picture⟩ := here
  have room : p + 8 + (16 + w.size) ≤ f.size := by omega
  have numbers : Has f (p + 8) (low 3 (w.place.x / 2) (low 3 (w.place.y / 2) (low 3 (w.place.w - 1) (low 3 (w.place.h - 1)
      (low 3 w.time [if w.front then 0 else 2]))))) := Has.skip (n := 4) (p := p + 4) head.2.2.2.2.2.2.2.2
  have h0 := numbers.within (i := 0) room (by simp only [low_length, List.length_cons, List.length_nil]; omega)
  generalize same : f.extract (p + 8) (p + 8 + (16 + w.size)) = g at h0 ⊢
  have size : g.size = 16 + w.size := by rw [← same, ByteArray.size_extract]; omega
  have h3 : Has g 3 _ := h0.skip
  have h6 : Has g 6 _ := h3.skip
  have h9 : Has g 9 _ := h6.skip
  have h12 : Has g 12 _ := h9.skip
  have h15 : Has g 15 _ := h12.skip
  have inner : f.extract (p + 24) (p + 24 + w.size) = g.extract 16 (16 + w.size) := by
    rw [← same, ByteArray.extract_extract]
    congr 1
    omega
  have chunksHere : readChunks g g.size 16 = .ok chunks := by
    rw [inner] at all
    have innerSize : (g.extract 16 (16 + w.size)).size = w.size := by rw [ByteArray.size_extract]; omega
    rw [innerSize, chunks_within size.symm] at all
    rw [size, Nat.add_comm 16, readChunks_enough g w.size 16 16 (by omega) (by omega)]
    exact all
  have flags : (if w.front then 0 else 2 : Nat).testBit 0 = false ∧ (!(if w.front then 0 else 2 : Nat).testBit 1) = w.front := by
    cases w.front <;> decide
  have x : w.place.x / 2 * 2 = w.place.x := by omega
  have y : w.place.y / 2 * 2 = w.place.y := by omega
  have wide' : w.place.w - 1 + 1 = w.place.w := by omega
  have high' : w.place.h - 1 + 1 = w.place.h := by omega
  unfold readAnimationFrame
  simp only [h0.little (by omega), h3.little (by omega), h6.little (by omega), h9.little (by omega), h12.little (by omega), h15.byte, bind, Except.bind]
  simp only [x, y, wide', high', chunksHere, picture, rule_true only, rule_true (decide_eq_true (And.intro insideX insideY)), flags.1, flags.2, pure, Except.pure]
  rfl

/- ---- All of the file ---- -/

/-- The frames follow each other from place p to the end of the file. -/
def Frames (f : File) (width height : Nat) : Nat → List Frame → Prop
  | p, [] => p = f.size
  | p, w :: more => w.At f width height p ∧ Frames f width height (p + 24 + w.size) more

/-- Their chunks -/
def chunksOf (f : File) : Nat → List Frame → List Chunk
  | _, [] => []
  | p, w :: more => { fourCC := [65, 78, 77, 70], payload := f.extract (p + 8) (p + 8 + (16 + w.size)) } :: chunksOf f (p + 24 + w.size) more

theorem Frames.room {f : File} {width height : Nat} : ∀ {ws : List Frame} {p : Nat}, Frames f width height p ws → p + 24 * ws.length ≤ f.size
  | [], p, all => by cases all; simp
  | w :: more, p, all => by
    have := Frames.room all.2
    simp only [List.length_cons]
    omega

theorem Frames.chunks {f : File} {width height : Nat} : ∀ {ws : List Frame} {p steps : Nat}, Frames f width height p ws → ws.length < steps →
    readChunks f steps p = .ok (chunksOf f p ws)
  | [], p, steps + 1, all, _ => by
    cases all
    simp [readChunks, chunksOf, pure, Except.pure]
  | w :: more, p, steps + 1, all, enough => by
    simp only [List.length_cons] at enough
    have good := all.1.good.size
    have next := Frames.chunks (steps := steps) all.2 (by omega)
    have inside := all.1.inside
    refine Written.chunk (more := _) all.1.head (by omega) (by omega) ?_
    rw [show p + 8 + (16 + w.size) + (16 + w.size) % 2 = p + 24 + w.size by omega]
    exact next

theorem Frames.steps {f : File} {width height : Nat} (wide : width ≤ 2 ^ 24) (high : height ≤ 2 ^ 24) : ∀ {ws : List Frame} {p : Nat},
    Frames f width height p ws → (chunksOf f p ws).mapM (fun c => readAnimationFrame width height c.payload) = .ok (ws.map Frame.step)
  | [], _, _ => rfl
  | w :: more, p, all => by
    simp only [chunksOf, List.mapM_cons, all.1.reads wide high, Frames.steps wide high all.2, bind, Except.bind, pure, Except.pure, List.map_cons]

theorem chunksOf_name {f : File} : ∀ {ws : List Frame} {p : Nat}, ∀ c ∈ chunksOf f p ws, c.fourCC = [65, 78, 77, 70]
  | [], _, c, mem => by simp [chunksOf] at mem
  | w :: more, p, c, mem => by
    simp only [chunksOf, List.mem_cons] at mem
    rcases mem with rfl | mem
    · rfl
    · exact chunksOf_name c mem

theorem chunksOf_length {f : File} : ∀ {ws : List Frame} {p : Nat}, (chunksOf f p ws).length = ws.length
  | [], _ => rfl
  | w :: more, p => by simp only [chunksOf, List.length_cons, chunksOf_length]

/- ---- What is in front of the frames ---- -/

def riffHead (size : Nat) : List Nat := 82 :: 73 :: 70 :: 70 :: low 4 (size - 8) [87, 69, 66, 80]

def canvasHead (flags width height : Nat) : List Nat := 86 :: 80 :: 56 :: 88 :: low 4 10 (low 4 flags (low 3 (width - 1) (low 3 (height - 1) [])))

def profileHead (size : Nat) : List Nat := 73 :: 67 :: 67 :: 80 :: low 4 size []

def playsHead (background loops : Nat) : List Nat := 65 :: 78 :: 73 :: 77 :: low 4 6 (low 4 background (low 2 loops []))

/-- The color profile ends in front of place q. Without one, the canvas does. -/
def HasProfile (f : File) (q : Nat) : Option File → Prop
  | none => q = 30
  | some profile => Has f 30 (profileHead profile.size) ∧ profile.size < 2 ^ 32 ∧ profile = f.extract 38 (38 + profile.size) ∧
      q = 38 + profile.size + profile.size % 2

theorem Has.get {f : File} : ∀ {l : List Nat} {p : Nat}, Has f p l → ∀ k (less : k < l.length), p + k < f.size ∧ at0 f (p + k) = l[k]
  | b :: more, p, has, 0, _ => ⟨has.1, has.2.1⟩
  | b :: more, p, has, k + 1, less => by
    have := Has.get has.2.2 k (by simpa using less)
    rw [show p + (k + 1) = p + 1 + k by omega]
    exact this

theorem Has.has {f : File} {l : List Nat} {p : Nat} (has : Has f p l) : hasAt f p l = true := by
  simp only [hasAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨has.inside, ?_⟩
  rintro ⟨b, k⟩ mem
  obtain ⟨less, rfl⟩ : ∃ h : k < l.length, b = l[k] := by
    have := List.mem_zipIdx_iff_getElem?.mp mem
    obtain ⟨h, eq⟩ := List.getElem?_eq_some_iff.mp this
    exact ⟨h, eq.symm⟩
  obtain ⟨inside, eq⟩ := has.get k less
  rw [← eq]
  have : f.get! (p + k) = f[p + k] := getElem!_pos f.data (p + k) inside
  simp [at0, inside, this]

/-- The first bytes of a list -/
theorem Has.first {f : File} : ∀ {a b : List Nat} {p : Nat}, Has f p (a ++ b) → Has f p a
  | [], b, p, has => by have := has.inside; simp only [Has]; omega
  | _ :: _, _, _, has => ⟨has.1, has.2.1, Has.first has.2.2⟩

/-- Numbers from 0 to 3 in this order, with all of 3 at the end -/
theorem in_order : ∀ (n a : Nat), a ≤ 3 → ((a :: List.replicate n 3).zip (List.replicate n 3)).all (fun (a, b) => decide (a ≤ b)) = true
  | 0, _, _ => by simp
  | n + 1, a, less => by
    rw [List.replicate_succ, List.zip_cons_cons, List.all_cons, in_order n 3 (by decide)]
    simpa using less

theorem place_profile (g : File) : Chunk.place { fourCC := [73, 67, 67, 80], payload := g } = some 1 := rfl
theorem place_plays (g : File) : Chunk.place { fourCC := [65, 78, 73, 77], payload := g } = some 2 := rfl
theorem place_frame (g : File) : Chunk.place { fourCC := [65, 78, 77, 70], payload := g } = some 3 := rfl

theorem frame_places {f : File} : ∀ {ws : List Frame} {p : Nat}, (chunksOf f p ws).filterMap (·.place) = List.replicate ws.length 3
  | [], _ => rfl
  | w :: more, p => by
    simp only [chunksOf, List.filterMap_cons, place_frame, frame_places, List.length_cons, List.replicate_succ]

/-- What these frames are together -/
def movieOf (width height loops : Nat) (profile : Option File) (ws : List Frame) : Movie where
  kind := .webp
  animated := true
  w := width
  h := height
  steps := ws.map Frame.step
  plays := if loops = 0 then none else some loops
  profile := profile

/-- What `written` is about: a file with these bytes -/
structure Holds (f : File) (width height flags background loops : Nat) (profile : Option File) (q : Nat) (ws : List Frame) : Prop where
  sides : 1 ≤ width ∧ 1 ≤ height ∧ width ≤ 2 ^ 24 ∧ height ≤ 2 ^ 24 ∧ width * height < 2 ^ 32
  small : f.size ≤ 2 ^ 32 - 2
  numbers : flags < 256 ∧ flags.testBit 1 = true ∧ background < 2 ^ 32 ∧ loops < 2 ^ 16
  riff : Has f 0 (riffHead f.size)
  canvas : Has f 12 (canvasHead flags width height)
  profile : HasProfile f q profile
  plays : Has f q (playsHead background loops)
  some : ws ≠ []
  frames : Frames f width height (q + 14) ws

/-- The chunks behind the first one: a profile, if there is one, how often it plays, and the frames -/
def rest (profile : Option File) (times : File) (last : List Chunk) : List Chunk :=
  match profile with
  | none => { fourCC := [65, 78, 73, 77], payload := times } :: last
  | some g => { fourCC := [73, 67, 67, 80], payload := g } :: { fourCC := [65, 78, 73, 77], payload := times } :: last

/-- What readMovie() asks about these chunks, if `last` only has frames -/
structure Asked (profile : Option File) (times : File) (last l : List Chunk) : Prop where
  order : inOrder l = true
  onlyOne : l.any (·.is "VP8X") = false
  noPicture : l.any (fun c => c.is "ALPH" || c.is "VP8 " || c.is "VP8L") = false
  onlyFrames : l.filter (·.is "ANMF") = last
  onlyTimes : l.filter (·.is "ANIM") = [{ fourCC := [65, 78, 73, 77], payload := times }]
  upright : orientation l = 1
  own : Webp.profile l = profile

theorem asked (profile : Option File) (times : File) (last : List Chunk) (n : Nat) (named : ∀ c ∈ last, c.fourCC = [65, 78, 77, 70])
    (places : last.filterMap (·.place) = List.replicate n 3) : Asked profile times last (rest profile times last) := by
  have isn't (name : String) (other : ([65, 78, 77, 70] == ascii name) = false) : ∀ c ∈ last, c.is name = false := by
    intro c mem; rw [Chunk.is, named c mem, other]
  have is : ∀ c ∈ last, c.is "ANMF" = true := by intro c mem; rw [Chunk.is, named c mem]; rfl
  have order := in_order n 2 (by decide)
  have noFirst : last.any (·.is "VP8X") = false := List.any_eq_false.mpr fun c mem => by simp [isn't "VP8X" rfl c mem]
  have noPicture : last.any (fun c => c.is "ALPH" || c.is "VP8 " || c.is "VP8L") = false := List.any_eq_false.mpr fun c mem => by
    simp [isn't "ALPH" rfl c mem, isn't "VP8 " rfl c mem, isn't "VP8L" rfl c mem]
  have frames : last.filter (·.is "ANMF") = last := List.filter_eq_self.mpr is
  have noTimes : last.filter (·.is "ANIM") = [] := List.filter_eq_nil_iff.mpr fun c mem => by simp [isn't "ANIM" rfl c mem]
  have noTurn : last.find? (·.is "EXIF") = none := List.find?_eq_none.mpr fun c mem => by simp [isn't "EXIF" rfl c mem]
  have noProfile : last.find? (·.is "ICCP") = none := List.find?_eq_none.mpr fun c mem => by simp [isn't "ICCP" rfl c mem]
  -- The names of the two others, once for each question
  have p (name : String) (g : File) : Chunk.is name { fourCC := [73, 67, 67, 80], payload := g } = ([73, 67, 67, 80] == ascii name) := rfl
  have q (name : String) (g : File) : Chunk.is name { fourCC := [65, 78, 73, 77], payload := g } = ([65, 78, 73, 77] == ascii name) := rfl
  have p1 : ([73, 67, 67, 80] == ascii "VP8X") = false := rfl
  have p2 : ([73, 67, 67, 80] == ascii "ALPH") = false := rfl
  have p3 : ([73, 67, 67, 80] == ascii "VP8 ") = false := rfl
  have p4 : ([73, 67, 67, 80] == ascii "VP8L") = false := rfl
  have p5 : ([73, 67, 67, 80] == ascii "ANMF") = false := rfl
  have p6 : ([73, 67, 67, 80] == ascii "ANIM") = false := rfl
  have p7 : ([73, 67, 67, 80] == ascii "EXIF") = false := rfl
  have p8 : ([73, 67, 67, 80] == ascii "ICCP") = true := rfl
  have q1 : ([65, 78, 73, 77] == ascii "VP8X") = false := rfl
  have q2 : ([65, 78, 73, 77] == ascii "ALPH") = false := rfl
  have q3 : ([65, 78, 73, 77] == ascii "VP8 ") = false := rfl
  have q4 : ([65, 78, 73, 77] == ascii "VP8L") = false := rfl
  have q5 : ([65, 78, 73, 77] == ascii "ANMF") = false := rfl
  have q6 : ([65, 78, 73, 77] == ascii "ANIM") = true := rfl
  have q7 : ([65, 78, 73, 77] == ascii "EXIF") = false := rfl
  have q8 : ([65, 78, 73, 77] == ascii "ICCP") = false := rfl
  cases profile with
  | none => exact {
      order := by
        simp only [inOrder, rest, List.filterMap_cons, place_plays, places, List.drop_succ_cons, List.drop_zero]
        exact order
      onlyOne := by simp only [rest, List.any_cons, q, q1, noFirst, Bool.or_self]
      noPicture := by simp only [rest, List.any_cons, q, q2, q3, q4, noPicture, Bool.or_self]
      onlyFrames := by simp only [rest, List.filter_cons, q, q5, frames, Bool.false_eq_true, ite_false]
      onlyTimes := by simp only [rest, List.filter_cons, q, q6, noTimes, ite_true]
      upright := by simp only [orientation, rest, List.find?_cons, q, q7, noTurn]
      own := by simp only [Webp.profile, rest, List.find?_cons, q, q8, noProfile, Option.map_none] }
  | some g => exact {
      order := by
        simp only [inOrder, rest, List.filterMap_cons, place_profile, place_plays, places, List.drop_succ_cons, List.drop_zero, List.zip_cons_cons, List.all_cons]
        rw [order]
        rfl
      onlyOne := by simp only [rest, List.any_cons, p, q, p1, q1, noFirst, Bool.or_self]
      noPicture := by simp only [rest, List.any_cons, p, q, p2, p3, p4, q2, q3, q4, noPicture, Bool.or_self]
      onlyFrames := by simp only [rest, List.filter_cons, p, q, p5, q5, frames, Bool.false_eq_true, ite_false]
      onlyTimes := by simp only [rest, List.filter_cons, p, q, p6, q6, noTimes, Bool.false_eq_true, ite_false, ite_true]
      upright := by simp only [orientation, rest, List.find?_cons, p, q, p7, q7, noTurn]
      own := by simp only [Webp.profile, rest, List.find?_cons, p, p8, Option.map_some] }

/-- These chunks are this movie. -/
theorem movie_reads {canvas times : File} {width height flags background loops : Nat} {profile : Option File} {last : List Chunk} {ws : List Frame}
    (sides : 1 ≤ width ∧ 1 ≤ height ∧ width ≤ 2 ^ 24 ∧ height ≤ 2 ^ 24 ∧ width * height < 2 ^ 32)
    (numbers : flags < 256 ∧ flags.testBit 1 = true ∧ background < 2 ^ 32 ∧ loops < 2 ^ 16)
    (head : Has canvas 0 (low 4 flags (low 3 (width - 1) (low 3 (height - 1) []))))
    (plays : Has times 0 (low 4 background (low 2 loops [])))
    (ask : Asked profile times last (rest profile times last)) (some : last.isEmpty = false)
    (steps : last.mapM (fun c => readAnimationFrame width height c.payload) = .ok (ws.map Frame.step)) :
    readMovie ({ fourCC := [86, 80, 56, 88], payload := canvas } :: rest profile times last) = .ok (movieOf width height loops profile ws) := by
  obtain ⟨someW, someH, wide, high, area⟩ := sides
  obtain ⟨byteF, moves, smallB, smallL⟩ := numbers
  generalize rest profile times last = l at ask ⊢
  have front : headerFirst ({ fourCC := [86, 80, 56, 88], payload := canvas } :: l) = { fourCC := [86, 80, 56, 88], payload := canvas } :: l := rfl
  have flag : byte canvas 0 = .ok flags := by rw [head.byte, Nat.mod_eq_of_lt byteF]
  have c4 : little canvas 4 3 = .ok (width - 1) := head.skip.little (by omega)
  have c7 : little canvas 7 3 = .ok (height - 1) := head.skip.skip.little (by omega)
  have w1 : width - 1 + 1 = width := by omega
  have h1 : height - 1 + 1 = height := by omega
  have t0 : little times 0 4 = .ok background := plays.little (by omega)
  have t4 : little times 4 2 = .ok loops := plays.skip.little (by omega)
  have animation : readAnimation width height l = .ok (ws.map Frame.step, if loops = 0 then none else .some loops) := by
    unfold readAnimation
    rw [ask.noPicture, ask.onlyFrames, ask.onlyTimes]
    simp only [some, t0, t4, steps, rule_true (show (!false) = true from rfl), bind, Except.bind, pure, Except.pure]
  have is : Chunk.is "VP8X" { fourCC := [86, 80, 56, 88], payload := canvas } = true := rfl
  unfold readMovie
  rw [front]
  simp only [is, Bool.not_true, Bool.false_eq_true, ite_false, ite_true, flag, c4, c7, w1, h1, rule_true (decide_eq_true area), moves, ask.onlyOne, ask.order,
    rule_true (show (!false) = true from rfl), rule_true (show true = true from rfl), animation, ask.upright, ask.own, bind, Except.bind, pure, Except.pure]
  rfl

-- Nobody has to look into these bytes any more, and Lean would do it again and again.
attribute [local irreducible] low

theorem Holds.behind {f : File} {width height flags background loops q : Nat} {profile : Option File} {ws : List Frame}
    (holds : Holds f width height flags background loops profile q ws) : 30 ≤ q := by
  have color := holds.profile
  cases profile with
  | none => exact Nat.le_of_eq color.symm
  | some g => have := color.2.2.2; omega

/-- All chunks of such a file -/
theorem Holds.chunks {f : File} {width height flags background loops q : Nat} {profile : Option File} {ws : List Frame}
    (holds : Holds f width height flags background loops profile q ws) {steps : Nat} (many : ws.length + 3 < steps) :
    readChunks f steps 12 = .ok ({ fourCC := [86, 80, 56, 88], payload := f.extract 20 30 } ::
      rest profile (f.extract (q + 8) (q + 8 + 6)) (chunksOf f (q + 14) ws)) := by
  have behind := holds.behind
  obtain ⟨-, -, -, -, canvas, color, plays, -, frames⟩ := holds
  have room := frames.room
  have fromFrames : ∀ steps, ws.length < steps → readChunks f steps (q + 14) = .ok (chunksOf f (q + 14) ws) := fun _ enough => frames.chunks enough
  generalize chunksOf f (q + 14) ws = last at fromFrames ⊢
  -- From the back to the front
  have fromPlays : ∀ steps, ws.length < steps → readChunks f (steps + 1) q =
      .ok ({ fourCC := [65, 78, 73, 77], payload := f.extract (q + 8) (q + 8 + 6) } :: last) := fun steps enough =>
    chunk plays (by decide) (by omega) (fromFrames steps enough)
  have fromColors : ∀ steps, ws.length < steps → readChunks f (steps + 2) 30 = .ok (rest profile (f.extract (q + 8) (q + 8 + 6)) last) := by
    intro steps enough
    cases profile with
    | none => cases (show q = 30 from color); exact fromPlays (steps + 1) (by omega)
    | some g =>
      obtain ⟨has, less, same, eq⟩ := color
      have := chunk (steps := steps + 1) (others := { fourCC := [65, 78, 73, 77], payload := f.extract (q + 8) (q + 8 + 6) } :: last) has less (by omega) (by
        rw [show 30 + 8 + g.size + g.size % 2 = q by omega]
        exact fromPlays steps enough)
      rw [this]
      simp only [rest, ← same]
  obtain ⟨more, eq⟩ : ∃ more, steps = more + 2 + 1 := ⟨steps - 3, by omega⟩
  rw [eq]
  refine chunk (p := 12) (n := 10) (steps := more + 2) canvas (by decide) (by omega) ?_
  rw [show 12 + 8 + 10 + 10 % 2 = 30 from rfl]
  exact fromColors more (by omega)

set_option maxHeartbeats 1000000 in
/-- The definition reads such a file as exactly these frames. -/
theorem written {f : File} {width height flags background loops q : Nat} {profile : Option File} {ws : List Frame}
    (holds : Holds f width height flags background loops profile q ws) :
    readWebp f = .ok (movieOf width height loops profile ws) := by
  have behind := holds.behind
  have room := holds.frames.room
  have all := holds.chunks (steps := f.size - 8) (by omega)
  obtain ⟨sides, small, numbers, riff, canvas, color, plays, some', frames⟩ := holds
  have named : ∀ c ∈ chunksOf f (q + 14) ws, c.fourCC = [65, 78, 77, 70] := chunksOf_name
  have places : (chunksOf f (q + 14) ws).filterMap (·.place) = List.replicate ws.length 3 := frame_places
  have someFrame : (chunksOf f (q + 14) ws).isEmpty = false := by
    cases ws with
    | nil => exact absurd rfl some'
    | cons w more => rfl
  have steps := frames.steps sides.2.2.1 sides.2.2.2.1
  generalize chunksOf f (q + 14) ws = last at named places someFrame steps all
  -- The numbers in the first two chunks
  have head : Has (f.extract 20 30) 0 (low 4 flags (low 3 (width - 1) (low 3 (height - 1) []))) :=
    (Has.skip (n := 4) (p := 16) canvas.2.2.2.2.2.2.2.2).within (o := 20) (n := 10) (i := 0) (by omega) (by simp [low_length])
  have times : Has (f.extract (q + 8) (q + 8 + 6)) 0 (low 4 background (low 2 loops [])) :=
    (Has.skip (n := 4) (p := q + 4) plays.2.2.2.2.2.2.2.2).within (o := q + 8) (n := 6) (i := 0) (by omega) (by simp [low_length])
  have movie := movie_reads sides numbers head times (asked profile _ last ws.length named places) someFrame steps
  generalize rest profile (f.extract (q + 8) (q + 8 + 6)) last = others at all movie
  -- The RIFF chunk around all of this
  have size : little f 4 4 = .ok (f.size - 8) := Has.little (p := 4) riff.2.2.2.2.2.2.2.2 (by omega)
  have webp : hasAt (f.extract 8 (8 + (f.size - 8))) 0 (ascii "WEBP") = true :=
    ((Has.skip (n := 4) (p := 4) riff.2.2.2.2.2.2.2.2).within (o := 8) (n := f.size - 8) (i := 0) (by omega) (by simp; omega)).has
  have start : hasAt f 0 (ascii "RIFF") = true := (Has.first (a := [82, 73, 70, 70]) riff).has
  have whole : 8 + (f.size - 8) = f.size := by omega
  have length : (f.extract 8 (8 + (f.size - 8))).size = f.size - 8 := by rw [ByteArray.size_extract]; omega
  unfold readWebp
  simp only [rule_true start, size, rule_true (decide_eq_true (show f.size - 8 ≤ 2 ^ 32 - 10 by omega)), part_at (show 8 + (f.size - 8) ≤ f.size by omega),
    rule_true webp, length, chunks_within whole, all, movie, bind, Except.bind]

/- ---- The rules that our reader doesn't need ---- -/

/-- One step of strictChunks() -/
def pads (f : File) (i : Nat) (c : Chunk) : Read Nat := do
  let stop := i + 8 + c.payload.size
  let odd := c.payload.size % 2
  rule "the byte behind an odd size is 0" (odd = 0 || hasAt f stop [0])
  return stop + odd

theorem pads_ok {f : File} {i : Nat} {c : Chunk} (zero : c.payload.size % 2 = 0 ∨ hasAt f (i + 8 + c.payload.size) [0] = true) :
    pads f i c = .ok (i + 8 + c.payload.size + c.payload.size % 2) := by
  have : (decide (c.payload.size % 2 = 0) || hasAt f (i + 8 + c.payload.size) [0]) = true := by
    cases zero with
    | inl even => simp [even]
    | inr has => simp [has]
  simp only [pads, rule_true this, bind, Except.bind, pure, Except.pure]

theorem pads_only {f : File} {i j : Nat} {c : Chunk} (ok : pads f i c = .ok j) :
    (c.payload.size % 2 = 0 ∨ hasAt f (i + 8 + c.payload.size) [0] = true) ∧ j = i + 8 + c.payload.size + c.payload.size % 2 := by
  cases right : (decide (c.payload.size % 2 = 0) || hasAt f (i + 8 + c.payload.size) [0]) with
  | true =>
    have zero : c.payload.size % 2 = 0 ∨ hasAt f (i + 8 + c.payload.size) [0] = true := by simpa using right
    rw [pads_ok zero] at ok
    exact ⟨zero, (Except.ok.inj ok).symm⟩
  | false =>
    simp only [pads, rule, right, bind, Except.bind, Bool.false_eq_true, ite_false, reduceCtorEq] at ok

theorem strictChunks_eq (f : File) (i : Nat) :
    strictChunks f i = (do let chunks ← readChunks f f.size i; let _ ← chunks.foldlM (pads f) i; return chunks) := rfl

theorem zero_at (f : File) (i : Nat) : hasAt f i [0] = (decide (i < f.size) && (f.get! i).toNat == 0) := by
  simp [hasAt, Nat.succ_le_iff]

/-- The payload of a frame keeps the rules for a picture of its size. -/
def Strictly (payload : File) (w h : Nat) : Prop := ∃ chunks, strictChunks payload 0 = .ok chunks ∧ strictPicture w h chunks = .ok ()

section
variable {f : File} {o n : Nat} (whole : o + n = f.size)
include whole

theorem pads_within {i j : Nat} {c : Chunk} (ok : pads (f.extract o (o + n)) i c = .ok j) : pads f (o + i) c = .ok (o + j) := by
  have size : (f.extract o (o + n)).size = n := by rw [ByteArray.size_extract]; omega
  have same : hasAt (f.extract o (o + n)) (i + 8 + c.payload.size) [0] = hasAt f (o + i + 8 + c.payload.size) [0] := by
    by_cases less : i + 8 + c.payload.size < n
    · have := part_within whole (i + 8 + c.payload.size) 1
      have b := byte_within whole (i + 8 + c.payload.size)
      rw [zero_at, zero_at, size]
      have less' : o + i + 8 + c.payload.size < f.size := by omega
      simp only [byte, size, less, less', dite_true, show o + (i + 8 + c.payload.size) = o + i + 8 + c.payload.size by omega, Except.ok.injEq] at b
      have g1 : (f.extract o (o + n)).get! (i + 8 + c.payload.size) = (f.extract o (o + n))[i + 8 + c.payload.size]'(by omega) := getElem!_pos _ _ _
      have g2 : f.get! (o + i + 8 + c.payload.size) = f[o + i + 8 + c.payload.size]'less' := getElem!_pos _ _ _
      rw [g1, g2, b]
      simp [less, less']
    · rw [zero_at, zero_at, size]
      simp [less, show ¬o + i + 8 + c.payload.size < f.size by omega]
  obtain ⟨zero, rfl⟩ := pads_only ok
  rw [same] at zero
  rw [pads_ok zero]
  congr 1
  omega

theorem fold_within : ∀ {chunks : List Chunk} {i j : Nat}, chunks.foldlM (pads (f.extract o (o + n))) i = .ok j → chunks.foldlM (pads f) (o + i) = .ok (o + j)
  | [], i, j, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok ⊢
    omega
  | c :: more, i, j, ok => by
    simp only [List.foldlM_cons, bind, Except.bind] at ok ⊢
    cases one : pads (f.extract o (o + n)) i c with
    | error e => rw [one] at ok; simp at ok
    | ok k =>
      rw [one] at ok
      rw [pads_within whole one]
      exact fold_within ok

theorem strict_within {i : Nat} {chunks : List Chunk} (inside : i ≤ n) (ok : strictChunks (f.extract o (o + n)) i = .ok chunks) :
    strictChunks f (o + i) = .ok chunks := by
  have size : (f.extract o (o + n)).size = n := by rw [ByteArray.size_extract]; omega
  rw [strictChunks_eq] at ok ⊢
  have same : readChunks f f.size (o + i) = readChunks (f.extract o (o + n)) (f.extract o (o + n)).size i := by
    rw [chunks_within whole, size, show f.size = n + o by omega]
    exact readChunks_enough f n o (o + i) (by omega) (by omega)
  rw [same]
  simp only [bind, Except.bind, pure, Except.pure] at ok ⊢
  cases all : readChunks (f.extract o (o + n)) (f.extract o (o + n)).size i with
  | error e => rw [all] at ok; simp at ok
  | ok cs =>
    simp only [all] at ok
    cases fold : cs.foldlM (pads (f.extract o (o + n))) i with
    | error e => rw [fold] at ok; simp at ok
    | ok j =>
      rw [fold] at ok
      simp only [fold_within whole fold]
      exact ok
end

/-- One step of a reader after the other -/
theorem next {α β : Type} {a : Read α} {g : α → Read β} {x : α} {y : Read β} (first : a = .ok x) (then' : g x = y) : (a >>= g) = y := by
  rw [first]
  exact then'

theorem Frame.At.strictly {w : Frame} {f : File} {width height p : Nat} (here : w.At f width height p) (wide : width ≤ 2 ^ 24) (high : height ≤ 2 ^ 24)
    (payload : Strictly (f.extract (p + 24) (p + 24 + w.size)) w.place.w w.place.h) :
    strictFrame { fourCC := [65, 78, 77, 70], payload := f.extract (p + 8) (p + 8 + (16 + w.size)) } = .ok () := by
  obtain ⟨⟨-, ⟨someW, someH⟩, ⟨insideX, insideY⟩, short, small, even⟩, head, inside, -⟩ := here
  obtain ⟨chunks, all, picture⟩ := payload
  have room : p + 8 + (16 + w.size) ≤ f.size := by omega
  have numbers : Has f (p + 8) (low 3 (w.place.x / 2) (low 3 (w.place.y / 2) (low 3 (w.place.w - 1) (low 3 (w.place.h - 1)
      (low 3 w.time [if w.front then 0 else 2]))))) := Has.skip (n := 4) (p := p + 4) head.2.2.2.2.2.2.2.2
  have h0 := numbers.within (i := 0) room (by simp only [low_length, List.length_cons, List.length_nil]; omega)
  generalize same : f.extract (p + 8) (p + 8 + (16 + w.size)) = g at h0 ⊢
  have size : g.size = 16 + w.size := by rw [← same, ByteArray.size_extract]; omega
  have h6 : Has g 6 _ := h0.skip.skip
  have h9 : Has g 9 _ := h6.skip
  have h15 : Has g 15 _ := h9.skip.skip
  have inner : f.extract (p + 24) (p + 24 + w.size) = g.extract 16 (16 + w.size) := by
    rw [← same, ByteArray.extract_extract]
    congr 1
    omega
  rw [inner] at all
  have chunksHere : strictChunks g 16 = .ok chunks := strict_within size.symm (i := 0) (by omega) all
  have flags : decide ((if w.front then 0 else 2 : Nat) < 4) = true := by cases w.front <;> rfl
  unfold strictFrame
  refine next h15.byte (next (rule_true flags) (next (h6.little (by omega)) (next (h9.little (by omega)) (next chunksHere ?_))))
  rw [show w.place.w - 1 + 1 = w.place.w by omega, show w.place.h - 1 + 1 = w.place.h by omega]
  exact picture

/-- The payloads of these frames keep the rules. -/
def Payloads (f : File) : Nat → List Frame → Prop
  | _, [] => True
  | p, w :: more => Strictly (f.extract (p + 24) (p + 24 + w.size)) w.place.w w.place.h ∧ Payloads f (p + 24 + w.size) more

theorem Frames.strictly {f : File} {width height : Nat} (wide : width ≤ 2 ^ 24) (high : height ≤ 2 ^ 24) : ∀ {ws : List Frame} {p : Nat},
    Frames f width height p ws → Payloads f p ws → (chunksOf f p ws).forM strictFrame = .ok ()
  | [], _, _, _ => rfl
  | w :: more, p, all, payloads => by
    simp only [chunksOf, List.forM_cons]
    exact next (all.1.strictly wide high payloads.1) (Frames.strictly wide high all.2 payloads.2)

theorem Frames.pads {f : File} {width height : Nat} : ∀ {ws : List Frame} {p : Nat}, Frames f width height p ws →
    (chunksOf f p ws).foldlM (Written.pads f) p = .ok f.size
  | [], p, all => by cases all; rfl
  | w :: more, p, all => by
    have good := all.1.good.size
    have inside := all.1.inside
    have size : (f.extract (p + 8) (p + 8 + (16 + w.size))).size = 16 + w.size := by rw [ByteArray.size_extract]; omega
    simp only [chunksOf, List.foldlM_cons]
    refine next (pads_ok (.inl ?_)) ?_
    · show (f.extract (p + 8) (p + 8 + (16 + w.size))).size % 2 = 0
      omega
    simp only [size, show p + 8 + (16 + w.size) + (16 + w.size) % 2 = p + 24 + w.size by omega]
    exact Frames.pads all.2

/-- Does this picture say that it has transparent pixels? -/
def Frame.transparent (w : Frame) : Bool :=
  match w.image with
  | .pixels p => p.values.any (·.a ≠ 255)
  | .video v => v.alpha.isSome
  | .photo _ => false

/-- What else the bytes in `Holds` have to be, so that nobody can say anything against the file -/
structure Clean (f : File) (width height flags background : Nat) (profile : Option File) (q : Nat) (ws : List Frame) : Prop where
  /-- Only the bit for an animation, and the one for a profile if there is one. The rest is reserved or for metadata. -/
  bits : flags % 16 = 2 ∧ flags / 32 = if profile.isSome then 1 else 0
  /-- Without the bit for alpha, no picture has transparent pixels, and nothing is left of the canvas after the first one. -/
  alpha : flags / 16 % 2 = 1 ∨ (∀ w ∈ ws, w.transparent = false) ∧ ∀ w ∈ ws.head?, w.place = ⟨0, 0, width, height⟩
  /-- The canvas is transparent around the first picture, also for a viewer that begins with this color. -/
  background : background = 0
  fits : ∀ g ∈ profile, fitsProfile g = true
  /-- The byte behind a profile of an odd size -/
  padded : ∀ g ∈ profile, g.size % 2 = 0 ∨ hasAt f (38 + g.size) [0] = true
  payloads : Payloads f (q + 14) ws

/-- All zeros behind odd sizes are there. -/
theorem Holds.strictChunks {f : File} {width height flags background loops q : Nat} {profile : Option File} {ws : List Frame}
    (holds : Holds f width height flags background loops profile q ws) (clean : Clean f width height flags background profile q ws) :
    Webp.strictChunks f 12 = .ok ({ fourCC := [86, 80, 56, 88], payload := f.extract 20 30 } ::
      rest profile (f.extract (q + 8) (q + 8 + 6)) (chunksOf f (q + 14) ws)) := by
  have room := holds.frames.room
  have behind := holds.behind
  have frames := holds.frames.pads
  have color := holds.profile
  have padded := clean.padded
  have six : (f.extract (q + 8) (q + 8 + 6)).size = 6 := by rw [ByteArray.size_extract]; omega
  have ten : (f.extract 20 30).size = 10 := by rw [ByteArray.size_extract]; omega
  rw [strictChunks_eq]
  refine next (holds.chunks (by omega)) ?_
  generalize chunksOf f (q + 14) ws = last at frames ⊢
  have fromPlays : ({ fourCC := [65, 78, 73, 77], payload := f.extract (q + 8) (q + 8 + 6) } :: last).foldlM (pads f) q = .ok f.size := by
    rw [List.foldlM_cons]
    refine next (pads_ok (.inl ?_)) ?_
    · show (f.extract (q + 8) (q + 8 + 6)).size % 2 = 0
      omega
    simp only [six]
    exact frames
  have fromColors : (rest profile (f.extract (q + 8) (q + 8 + 6)) last).foldlM (pads f) 30 = .ok f.size := by
    cases profile with
    | none => cases (show q = 30 from color); exact fromPlays
    | some g =>
      obtain ⟨-, -, -, eq⟩ := color
      simp only [rest]
      rw [List.foldlM_cons]
      refine next (pads_ok (padded g rfl)) ?_
      rw [show 30 + 8 + g.size + g.size % 2 = q by omega]
      exact fromPlays
  have all : ({ fourCC := [86, 80, 56, 88], payload := f.extract 20 30 } :: rest profile (f.extract (q + 8) (q + 8 + 6)) last).foldlM (pads f) 12 = .ok f.size := by
    rw [List.foldlM_cons]
    refine next (pads_ok (.inl ?_)) ?_
    · show (f.extract 20 30).size % 2 = 0
      omega
    simp only [ten]
    exact fromColors
  exact next all rfl

set_option maxHeartbeats 1000000 in
/-- **Such a file has no mistakes at all.** -/
theorem written_strict {f : File} {width height flags background loops q : Nat} {profile : Option File} {ws : List Frame}
    (holds : Holds f width height flags background loops profile q ws) (clean : Clean f width height flags background profile q ws) :
    strict f = .ok () := by
  have movie := written holds
  have chunks := holds.strictChunks clean
  have frames := holds.frames.strictly holds.sides.2.2.1 holds.sides.2.2.2.1 clean.payloads
  have named : ∀ c ∈ chunksOf f (q + 14) ws, c.fourCC = [65, 78, 77, 70] := chunksOf_name
  have room := holds.frames.room
  have behind := holds.behind
  have six : (f.extract (q + 8) (q + 8 + 6)).size = 6 := by rw [ByteArray.size_extract]; omega
  have ten : (f.extract 20 30).size = 10 := by rw [ByteArray.size_extract]; omega
  obtain ⟨sides, small, numbers, riff, canvas, -, -, some', -⟩ := holds
  obtain ⟨⟨flags16, flags32⟩, alpha, -, own, -, -⟩ := clean
  have head : Has (f.extract 20 30) 0 (low 4 flags (low 3 (width - 1) (low 3 (height - 1) []))) :=
    (Has.skip (n := 4) (p := 16) canvas.2.2.2.2.2.2.2.2).within (o := 20) (n := 10) (i := 0) (by omega) (by simp [low_length])
  have flag : little (f.extract 20 30) 0 4 = .ok flags := head.little (by omega)
  have size : little f 4 4 = .ok (f.size - 8) := Has.little (p := 4) riff.2.2.2.2.2.2.2.2 (by omega)
  have onlyFrames : (chunksOf f (q + 14) ws).all (·.is "ANMF") = true := List.all_eq_true.mpr fun c mem => by rw [Chunk.is, named c mem]; rfl
  generalize chunksOf f (q + 14) ws = last at chunks frames onlyFrames
  generalize f.extract (q + 8) (q + 8 + 6) = times at chunks six
  generalize f.extract 20 30 = canvasPart at chunks ten flag
  have say : (decide (flags % 16 = 2) && decide (flags / 32 = if profile.isSome then 1 else 0)) = true := by simp only [flags16, flags32, decide_true, Bool.and_self]
  have clear : (decide (flags / 16 % 2 = 1) || (!(ws.map Frame.step).any (fun s => match s.image with
      | .pixels p => p.values.any (·.a ≠ 255)
      | .video v => v.alpha.isSome
      | .photo _ => false) && (ws.map Frame.step).head?.all (fun s => decide (s.place = ⟨0, 0, width, height⟩)))) = true := by
    rcases alpha with one | ⟨none', whole⟩
    · simp only [one, decide_true, Bool.true_or]
    · have : (ws.map Frame.step).any (fun s => match s.image with
          | .pixels p => p.values.any (·.a ≠ 255)
          | .video v => v.alpha.isSome
          | .photo _ => false) = false := by
        rw [List.any_map]
        exact List.any_eq_false.mpr fun w mem => by
          have := none' w mem
          exact Bool.eq_false_iff.mp this
      rw [this]
      cases ws with
      | nil => exact absurd rfl some'
      | cons w more =>
        have := whole w rfl
        simp only [List.map_cons, List.head?_cons, Option.all_some, Frame.step, this, decide_true, Bool.not_false, Bool.and_self, Bool.or_true]
  have fits : profile.all fitsProfile = true := by
    cases profile with
    | none => rfl
    | some g => exact own g rfl
  have settings : (Chunk.is "ANIM" { fourCC := [65, 78, 73, 77], payload := times } && decide (times.size = 6) && last.all (·.is "ANMF")) = true := by
    rw [onlyFrames, six]
    rfl
  have first : (Chunk.is "VP8X" { fourCC := [86, 80, 56, 88], payload := canvasPart } && decide (canvasPart.size = 10)) = true := by rw [ten]; rfl
  unfold strict
  refine next movie (next size (next (rule_true (decide_eq_true (show f.size - 8 + 8 = f.size by omega))) (next chunks ?_)))
  cases profile with
  | none =>
    refine next flag (next (rule_true first) (next (rule_true say) (next (rule_true clear) (next (x := _ :: last) rfl (next (rule_true fits) ?_)))))
    exact next (rule_true settings) frames
  | some g =>
    refine next flag (next (rule_true first) (next (rule_true say) (next (rule_true clear) (next (x := _ :: last) rfl (next (rule_true fits) ?_)))))
    exact next (rule_true settings) frames

end Kotsubu.Spec.Webp.Written
