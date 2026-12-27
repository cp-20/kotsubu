import Spec.FrameSums
import Spec.WebpChunks
import Spec.WebpFollowed

/-! # An animated WebP file is only refused if its frames count too much

The reader in native/webp-file.c goes from chunk to chunk, and webp_count() in native/webp-animation.c counts each frame that
it finds. CBMC proves that both take the steps of native/proofs/memory/webp-walk.h, that each frame counts once, and that
webp_says_place() and webp_says_size() are true for its place and its end. `Counts` says the same in Lean. `Counted` follows from that for every
valid file: the sum never has more than the definition, and with all frames it's the same. -/

namespace Kotsubu.Spec.Webp

open Followed
open Places (at0 at0_small)
open GifPlaces (ok_bind rule_ok byte_ok)
open Frames (Sizes Inside rectOf)

/-- `data` has the bytes of the file. -/
def Reads (f : File) (data : Nat → Nat) : Prop := ∀ i, i < f.size → data i = at0 f i

/-- Where a reader can be that begins with this chunk -/
inductive Walked (data : Nat → Nat) (first : WebpWalk) : WebpWalk → Prop
  | start : Walked data first first
  | chunk (any : Any) (s : State) {now} : Walked data first now → Walked data first (webpSaysChunk any s now data)

/-- What webp_count() has after n frames. The places of the frame and of its picture come from two walks: one through the
    file, and one through the chunk of the frame. -/
inductive Counts (data : Nat → Nat) (size w h outW outH : Nat) : Nat → Frames.Followed.FrameSum → Prop
  | start : Counts data size w h outW outH 0 (Frames.start w h outW outH)
  | frame {n sum now within} (any : Any) (s : State) (r : Frames.Followed.Rect) (gone : Int) (any2 : Frames.Followed.Any) (s2 : Frames.Followed.State) :
      Counts data size w h outW outH n sum → Walked data (webpSaysFile any s data size) now → now.frames = n + 1 →
      Walked data (webpSaysInside any s data now.frame) within → within.picture ≠ 0 →
      webpSaysPlace any s (behind data now.frame) r.x r.y gone ≠ 0 → webpSaysSize any s (behind data within.picture) r.w r.h ≠ 0 →
      Counts data size w h outW outH (n + 1) (Frames.Followed.countFrame any2 s2 sum r gone)

def Counted : Prop :=
  ∀ (f : File) (m : Movie) (data : Nat → Nat) (outW outH : Nat), readWebp f = .ok m → m.animated = true → f.size ≤ 2 ^ 28 → Reads f data →
    Sizes m.w m.h outW outH →
    -- The walk finds the canvas and all frames,
    (∀ any s now, Walked data (webpSaysFile any s data f.size) now →
      (now.canvas ≠ 0 → webpSaysCanvas any s (behind data now.canvas) m.w m.h ≠ 0) ∧ now.frames ≤ m.steps.length ∧
      (now.ended ≠ 0 → now.frames = m.steps.length)) ∧
    -- and the frames in the sum don't have more than all of them.
    ∀ n sum, Counts data f.size m.w m.h outW outH n sum →
      n ≤ m.steps.length ∧ sum.pixels ≤ m.pixels ∧ sum.results ≤ m.pixelsIn outW outH ∧
      (n = m.steps.length → sum.pixels = (min (2 ^ 26 + 1) m.pixels : Nat) ∧ sum.results = (min (2 ^ 24 + 1) (m.pixelsIn outW outH) : Nat))

/- ---- One chunk ---- -/

def isFrame (c : Chunk) : Bool := c.is "ANMF"
def isCanvas (c : Chunk) : Bool := c.is "VP8X"
def isPicture (c : Chunk) : Bool := c.is "VP8 " || c.is "VP8L"

theorem frame_name {f : File} {c : Chunk} {p : Nat} (here : At f c p) : isFrame c = true ↔ four f p = 1179471425 :=
  here.is (x := 65) (y := 78) (z := 77) (w := 70) rfl (by decide)
theorem canvas_name {f : File} {c : Chunk} {p : Nat} (here : At f c p) : isCanvas c = true ↔ four f p = 1480085590 :=
  here.is (x := 86) (y := 80) (z := 56) (w := 88) rfl (by decide)
theorem lossless_name {f : File} {c : Chunk} {p : Nat} (here : At f c p) : c.is "VP8L" = true ↔ four f p = 1278758998 :=
  here.is (x := 86) (y := 80) (z := 56) (w := 76) rfl (by decide)
theorem picture_name {f : File} {c : Chunk} {p : Nat} (here : At f c p) : isPicture c = true ↔ four f p = 540561494 ∨ four f p = 1278758998 := by
  unfold isPicture
  rw [Bool.or_eq_true, lossless_name here, here.is (name := "VP8 ") (x := 86) (y := 80) (z := 56) (w := 32) rfl (by decide)]

/- ---- Numbers in C ---- -/

section
variable {f : File} {data : Nat → Nat} (reads : Reads f data) (small : f.size ≤ 2 ^ 28) {i : Nat}
include reads small

theorem three_same (inside : i + 3 ≤ f.size) :
    ((data i + (256 * data ((i + 1) % 2 ^ 32)) % 2 ^ 32) % 2 ^ 32 + (65536 * data ((i + 2) % 2 ^ 32)) % 2 ^ 32) % 2 ^ 32 = three f i := by
  rw [show (i + 1) % 2 ^ 32 = i + 1 by omega, show (i + 2) % 2 ^ 32 = i + 2 by omega, reads i (by omega), reads (i + 1) (by omega), reads (i + 2) (by omega)]
  have := at0_small f i; have := at0_small f (i + 1); have := at0_small f (i + 2)
  unfold three
  omega

theorem four_same (inside : i + 4 ≤ f.size) :
    (((data i + (256 * data ((i + 1) % 2 ^ 32)) % 2 ^ 32) % 2 ^ 32 + (65536 * data ((i + 2) % 2 ^ 32)) % 2 ^ 32) % 2 ^ 32 +
      (16777216 * data ((i + 3) % 2 ^ 32)) % 2 ^ 32) % 2 ^ 32 = four f i := by
  rw [three_same reads small (by omega), show (i + 3) % 2 ^ 32 = i + 3 by omega, reads (i + 3) (by omega)]
  have := four_small f i
  have := at0_small f (i + 3)
  unfold four at *
  omega

end

theorem two_bytes {a b : Nat} (ha : a < 256) (hb : b < 256) : (a + (256 * b) % 2 ^ 32) % 2 ^ 32 = a + 256 * b := by omega
theorem three_bytes {a b c : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) :
    ((a + (256 * b) % 2 ^ 32) % 2 ^ 32 + (65536 * c) % 2 ^ 32) % 2 ^ 32 = a + 256 * b + 65536 * c := by omega
theorem four_bytes {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    (((a + (256 * b) % 2 ^ 32) % 2 ^ 32 + (65536 * c) % 2 ^ 32) % 2 ^ 32 + (16777216 * d) % 2 ^ 32) % 2 ^ 32 = a + 256 * b + 65536 * c + 16777216 * d := by omega

theorem three_small (f : File) (i : Nat) : three f i < 2 ^ 24 := by
  have := at0_small f i; have := at0_small f (i + 1); have := at0_small f (i + 2)
  unfold three
  omega

theorem small_int {n : Nat} (less : n < 2 ^ 31) : Int.bmod ((n : Nat) : Int) (2 ^ 32) = n := by rw [Int.bmod_def]; omega

/-- The first chunk that a walk remembers, or place 0 if there is none yet -/
def Remembers (f : File) (first : Option Chunk) (place : Nat) : Prop :=
  match first with
  | none => place = 0
  | some c => place ≠ 0 ∧ At f c place

/-- What a walk knows about the chunks behind it -/
structure Knows (f : File) (done : List Chunk) (now : WebpWalk) : Prop where
  frames : now.frames = (done.filter isFrame).length
  frame : ∀ c, (done.filter isFrame).getLast? = some c → At f c now.frame
  canvas : Remembers f (done.find? isCanvas) now.canvas
  picture : Remembers f (done.find? isPicture) now.picture

/-- A step of the C program, without the limits of its numbers -/
theorem says_chunk (any : Any) (s : State) {f : File} {data : Nat → Nat} (reads : Reads f data) (small : f.size ≤ 2 ^ 28) {now : WebpWalk}
    (more : now.ended = 0) (here : now.at ≤ now.end) (inside : now.end ≤ f.size) :
    webpSaysChunk any s now data =
      if now.end - now.at < 8 ∨ now.end - now.at - 8 < four f (now.at + 4) then { now with ended := 1 } else
        { «at» := now.at + 8 + four f (now.at + 4) + if four f (now.at + 4) % 2 = 1 ∧ four f (now.at + 4) < now.end - now.at - 8 then 1 else 0
          «end» := now.end, ended := 0
          canvas := if now.canvas = 0 ∧ four f now.at = 1480085590 then now.at else now.canvas
          frames := if four f now.at = 1179471425 then (now.frames + 1) % 2 ^ 32 else now.frames
          frame := if four f now.at = 1179471425 then now.at else now.frame
          picture := if now.picture = 0 ∧ (four f now.at = 540561494 ∨ four f now.at = 1278758998) then now.at else now.picture } := by
  have a : (now.end + (2 ^ 32 - now.at)) % 2 ^ 32 = now.end - now.at := by omega
  unfold webpSaysChunk webpSaysEnd
  simp only [a, more]
  by_cases short : now.end - now.at < 8
  · rw [ite_eq_left (by simp [short]), ite_eq_left (.inl short)]
  rw [ite_eq_right (by simpa using short)]
  have b : (now.end - now.at + (2 ^ 32 - 8)) % 2 ^ 32 = now.end - now.at - 8 := by omega
  have c : (now.at + 4) % 2 ^ 32 = now.at + 4 := by omega
  have d : (now.at + 8) % 2 ^ 32 = now.at + 8 := by omega
  have size := four_same reads small (i := now.at + 4) (by omega)
  have name := four_same reads small (i := now.at) (by omega)
  simp only [c, d, size, name, b]
  clear size name
  generalize four f (now.at + 4) = n at *
  generalize four f now.at = m at *
  by_cases long : now.end - now.at - 8 < n
  · rw [ite_eq_left (by simpa using long), ite_eq_left (.inr long)]
  rw [ite_eq_right (by simpa using long), ite_eq_right (show ¬(now.end - now.at < 8 ∨ now.end - now.at - 8 < n) by omega)]
  have fits : now.at + 8 + n < 2 ^ 31 := by omega
  have e : (((now.at + 8 + n) % 2 ^ 32) + ((if ((n % 2 != 0) && (decide (n < now.end - now.at - 8))) then 1 else 0) : Nat)) % 2 ^ 32 =
      now.at + 8 + n + if n % 2 = 1 ∧ n < now.end - now.at - 8 then 1 else 0 := by
    by_cases odd : n % 2 = 1 ∧ n < now.end - now.at - 8
    · rw [ite_eq_left odd, ite_eq_left (by simp [odd.1, odd.2]), Nat.mod_eq_of_lt (show now.at + 8 + n < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]
    · rw [ite_eq_right odd, ite_eq_right (by simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]; omega), Nat.mod_eq_of_lt (show now.at + 8 + n < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (by omega)]
  rw [e]
  simp only [beq_iff_eq, Bool.and_eq_true, Bool.or_eq_true]

theorem remembers_next {f : File} {p : Chunk → Bool} {done : List Chunk} {c : Chunk} {place next : Nat} (now : Remembers f (done.find? p) place)
    (here : At f c next) (some' : next ≠ 0) : Remembers f ((done ++ [c]).find? p) (if place = 0 ∧ p c = true then next else place) := by
  rw [List.find?_append]
  cases found : done.find? p with
  | some a =>
    rw [found] at now
    rw [ite_eq_right (fun h => now.1 h.1)]
    exact now
  | none =>
    rw [found] at now
    obtain rfl : place = 0 := now
    by_cases yes : p c = true
    · simp only [Option.none_or, List.find?_cons, yes, and_self, ite_true, Remembers]
      exact ⟨some', here⟩
    · simp [Remembers, yes]

/- ---- All chunks ---- -/

/-- The walk through a part of the file is somewhere among its chunks. -/
structure Stands (f g : File) (o : Nat) (cs : List Chunk) (now : WebpWalk) : Prop where
  here : ∃ steps i done rest, readChunks g steps i = .ok rest ∧ cs = done ++ rest ∧ i ≤ g.size ∧ g.size ≤ i + 8 * steps ∧
    now.at = o + i ∧ 1 ≤ o + i ∧ Knows f done now ∧ done.length ≤ i ∧ (now.ended ≠ 0 → rest = [])
  «end» : now.end = o + g.size

theorem stands_next (any : Any) (s : State) {f g : File} {o : Nat} {cs : List Chunk} {data : Nat → Nat} {now : WebpWalk} (reads : Reads f data)
    (small : f.size ≤ 2 ^ 28) (region : Part f g o) (stands : Stands f g o cs now) : Stands f g o cs (webpSaysChunk any s now data) := by
  obtain ⟨⟨steps, i, done, rest, ok, split, inside, enough, place, one, knows, few, last⟩, stop⟩ := stands
  have fits := region.inside
  by_cases more : now.ended = 0
  case neg =>
    have same : webpSaysChunk any s now data = { now with ended := 1 } := by simp [webpSaysChunk, webpSaysEnd, more]
    rw [same]
    exact ⟨⟨steps, i, done, rest, ok, split, inside, enough, place, one, ⟨knows.frames, knows.frame, knows.canvas, knows.picture⟩, few, fun _ => last more⟩, stop⟩
  rw [says_chunk any s reads small more (by omega) (by omega), stop, place]
  by_cases ends : i = g.size
  · rw [ite_eq_left (.inl (by omega))]
    have none' : rest = [] := by
      cases steps with
      | zero => cases ok; rfl
      | succ steps => rw [readChunks, ite_eq_left ends] at ok; cases ok; rfl
    exact ⟨⟨steps, i, done, rest, ok, split, inside, enough, rfl, one, ⟨knows.frames, knows.frame, knows.canvas, knows.picture⟩, few, fun _ => none'⟩, rfl⟩
  obtain ⟨steps, rfl⟩ : ∃ k, steps = k + 1 := ⟨steps - 1, by omega⟩
  obtain ⟨c, others, rfl, here, next, ok⟩ := chunk_ok region ok ends
  have size := here.size
  rw [ite_eq_right (by omega)]
  have counted : (done.filter isFrame).length ≤ done.length := List.length_filter_le _ _
  refine ⟨⟨steps, _, done ++ [c], others, ok, by simp [split], next, by omega, ?_, by omega, ⟨?_, ?_, ?_, ?_⟩, by simp only [List.length_append, List.length_singleton]; omega,
    fun no => absurd rfl no⟩, rfl⟩
  · simp only
    split <;> omega
  · simp only [List.filter_append, List.length_append, ← frame_name here, knows.frames]
    by_cases yes : isFrame c = true
    · simp only [yes, ite_true, List.filter_cons, List.filter_nil, List.length_singleton]; omega
    · simp [yes]
  · intro x get
    simp only [List.filter_append, ← frame_name here] at get ⊢
    by_cases yes : isFrame c = true
    · simp only [yes, List.filter_cons, ite_true, List.filter_nil, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at get ⊢
      exact get ▸ here
    · simp only [yes, List.filter_cons, List.filter_nil, List.append_nil, Bool.false_eq_true, ite_false] at get ⊢
      exact knows.frame x get
  · simp only [← canvas_name here]
    exact remembers_next knows.canvas here (by omega)
  · simp only [← picture_name here]
    exact remembers_next knows.picture here (by omega)

theorem stands {f g : File} {o : Nat} {cs : List Chunk} {data : Nat → Nat} {first now : WebpWalk} (reads : Reads f data)
    (small : f.size ≤ 2 ^ 28) (region : Part f g o) (start : Stands f g o cs first) (walked : Walked data first now) : Stands f g o cs now := by
  induction walked with
  | start => exact start
  | chunk any s _ ih => exact stands_next any s reads small region ih

theorem stands_start {f g : File} {o i : Nat} {cs : List Chunk} {now : WebpWalk} (ok : readChunks g g.size i = .ok cs) (inside : i ≤ g.size) (some' : 1 ≤ o + i)
    (same : now = { «at» := o + i, «end» := o + g.size, ended := 0, canvas := 0, frames := 0, frame := 0, picture := 0 }) : Stands f g o cs now := by
  subst same
  exact ⟨⟨g.size, i, [], cs, ok, rfl, inside, by omega, rfl, some', ⟨rfl, by simp, rfl, rfl⟩, Nat.zero_le _, fun no => absurd rfl no⟩, rfl⟩

/-- The walk has found the n-th frame of the definition. -/
theorem Stands.frame {f g : File} {o n : Nat} {cs : List Chunk} {now : WebpWalk} (stands : Stands f g o cs now) (count : now.frames = n + 1) :
    ∃ c, (cs.filter isFrame)[n]? = some c ∧ At f c now.frame := by
  obtain ⟨⟨_, _, done, rest, -, rfl, -, -, -, -, knows, -, -⟩, -⟩ := stands
  have size := knows.frames
  rw [count] at size
  have last : (done.filter isFrame).getLast? = (done.filter isFrame)[n]? := by rw [List.getLast?_eq_getElem?, ← size]; rfl
  obtain ⟨c, get⟩ : ∃ c, (done.filter isFrame)[n]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  refine ⟨c, ?_, knows.frame c (last.trans get)⟩
  rw [List.filter_append, List.getElem?_append_left (by omega), get]

/- ---- A frame ---- -/

theorem frame_picture {chunks : List Chunk} {w h : Nat} {image : Image} (ok : readFrame chunks = .ok (w, h, image)) :
    ∃ c, chunks.find? isPicture = some c ∧ if c.is "VP8L" = true then ∃ p, readVp8l c.payload = .ok p ∧ w = p.w ∧ h = p.h
      else ∃ v, readVp8 c.payload = .ok v ∧ w = v.w ∧ h = v.h := by
  -- Both ways through the first part go on with this.
  have rest (alpha : Option Chunk) (picture : Chunk) (ok : (do
      if picture.is "VP8L" then
        let p ← readVp8l picture.payload
        return (p.w, p.h, .pixels (p.map Color.light))
      else
        rule "alpha doesn't stand alone" (picture.is "VP8 ")
        let v ← readVp8 picture.payload
        let alpha ← alpha.mapM fun c => readAlpha v.w v.h c.payload
        return (v.w, v.h, .video { v with alpha }) : Read (Nat × Nat × Image)) = .ok (w, h, image)) :
      isPicture picture = true ∧ if picture.is "VP8L" = true then ∃ p, readVp8l picture.payload = .ok p ∧ w = p.w ∧ h = p.h
        else ∃ v, readVp8 picture.payload = .ok v ∧ w = v.w ∧ h = v.h := by
    by_cases lossless : picture.is "VP8L" = true
    · rw [ite_eq_left lossless] at ok ⊢
      obtain ⟨p, read, ok⟩ := ok_bind ok
      cases ok
      exact ⟨by simp [isPicture, lossless], p, read, rfl, rfl⟩
    · rw [ite_eq_right lossless] at ok ⊢
      obtain ⟨_, lossy, ok⟩ := ok_bind ok
      obtain ⟨v, read, ok⟩ := ok_bind ok
      obtain ⟨_, _, ok⟩ := ok_bind ok
      cases ok
      exact ⟨by simp [isPicture, rule_ok lossy], v, read, rfl, rfl⟩
  have same : chunks.find? isPicture = (chunks.filter fun c => c.is "ALPH" || c.is "VP8 " || c.is "VP8L").find? isPicture := by
    rw [List.find?_filter]
    congr 1
    funext c
    unfold isPicture
    cases c.is "ALPH" <;> cases c.is "VP8 " <;> cases c.is "VP8L" <;> rfl
  rw [same]
  unfold readFrame at ok
  dsimp only at ok
  split at ok
  · rename_i picture eq
    have own := rest none picture ok
    rw [eq]
    exact ⟨picture, by simp [own.1], own.2⟩
  · rename_i a b eq
    obtain ⟨_, only, ok⟩ := ok_bind ok
    have own := rest (some a) b ok
    have only := rule_ok only
    have no : isPicture a = false := by
      simp only [Chunk.is, beq_iff_eq] at only
      simp only [isPicture, Chunk.is, only]
      decide
    rw [eq]
    exact ⟨b, by simp [own.1, no], own.2⟩
  · obtain ⟨_, no, _⟩ := ok_bind ok
    cases no

theorem flag_iff {n : Nat} : (if n.testBit 0 then After.clear else After.keep) = .keep ↔ n % 2 = 0 := by
  rw [Nat.testBit_zero]
  split <;> rename_i h <;> simp at h <;> simp <;> omega

theorem frame_ok {f : File} {w h p : Nat} {c : Chunk} {step : Step} (here : At f c p) (ok : readAnimationFrame w h c.payload = .ok step) :
    16 ≤ c.payload.size ∧ step.place.x = 2 * three f (p + 8) ∧ step.place.y = 2 * three f (p + 11) ∧ (step.after = .keep ↔ at0 f (p + 23) % 2 = 0) ∧
    Inside w h step.place ∧ ∃ chunks, readChunks c.payload c.payload.size 16 = .ok chunks ∧ ∃ image, readFrame chunks = .ok (step.place.w, step.place.h, image) := by
  unfold readAnimationFrame at ok
  obtain ⟨x, hx, ok⟩ := ok_bind ok
  obtain ⟨y, hy, ok⟩ := ok_bind ok
  obtain ⟨a, ha, ok⟩ := ok_bind ok
  obtain ⟨b, hb, ok⟩ := ok_bind ok
  obtain ⟨time, ht, ok⟩ := ok_bind ok
  obtain ⟨flags, hf, ok⟩ := ok_bind ok
  obtain ⟨_, inside, ok⟩ := ok_bind ok
  obtain ⟨chunks, hc, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨⟨pw, ph, image⟩, hp, ok⟩ := ok_bind ok
  obtain ⟨_, same, ok⟩ := ok_bind ok
  cases ok
  have inside := of_decide_eq_true (rule_ok inside)
  have same := of_decide_eq_true (rule_ok same)
  obtain ⟨-, rfl⟩ := three_ok hx
  obtain ⟨-, rfl⟩ := three_ok hy
  obtain ⟨last, rfl⟩ := byte_ok hf
  refine ⟨by omega, ?_, ?_, ?_, ?_, chunks, hc, image, ?_⟩
  · simp only [here.part.three (i := 0) (by omega), Nat.add_zero]; omega
  · simp only [here.part.three (i := 3) (by omega), Nat.add_assoc, Nat.reduceAdd]; omega
  · simp only [here.part.bytes 15 last, Nat.add_assoc, Nat.reduceAdd]; exact flag_iff
  · constructor <;> simp only <;> omega
  · simp only at same ⊢; rw [hp, same.1, same.2]

/-- What webp_says_place() says -/
theorem says_place (any : Any) (s : State) {f : File} {data : Nat → Nat} (reads : Reads f data) {frame : Nat} (inside : frame + 24 ≤ f.size)
    {x y gone : Int} (says : webpSaysPlace any s (behind data frame) x y gone ≠ 0) :
    x = (2 * three f (frame + 8) : Nat) ∧ y = (2 * three f (frame + 11) : Nat) ∧ (gone = 0 ↔ at0 f (frame + 23) % 2 = 0) := by
  have b (k : Nat) (less : k < 24) : behind data frame k = at0 f (frame + k) := reads _ (by omega)
  have a := at0_small f
  have half (n : Nat) : Int.tmod ((n : Nat) : Int) 2 = ((n % 2 : Nat) : Int) := rfl
  have sx := three_small f (frame + 8)
  have sy := three_small f (frame + 11)
  have tx : at0 f (frame + 8) + 256 * at0 f (frame + 9) + 65536 * at0 f (frame + 10) = three f (frame + 8) := rfl
  have ty : at0 f (frame + 11) + 256 * at0 f (frame + 12) + 65536 * at0 f (frame + 13) = three f (frame + 11) := rfl
  simp only [webpSaysPlace, b 8 (by omega), b 9 (by omega), b 10 (by omega), b 11 (by omega), b 12 (by omega), b 13 (by omega), b 23 (by omega), half] at says
  rw [three_bytes (a _) (a _) (a _), three_bytes (a _) (a _) (a _), tx, ty, Nat.mod_eq_of_lt (show 2 * three f (frame + 8) < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show 2 * three f (frame + 11) < 2 ^ 32 by omega), small_int (by omega), small_int (by omega)] at says
  simp only [ne_eq, Int.natCast_eq_zero, Bool.toNat_eq_zero, Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at says
  obtain ⟨⟨hx, hy⟩, ends⟩ := says
  refine ⟨hx, hy, ?_⟩
  rw [Bool.eq_iff_iff] at ends
  simp only [beq_iff_eq] at ends
  rw [ends]
  omega

/-- What webp_says_size() says -/
theorem says_size (any : Any) (s : State) {f : File} {data : Nat → Nat} (reads : Reads f data) {picture : Nat}
    (inside : picture + 13 ≤ f.size) (more : four f picture ≠ 1278758998 → picture + 18 ≤ f.size) {w h : Int}
    (says : webpSaysSize any s (behind data picture) w h ≠ 0) :
    if four f picture = 1278758998 then w = (1 + four f (picture + 9) % 16384 : Nat) ∧ h = (1 + four f (picture + 9) / 16384 % 16384 : Nat)
    else w = ((at0 f (picture + 14) + 256 * at0 f (picture + 15)) % 16384 : Nat) ∧ h = ((at0 f (picture + 16) + 256 * at0 f (picture + 17)) % 16384 : Nat) := by
  have b (k : Nat) (less : picture + k < f.size) : behind data picture k = at0 f (picture + k) := reads _ less
  have a := at0_small f
  have name : at0 f picture + 256 * at0 f (picture + 1) + 65536 * at0 f (picture + 2) + 16777216 * at0 f (picture + 3) = four f picture := rfl
  have sides : at0 f (picture + 9) + 256 * at0 f (picture + 10) + 65536 * at0 f (picture + 11) + 16777216 * at0 f (picture + 12) = four f (picture + 9) := rfl
  unfold webpSaysSize at says
  rw [b 0 (by omega), b 1 (by omega), b 2 (by omega), b 3 (by omega), Nat.add_zero, four_bytes (a _) (a _) (a _) (a _), name] at says
  by_cases lossless : four f picture = 1278758998
  · rw [ite_eq_left lossless]
    rw [ite_eq_left (by simp [lossless])] at says
    simp only [b 9 (by omega), b 10 (by omega), b 11 (by omega), b 12 (by omega)] at says
    rw [four_bytes (a _) (a _) (a _) (a _), sides] at says
    rw [Nat.mod_eq_of_lt (show 1 + four f (picture + 9) % 16384 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show 1 + four f (picture + 9) / 16384 % 16384 < 2 ^ 32 by omega),
      small_int (by omega), small_int (by omega)] at says
    simpa using says
  · have := more lossless
    rw [ite_eq_right lossless]
    rw [ite_eq_right (by simpa using lossless)] at says
    simp only [b 14 (by omega), b 15 (by omega), b 16 (by omega), b 17 (by omega)] at says
    rw [two_bytes (a _) (a _), two_bytes (a _) (a _), small_int (by omega), small_int (by omega)] at says
    simpa using says

/- ---- The file ---- -/

theorem canvas_not_frame {c : Chunk} (yes : isCanvas c = true) : isFrame c = false := by
  simp only [isCanvas, Chunk.is, beq_iff_eq] at yes
  simp only [isFrame, Chunk.is, yes]
  decide

/-- Metadata in front of the header changes nothing about the frames. -/
theorem header_first {chunks rest : List Chunk} {first : Chunk} (eq : headerFirst chunks = first :: rest) (yes : isCanvas first = true) :
    chunks.find? isCanvas = some first ∧ chunks.filter isFrame = rest.filter isFrame := by
  unfold headerFirst at eq
  simp only at eq
  have front : ∀ c ∈ chunks.takeWhile (·.place.isNone), isCanvas c = false := by
    intro c mem
    have none' := List.all_eq_true.mp List.all_takeWhile c mem
    simp only [Chunk.place, Option.isNone_iff_eq_none, List.findIdx?_eq_none_iff] at none'
    exact none' "VP8X" (by simp)
  have parted {t d l : List Chunk} (h : t ++ d = l) : l = t ++ l.drop t.length := by subst h; simp
  have all := parted (List.takeWhile_append_dropWhile (p := (·.place.isNone)) (l := chunks))
  have simple (same : chunks = first :: rest) : chunks.find? isCanvas = some first ∧ chunks.filter isFrame = rest.filter isFrame := by
    rw [same]
    simp [yes, canvas_not_frame yes]
  split at eq
  · rename_i c others get
    split at eq
    · rw [get] at all
      generalize chunks.takeWhile (·.place.isNone) = before at *
      cases eq
      rw [all, List.find?_append, List.filter_append, List.filter_append, List.find?_eq_none.mpr (by simpa using front)]
      simp [yes, canvas_not_frame yes]
    · exact simple eq
  · exact simple eq

theorem movie_ok {chunks : List Chunk} {m : Movie} (ok : readMovie chunks = .ok m) (animated : m.animated = true) :
    (∃ first, chunks.find? isCanvas = some first ∧ 10 ≤ first.payload.size ∧ m.w = three first.payload 4 + 1 ∧ m.h = three first.payload 7 + 1) ∧
    (chunks.filter isFrame).mapM (fun c => readAnimationFrame m.w m.h c.payload) = .ok m.steps ∧ chunks.filter isFrame ≠ [] := by
  unfold readMovie at ok
  split at ok
  case h_2 => cases ok
  rename_i first rest eq
  split at ok
  · obtain ⟨_, _, ok⟩ := ok_bind ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    obtain ⟨⟨_, _, _⟩, _, ok⟩ := ok_bind ok
    cases ok
    cases animated
  rename_i yes
  obtain ⟨flags, _, ok⟩ := ok_bind ok
  obtain ⟨w, hw, ok⟩ := ok_bind ok
  obtain ⟨h, hh, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  cases flag : flags.testBit 1 with
  | false =>
    simp only [flag, Bool.false_eq_true, ite_false] at ok
    obtain ⟨⟨_, _, _⟩, _, ok⟩ := ok_bind ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    cases ok
    cases animated
  | true =>
  simp only [flag, ite_true] at ok
  obtain ⟨⟨steps, plays⟩, hs, ok⟩ := ok_bind ok
  cases ok
  obtain ⟨found, same⟩ := header_first eq (by simpa [isCanvas] using yes)
  obtain ⟨-, rfl⟩ := three_ok hw
  obtain ⟨inside, rfl⟩ := three_ok hh
  refine ⟨⟨first, found, by omega, rfl, rfl⟩, ?_⟩
  unfold readAnimation at hs
  obtain ⟨_, _, hs⟩ := ok_bind hs
  obtain ⟨_, some', hs⟩ := ok_bind hs
  split at hs
  · obtain ⟨_, _, hs⟩ := ok_bind hs
    obtain ⟨_, _, hs⟩ := ok_bind hs
    obtain ⟨all, frames, hs⟩ := ok_bind hs
    cases hs
    rw [same]
    refine ⟨frames, ?_⟩
    have some' := rule_ok some'
    intro none'
    rw [show rest.filter (·.is "ANMF") = rest.filter isFrame from rfl, none'] at some'
    cases some'
  · cases hs

theorem file_ok {f : File} {m : Movie} (ok : readWebp f = .ok m) :
    ∃ riff chunks, Part f riff 8 ∧ riff.size = four f 4 ∧ 4 ≤ riff.size ∧ readChunks riff riff.size 4 = .ok chunks ∧ readMovie chunks = .ok m := by
  unfold readWebp at ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨size, hs, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨riff, hr, ok⟩ := ok_bind ok
  obtain ⟨_, named, ok⟩ := ok_bind ok
  obtain ⟨chunks, hc, ok⟩ := ok_bind ok
  obtain ⟨-, same⟩ := four_ok hs
  obtain ⟨region, length⟩ := extracted hr
  have named := rule_ok named
  simp only [hasAt, Bool.and_eq_true, decide_eq_true_eq] at named
  have four : (ascii "WEBP").length = 4 := rfl
  have inside := named.1
  exact ⟨riff, chunks, region, length.trans same, by omega, hc, ok⟩

theorem says_file (any : Any) (s : State) {f : File} {data : Nat → Nat} (reads : Reads f data) (small : f.size ≤ 2 ^ 28) (inside : 8 + four f 4 ≤ f.size) :
    webpSaysFile any s data f.size = { «at» := 12, «end» := 8 + four f 4, ended := 0, canvas := 0, frames := 0, frame := 0, picture := 0 } := by
  have a := at0_small f
  have length : at0 f 4 + 256 * at0 f 5 + 65536 * at0 f 6 + 16777216 * at0 f 7 = four f 4 := rfl
  unfold webpSaysFile
  dsimp only
  rw [reads 4 (by omega), reads 5 (by omega), reads 6 (by omega), reads 7 (by omega), four_bytes (a _) (a _) (a _) (a _), length,
    show (f.size + (2 ^ 32 - 8)) % 2 ^ 32 = f.size - 8 by omega]
  by_cases less : four f 4 < f.size - 8
  · rw [ite_eq_left (by simpa using less), Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  · rw [ite_eq_right (by simpa using less), show f.size = 8 + four f 4 by omega]

theorem says_inside (any : Any) (s : State) {f : File} {data : Nat → Nat} (reads : Reads f data) (small : f.size ≤ 2 ^ 28) {frame : Nat}
    (inside : frame + 8 + four f (frame + 4) ≤ f.size) :
    webpSaysInside any s data frame =
      { «at» := frame + 8 + 16, «end» := frame + 8 + four f (frame + 4), ended := 0, canvas := 0, frames := 0, frame := 0, picture := 0 } := by
  have a := four_same reads small (i := frame + 4) (by omega)
  have b : (frame + 4) % 2 ^ 32 = frame + 4 := by omega
  unfold webpSaysInside
  simp only [b, a]
  congr 1 <;> omega

theorem says_canvas (any : Any) (s : State) {f : File} {data : Nat → Nat} (reads : Reads f data) {canvas : Nat}
    (inside : canvas + 18 ≤ f.size) : webpSaysCanvas any s (behind data canvas) (three f (canvas + 12) + 1 : Nat) (three f (canvas + 15) + 1 : Nat) ≠ 0 := by
  have b (k : Nat) (less : k < 18) : behind data canvas k = at0 f (canvas + k) := reads _ (by omega)
  have a := at0_small f
  have := three_small f (canvas + 12)
  have := three_small f (canvas + 15)
  have tw : at0 f (canvas + 12) + 256 * at0 f (canvas + 13) + 65536 * at0 f (canvas + 14) = three f (canvas + 12) := rfl
  have th : at0 f (canvas + 15) + 256 * at0 f (canvas + 16) + 65536 * at0 f (canvas + 17) = three f (canvas + 15) := rfl
  simp only [webpSaysCanvas, b 12 (by omega), b 13 (by omega), b 14 (by omega), b 15 (by omega), b 16 (by omega), b 17 (by omega)]
  rw [three_bytes (a _) (a _) (a _), three_bytes (a _) (a _) (a _), tw, th, show (1 + three f (canvas + 12)) % 2 ^ 32 = three f (canvas + 12) + 1 by omega,
    show (1 + three f (canvas + 15)) % 2 ^ 32 = three f (canvas + 15) + 1 by omega, small_int (by omega), small_int (by omega)]
  simp

theorem counted : Counted := by
  intro f m data outW outH valid animated small reads sizes
  obtain ⟨riff, chunks, region, length, four4, read, movie⟩ := file_ok valid
  obtain ⟨⟨first, canvas, ten, wide, high⟩, frames, some'⟩ := movie_ok movie animated
  obtain ⟨count, each⟩ := mapM_ok frames
  have inside := region.inside
  have on (any s now) (walked : Walked data (webpSaysFile any s data f.size) now) : Stands f riff 8 chunks now :=
    stands reads small region (stands_start read four4 (by omega) (by rw [says_file any s reads small (by omega), length])) walked
  refine ⟨fun any s now walked => ?_, fun n sum counts => ?_⟩
  · obtain ⟨⟨_, _, done, rest, -, split, -, -, -, -, knows, -, last⟩, -⟩ := on any s now walked
    refine ⟨fun some' => ?_, ?_, fun ended => ?_⟩
    · have remembers := knows.canvas
      cases get : done.find? isCanvas with
      | none => rw [get] at remembers; exact absurd remembers some'
      | some c =>
        rw [get] at remembers
        rw [split, List.find?_append, get] at canvas
        cases canvas
        have here := remembers.2
        have := here.part.inside
        rw [wide, high, here.part.three (by omega), here.part.three (by omega)]
        exact says_canvas any s reads (by omega)
    · rw [knows.frames, count, split, List.filter_append, List.length_append]; omega
    · rw [knows.frames, count, split, last ended, List.append_nil]
  have full : m.steps ≠ [] := by
    intro none'
    rw [none'] at count
    exact some' (List.eq_nil_of_length_eq_zero count.symm)
  suffices n ≤ m.steps.length ∧ Frames.After m outW outH n sum from ⟨this.1, Frames.after_all full this.2⟩
  induction counts with
  | start => exact ⟨Nat.zero_le _, Frames.after_start m outW outH⟩
  | @frame n sum now within any s r gone any2 s2 _ walked number walked2 there says1 says2 ih =>
    obtain ⟨c, get, here⟩ := (on any s now walked).frame number
    obtain ⟨step, get, ok⟩ := each _ _ get
    obtain ⟨sixteen, x, y, ends, on2, chunks2, read2, image, picture⟩ := frame_ok here ok
    have fits := here.part.inside
    have size := here.size
    obtain ⟨⟨_, _, done, rest, -, split, -, -, -, -, knows, -, -⟩, -⟩ :=
      stands reads small here.part (stands_start read2 sixteen (by omega) (by rw [says_inside any s reads small (by omega), size])) walked2
    obtain ⟨p, found, sized⟩ := frame_picture picture
    have remembers := knows.picture
    have place : r = rectOf step.place ∧ (gone = 0 ↔ step.after = .keep) := by
      cases get : done.find? isPicture with
      | none => rw [get] at remembers; exact absurd remembers there
      | some c2 =>
        rw [get] at remembers
        rw [split, List.find?_append, get] at found
        cases found
        have at2 := remembers.2
        have fits2 := at2.part.inside
        obtain ⟨hx, hy, hg⟩ := says_place any s reads (by omega) says1
        obtain ⟨rx, ry, rw', rh⟩ := r
        by_cases lossless : p.is "VP8L" = true
        · rw [ite_eq_left lossless] at sized
          obtain ⟨pic, read3, w, h⟩ := sized
          obtain ⟨five, pw, ph⟩ := lossless_size read3
          have name := (lossless_name at2).mp lossless
          have hs := says_size any s reads (by omega) (fun no => absurd name no) says2
          rw [ite_eq_left name] at hs
          rw [at2.part.four (by omega)] at pw ph
          refine ⟨?_, hg.trans ends.symm⟩
          simp only [rectOf, Frames.Followed.Rect.mk.injEq]
          simp only at hx hy hs
          simp only [Nat.add_assoc, Nat.reduceAdd] at pw ph
          exact ⟨by omega, by omega, by omega, by omega⟩
        · rw [ite_eq_right lossless] at sized
          obtain ⟨v, read3, w, h⟩ := sized
          obtain ⟨ten, vw, vh⟩ := lossy_size read3
          have name : four f within.picture ≠ 1278758998 := fun e => lossless ((lossless_name at2).mpr e)
          have hs := says_size any s reads (by omega) (fun _ => by omega) says2
          rw [ite_eq_right name] at hs
          rw [at2.part.bytes 6 (by omega), at2.part.bytes 7 (by omega)] at vw
          rw [at2.part.bytes 8 (by omega), at2.part.bytes 9 (by omega)] at vh
          refine ⟨?_, hg.trans ends.symm⟩
          simp only [rectOf, Frames.Followed.Rect.mk.injEq]
          simp only [Nat.add_assoc, Nat.reduceAdd] at hx hy hs vw vh
          exact ⟨by omega, by omega, by omega, by omega⟩
    have less := (List.getElem?_eq_some_iff.mp get).1
    rw [place.1]
    exact ⟨by omega, Frames.after_next any2 s2 sizes ih.2 get on2 place.2⟩

/-- info: 'Kotsubu.Spec.Webp.counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms counted

end Kotsubu.Spec.Webp
