import Spec.WebpAcceptedFollowed
import Spec.WebpCounted
import Spec.Vp8FirstPart

/-! # Refusals in the search for an animated WebP frame

webp_frame can stop at the end of a walk, at an incomplete header,
at an invalid picture header, or when the frame does not fit. The
outer walk may pass arbitrary chunks before the next ANMF. The inner
walk must use the first VP8 or VP8L chunk, even when ALPH comes first. -/

namespace Kotsubu.Spec.Webp.Accepted

open AcceptedFollowed
open Places (at0 at0_small)
open GifPlaces (ok_bind at0_get!)

theorem lossless_start {g : File} {p : Picture} (read : readVp8l g = .ok p) :
    at0 g 0 = 47 := by
  unfold readVp8l at read
  obtain ⟨⟨_, _⟩, start, _⟩ := ok_bind read
  unfold Vp8l.readImage at start
  obtain ⟨_, _, byte, rest⟩ := Vp8l.Same.bind_ok start
  obtain ⟨low, rfl⟩ := Vp8l.Same.readBits_ok byte
  have first := of_decide_eq_true (Vp8l.Same.rule_ok rest).1
  rw [(lowBits_ok 8 low).2, Places.bits_eq g 8 0 1 (by decide)] at first
  have := at0_small g 0
  simp only [Places.number, Nat.reduceDiv, Nat.reduceMod,
    Nat.reducePow, Nat.div_one, Nat.mul_zero, Nat.add_zero] at first
  omega

theorem lossy_start {g : File} {v : Video} (read : readVp8 g = .ok v) :
    at0 g 0 % 2 = 0 ∧ at0 g 3 = 157 ∧ at0 g 4 = 1 ∧ at0 g 5 = 42 := by
  have ten := (lossy_size read).1
  unfold readVp8 at read
  obtain ⟨_, tag, _⟩ := ok_bind read
  obtain ⟨key, _, _, magic, _⟩ := Vp8.Places.Plain.tag ten tag
  obtain ⟨a, b, c⟩ := Vp8.Places.Plain.code magic
  rw [Vp8.Places.little24, Vp8.Places.little16, at0_get! g 0 (by omega)] at key
  rw [← at0_get! g 3 (by omega), ← at0_get! g 4 (by omega), ← at0_get! g 5 (by omega), a, b, c]
  exact ⟨by omega, rfl, rfl, rfl⟩


/-- The two ways that the picture dimensions are stored. -/
def Header (c : Chunk) (w h : Nat) : Prop :=
  if c.is "VP8L" then ∃ p, readVp8l c.payload = .ok p ∧ w = p.w ∧ h = p.h
  else ∃ v, readVp8 c.payload = .ok v ∧ w = v.w ∧ h = v.h

variable {file : File} {data : Nat → Nat} {c : Chunk} {i w h : Nat}

theorem reads_payload (reads : Reads file data) (here : At file c i)
    (k : Nat) (small : k < c.payload.size) :
    behind data (i + 8) k = at0 c.payload k := by
  have := here.part.inside
  rw [here.part.bytes k small]
  exact reads _ (by omega)

theorem dimensions (reads : Reads file data) (here : At file c i)
    (head : Header c w h) (any : Followed.Any) (s : Followed.State) {width height : Int}
    (size : Followed.webpSaysSize any s (behind data i) width height ≠ 0) :
    width = (w : Int) ∧ height = (h : Int) := by
  have fits := here.part.inside
  unfold Header at head
  split at head
  · rename_i name
    obtain ⟨p, read, rfl, rfl⟩ := head
    obtain ⟨five, pw, ph⟩ := lossless_size read
    have tag := (lossless_name here).mp name
    have hs := says_size any s reads (by omega) (fun no => absurd tag no) size
    rw [ite_eq_left tag] at hs
    rw [here.part.four (by omega)] at pw ph
    simp only [Nat.add_assoc, Nat.reduceAdd] at pw ph
    omega
  · rename_i name
    obtain ⟨v, read, rfl, rfl⟩ := head
    obtain ⟨ten, vw, vh⟩ := lossy_size read
    have notTag : four file i ≠ 1278758998 := fun eq => name ((lossless_name here).mpr eq)
    have hs := says_size any s reads (by omega) (fun _ => by omega) size
    rw [ite_eq_right notTag] at hs
    rw [here.part.bytes 6 (by omega), here.part.bytes 7 (by omega)] at vw
    rw [here.part.bytes 8 (by omega), here.part.bytes 9 (by omega)] at vh
    simp only [Nat.add_assoc, Nat.reduceAdd] at vw vh
    omega


theorem picture (reads : Reads file data) (here : At file c i)
    (head : Header c w h) (wide : 0 < w) (high : 0 < h) (any : Any) (s : State) :
    webpAcceptPicture any s (behind data (i + 8)) (four file (i + 4))
      (if four file i = 1278758998 then 1 else 0) ≠ 0 := by
  have read := reads_payload reads here
  have a := at0_small c.payload
  rw [← here.size]
  unfold Header at head
  split at head
  · rename_i name
    obtain ⟨p, ok, _, _⟩ := head
    have five := (lossless_size ok).1
    rw [ite_eq_left ((lossless_name here).mp name)]
    simp [webpAcceptPicture, five, read 0 (by omega), lossless_start ok]
  · rename_i name
    obtain ⟨v, ok, wv, hv⟩ := head
    obtain ⟨ten, vw, vh⟩ := lossy_size ok
    obtain ⟨key, one, two, three⟩ := lossy_start ok
    have tag : four file i ≠ 1278758998 := fun eq => name ((lossless_name here).mpr eq)
    have even : Int.tmod (at0 c.payload 0 : Int) 2 = 0 := by
      change ((at0 c.payload 0 % 2 : Nat) : Int) = 0
      rw [key]; rfl
    rw [ite_eq_right tag]
    simp only [webpAcceptPicture, read 0 (by omega), read 3 (by omega), read 4 (by omega), read 5 (by omega),
      read 6 (by omega), read 7 (by omega), read 8 (by omega), read 9 (by omega)]
    rw [two_bytes (a _) (a _), two_bytes (a _) (a _), ← vw, ← vh, ← wv, ← hv]
    simp [ten, even, one, two, three, Nat.ne_of_gt wide, Nat.ne_of_gt high]

/-- The inner walk cannot finish without locating an image. At the
    image the header is acceptable, and every rectangle consistent
    with the two independent position and size checks fits. -/
def Gets (data : Nat → Nat) (file : File) (w h pos : Nat) (within : Followed.WebpWalk) : Prop :=
  (within.ended ≠ 0 → within.picture ≠ 0) ∧
  (within.picture ≠ 0 →
    webpAcceptPicture default default (behind data (within.picture + 8)) (four file (within.picture + 4))
      (if four file within.picture = 1278758998 then 1 else 0) ≠ 0 ∧
    ∀ (any : Followed.Any) (s : Followed.State) (x y gone width height : Int),
      Followed.webpSaysPlace any s (behind data pos) x y gone ≠ 0 →
      Followed.webpSaysSize any s (behind data within.picture) width height ≠ 0 →
      webpAcceptPlace default default w h x y width height ≠ 0)

theorem inner (reads : Reads file data) (small : file.size ≤ 2 ^ 28)
    (here : At file c i) {step : Step} (read : readAnimationFrame w h c.payload = .ok step)
    (any : Followed.Any) (s : Followed.State) {within : Followed.WebpWalk}
    (walk : Walked data (Followed.webpSaysInside any s data i) within) :
    Gets data file w h i within := by
  obtain ⟨sixteen, px, py, _, inside, chunks, readChunks', image, readFrame'⟩ := frame_ok here read
  have fits := here.part.inside
  have size := here.size
  obtain ⟨⟨_, _, done, rest, _, split, _, _, _, _, knows, _, last⟩, _⟩ :=
    stands reads small here.part (stands_start readChunks' sixteen (by omega)
      (by rw [says_inside any s reads small (by omega), size])) walk
  obtain ⟨p, found, header⟩ := frame_picture readFrame'
  have remembers := knows.picture
  rw [split, List.find?_append] at found
  cases get : done.find? isPicture with
  | none =>
    rw [get] at remembers found
    refine ⟨fun ended => ?_, fun there => absurd remembers there⟩
    rw [last ended] at found
    contradiction
  | some pictureChunk =>
    rw [get] at remembers found
    cases found
    have at' := remembers.2
    refine ⟨fun _ => remembers.1, fun _ => ⟨picture reads at' header inside.w1 inside.h1 _ _, ?_⟩⟩
    intro any s x y gone width height place size'
    obtain ⟨hx, hy, _⟩ := says_place any s reads (by omega) place
    obtain ⟨hw, hh⟩ := dimensions reads at' header any s size'
    have right := inside.right
    have bottom := inside.bottom
    rw [webpAcceptPlace, hx, hy, hw, hh]
    simp [← px, ← py, ← Int.natCast_add, right, bottom]

/-- A requested frame of a valid animation cannot be rejected at any
    of these four checks. Decoding the image after finding it is separate. -/
theorem next {m : Movie} {n : Nat} (valid : readWebp file = .ok m) (animated : m.animated = true)
    (reads : Reads file data) (small : file.size ≤ 2 ^ 28) (more : n < m.steps.length)
    (any : Followed.Any) (s : Followed.State) {now : Followed.WebpWalk}
    (walk : Walked data (Followed.webpSaysFile any s data file.size) now)
    (stop : now.frames = n ∧ now.ended ≠ 0 ∨ now.frames = n + 1) :
    now.frames = n + 1 ∧ webpAcceptAnmf default default (four file (now.frame + 4)) ≠ 0 ∧
    ∀ within, Walked data (Followed.webpSaysInside any s data now.frame) within →
      Gets data file m.w m.h now.frame within := by
  obtain ⟨riff, chunks, region, length, four4, read, movie⟩ := file_ok valid
  obtain ⟨_, frames, _⟩ := movie_ok movie animated
  obtain ⟨count, each⟩ := mapM_ok frames
  have inside := region.inside
  have on := stands reads small region (stands_start read four4 (by omega)
    (by rw [says_file any s reads small (by omega), length])) walk
  have number : now.frames = n + 1 := by
    rcases stop with ⟨seen, ended⟩ | reached
    · obtain ⟨_, _, done, rest, _, split, _, _, _, _, knows, _, last⟩ := on.here
      rw [knows.frames] at seen
      rw [split, last ended, List.append_nil] at count
      omega
    · exact reached
  obtain ⟨c, get, here⟩ := on.frame number
  obtain ⟨step, _, ok⟩ := each _ _ get
  have sixteen := (frame_ok here ok).1
  rw [here.size] at sixteen
  exact ⟨number, by simp [webpAcceptAnmf, sixteen], fun _ => inner reads small here ok any s⟩

/-- info: 'Kotsubu.Spec.Webp.Accepted.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms next

end Kotsubu.Spec.Webp.Accepted
