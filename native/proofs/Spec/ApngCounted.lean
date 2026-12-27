import Spec.ApngFollowed
import Spec.FrameSums
import Spec.PngInfoSame
import Spec.WebpChunks

/-! # An animated PNG file is only refused if its frames count too much

The reader in native/apng.c goes from chunk to chunk, and apng_count() counts each frame that it finds. CBMC proves that it
takes the steps of native/proofs/memory/apng-walk.h, that each frame counts once, and that apng_says_counts() is true for its
place and its end. `Counts` says the same in Lean. `Counted` follows from that for every valid file: the sum never has more
than the definition, and with all frames it's the same. -/

namespace Kotsubu.Spec.Png.Moving

open FramesFollowed
open GifPlaces (ok_bind rule_ok)
open Webp (mapM_ok behind)
open _root_.Kotsubu.Spec.Png.Places (big32 big32_of number_of' nameAt bytesAt chunk_of head_of lengthAt typeAt extract_all has_bytes letters_number)
open Frames (Sizes Inside rectOf)

/-- `data` has the bytes of the file. -/
def Reads (f : File) (data : Nat → Nat) : Prop := ∀ i, i < f.size → data i = (f.get! i).toNat

/-- Where the reader can be -/
inductive Walked (data : Nat → Nat) (size : Nat) : ApngWalk → Prop
  | start (any : Any) (s : State) : Walked data size (apngSaysBegin any s)
  | chunk (any : Any) (s : State) {now} : Walked data size now → Walked data size (apngSaysChunk any s now data size)

/-- What apng_count() has after n frames -/
inductive Counts (data : Nat → Nat) (size w h outW outH : Nat) : Nat → Frames.Followed.FrameSum → Prop
  | start : Counts data size w h outW outH 0 (Frames.start w h outW outH)
  | frame {n sum now} (any : Any) (s : State) (r : Frames.Followed.Rect) (gone : Int) (any2 : Frames.Followed.Any) (s2 : Frames.Followed.State) :
      Counts data size w h outW outH n sum → Walked data size now → now.frames = n + 1 →
      apngSaysCounts any s (behind data now.frame) r.x r.y r.w r.h gone ≠ 0 →
      Counts data size w h outW outH (n + 1) (Frames.Followed.countFrame any2 s2 sum r gone)

def Counted : Prop :=
  ∀ (f : File) (m : Movie) (data : Nat → Nat) (outW outH : Nat), readPng f = .ok m → m.animated = true → f.size ≤ 2 ^ 23 → Reads f data →
    Sizes m.w m.h outW outH →
    -- The reader finds the canvas, the number of frames, and all frames,
    (∀ any s, apngSaysCanvas any s data m.w m.h ≠ 0) ∧
    (∀ any s now, Walked data f.size now →
      (now.control ≠ 0 → apngSaysFrames any s data now.control m.steps.length ≠ 0) ∧ now.frames ≤ m.steps.length ∧
      (now.ended ≠ 0 → now.frames = m.steps.length)) ∧
    -- and the frames in the sum don't have more than all of them.
    ∀ n sum, Counts data f.size m.w m.h outW outH n sum →
      n ≤ m.steps.length ∧ sum.pixels ≤ m.pixels ∧ sum.results ≤ m.pixelsIn outW outH ∧
      (n = m.steps.length → sum.pixels = (min (2 ^ 26 + 1) m.pixels : Nat) ∧ sum.results = (min (2 ^ 24 + 1) (m.pixelsIn outW outH) : Nat))

/- ---- One chunk ---- -/

def isFrame (c : Chunk) : Bool := c.type == "fcTL"
def isControl (c : Chunk) : Bool := c.type == "acTL"

theorem big32_small (f : File) (i : Nat) : big32 f i < 2 ^ 32 := by
  have := (f.get! i).toNat_lt; have := (f.get! (i + 1)).toNat_lt; have := (f.get! (i + 2)).toNat_lt; have := (f.get! (i + 3)).toNat_lt
  unfold big32
  omega

/-- What the C program sees of a chunk at this place -/
structure Sees (f : File) (c : Chunk) (p : Nat) : Prop where
  size : c.data.size = big32 f p
  inside : p + 12 + c.data.size ≤ f.size
  bytes : ∀ k, k < c.data.size → c.data.get! k = f.get! (p + 8 + k)
  frame : isFrame c = true ↔ nameAt f p = 1717785676
  control : isControl c = true ↔ nameAt f p = 1633899596
  last : c.type = "IEND" ↔ nameAt f p = 1229278788

theorem sees {f : File} {c : Chunk} {p : Nat} (ok : chunk f p = .ok c) : Sees f c p := by
  obtain ⟨data, fits, type⟩ := chunk_of ok
  have length : lengthAt f p = big32 f p := by
    unfold chunk at ok
    obtain ⟨n, ok, _⟩ := ok_bind ok
    rw [← number_of' ok, ← Places.number_of ok]
  have size : c.data.size = lengthAt f p := by rw [data]; exact extract_all (by omega)
  have eight : p + 8 ≤ f.size := by omega
  refine ⟨size.trans length, by omega, fun k less => ?_, ?_, ?_, ?_⟩
  · have := has_bytes (f := f) (i := p + 8) (n := lengthAt f p) (by omega) k (by rw [← data]; exact less)
    rw [← data] at this
    exact UInt8.toNat_inj.mp this.symm
  · rw [isFrame, beq_iff_eq, type "fcTL" rfl]
    exact letters_number (a := 102) (b := 99) (c := 84) (d := 76) rfl eight (by decide) (by decide) (by decide) (by decide)
  · rw [isControl, beq_iff_eq, type "acTL" rfl]
    exact letters_number (a := 97) (b := 99) (c := 84) (d := 76) rfl eight (by decide) (by decide) (by decide) (by decide)
  · rw [type "IEND" rfl]
    exact letters_number (a := 73) (b := 69) (c := 78) (d := 68) rfl eight (by decide) (by decide) (by decide) (by decide)

theorem Sees.number {f : File} {c : Chunk} {p k : Nat} (here : Sees f c p) (inside : k + 4 ≤ c.data.size) : big32 c.data k = big32 f (p + 8 + k) := by
  unfold big32
  rw [here.bytes k (by omega), here.bytes (k + 1) (by omega), here.bytes (k + 2) (by omega), here.bytes (k + 3) (by omega)]
  rfl

/-- A step of the C program, without the limits of its numbers -/
theorem says_chunk (any : Any) (s : State) {f : File} {data : Nat → Nat} (reads : Reads f data) (small : f.size ≤ 2 ^ 23) {now : ApngWalk}
    (more : now.ended = 0) (inside : now.at + 12 ≤ f.size) :
    apngSaysChunk any s now data f.size =
      if f.size - now.at - 12 < big32 f now.at ∨ nameAt f now.at = 1229278788 then { now with ended := 1 } else
        { «at» := now.at + 12 + big32 f now.at, ended := 0
          control := if nameAt f now.at = 1633899596 then now.at else now.control
          frames := if nameAt f now.at = 1717785676 then (now.frames + 1) % 2 ^ 32 else now.frames
          frame := if nameAt f now.at = 1717785676 then now.at else now.frame } := by
  have e (k : Nat) (less : k ≤ 1000) : (now.at + k) % 2 ^ 32 = now.at + k := by omega
  have r (k : Nat) (less : k < 8) : data (now.at + k) = (f.get! (now.at + k)).toNat := reads _ (by omega)
  have r0 : data now.at = (f.get! now.at).toNat := reads _ (by omega)
  have big (k : Nat) := (f.get! (now.at + k)).toNat_lt
  have big0 := (f.get! now.at).toNat_lt
  have length : (((((((16777216 * (data now.at)) % 2 ^ 32) + ((65536 * (data ((now.at + 1) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + ((256 * (data ((now.at + 2) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) +
      (data ((now.at + 3) % 2 ^ 32))) % 2 ^ 32 = big32 f now.at := by
    rw [e 1 (by omega), e 2 (by omega), e 3 (by omega), r0, r 1 (by omega), r 2 (by omega), r 3 (by omega)]
    have := big 1; have := big 2; have := big 3
    unfold big32
    omega
  have name : (((((((16777216 * (data ((now.at + 4) % 2 ^ 32))) % 2 ^ 32) + ((65536 * (data ((((now.at + 4) % 2 ^ 32) + 1) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) +
      ((256 * (data ((((now.at + 4) % 2 ^ 32) + 2) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + (data ((((now.at + 4) % 2 ^ 32) + 3) % 2 ^ 32))) % 2 ^ 32 = nameAt f now.at := by
    simp only [e 4 (by omega), Nat.add_assoc, Nat.reduceAdd, e 5 (by omega), e 6 (by omega), e 7 (by omega)]
    rw [r 4 (by omega), r 5 (by omega), r 6 (by omega), r 7 (by omega)]
    have := big 4; have := big 5; have := big 6; have := big 7
    simp only [nameAt, big32, Nat.add_assoc, Nat.reduceAdd]
    omega
  unfold apngSaysChunk apngSaysEnd
  simp only [length, name]
  have small32 := big32_small f now.at
  generalize big32 f now.at = n at *
  generalize nameAt f now.at = m at *
  have a : (f.size + (2 ^ 32 - now.at)) % 2 ^ 32 = f.size - now.at := by omega
  have b : (f.size - now.at + (2 ^ 32 - 12)) % 2 ^ 32 = f.size - now.at - 12 := by omega
  simp only [a, b, more]
  rw [ite_eq_right (by simp; omega)]
  by_cases ends : f.size - now.at - 12 < n ∨ m = 1229278788
  · rw [ite_eq_left ends, ite_eq_left (by simpa using ends)]
  · rw [ite_eq_right ends, ite_eq_right (by simpa using ends)]
    have c : (((now.at + 12) % 2 ^ 32) + n) % 2 ^ 32 = now.at + 12 + n := by omega
    simp only [c, beq_iff_eq]

/- ---- All chunks ---- -/

/-- The walk is somewhere among the chunks of the file. -/
structure Stands (f : File) (cs : List Chunk) (now : ApngWalk) : Prop where
  here : ∃ steps done rest, chunks f steps now.at = .ok rest ∧ cs = done ++ rest ∧ (now.ended ≠ 0 → ∀ c ∈ rest, c.type = "IEND") ∧
    now.frames = (done.filter isFrame).length ∧ done.length ≤ now.at ∧ (∀ c, (done.filter isFrame).getLast? = some c → Sees f c now.frame) ∧
    (now.control ≠ 0 → ∃ c ∈ done, isControl c = true ∧ Sees f c now.control)

theorem stands_next (any : Any) (s : State) {f : File} {cs : List Chunk} {data : Nat → Nat} {now : ApngWalk} (reads : Reads f data)
    (small : f.size ≤ 2 ^ 23) (stands : Stands f cs now) : Stands f cs (apngSaysChunk any s now data f.size) := by
  obtain ⟨steps, done, rest, ok, split, last, frames, few, frame, control⟩ := stands
  by_cases more : now.ended = 0
  case neg =>
    have same : apngSaysChunk any s now data f.size = { now with ended := 1 } := by simp [apngSaysChunk, apngSaysEnd, more]
    rw [same]
    exact ⟨steps, done, rest, ok, split, fun _ => last more, frames, few, frame, control⟩
  obtain ⟨c, steps', one, next⟩ := head_of ok
  have here := sees one
  have inside := here.inside
  have size := here.size
  rw [says_chunk any s reads small more (by omega)]
  rcases next with ⟨ends, rfl⟩ | ⟨goes, others, rfl, next⟩
  · rw [ite_eq_left (.inr (here.last.mp ends))]
    exact ⟨steps, done, [c], ok, split, fun _ d mem => by rw [List.mem_singleton.mp mem]; exact ends, frames, few, frame, control⟩
  have counted : (done.filter isFrame).length ≤ done.length := List.length_filter_le _ _
  rw [ite_eq_right (by rw [← here.last]; rintro (h | h); omega; exact goes h)]
  refine ⟨steps', done ++ [c], others, by simp only; rw [← size]; exact next, by simp [split], fun no => absurd rfl no, ?_,
    by simp only [List.length_append, List.length_singleton]; omega, fun x get => ?_, fun some' => ?_⟩
  · simp only [List.filter_append, List.length_append, ← here.frame, frames]
    by_cases yes : isFrame c = true
    · simp only [yes, ite_true, List.filter_cons, List.filter_nil, List.length_singleton]; omega
    · simp [yes]
  · simp only [List.filter_append, ← here.frame] at get ⊢
    by_cases yes : isFrame c = true
    · simp only [yes, List.filter_cons, ite_true, List.filter_nil, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at get ⊢
      exact get ▸ here
    · simp only [yes, List.filter_cons, List.filter_nil, List.append_nil, Bool.false_eq_true, ite_false] at get ⊢
      exact frame x get
  · simp only [← here.control] at some' ⊢
    by_cases yes : isControl c = true
    · rw [ite_eq_left yes]
      exact ⟨c, by simp, yes, here⟩
    · rw [ite_eq_right yes] at some' ⊢
      obtain ⟨d, mem, is, there⟩ := control some'
      exact ⟨d, by simp [mem], is, there⟩

theorem stands {f : File} {cs : List Chunk} {data : Nat → Nat} {now : ApngWalk} (reads : Reads f data) (small : f.size ≤ 2 ^ 23)
    (all : chunks f f.size 8 = .ok cs) (walked : Walked data f.size now) : Stands f cs now := by
  induction walked with
  | start any s => exact ⟨f.size, [], cs, all, rfl, fun no => absurd rfl no, rfl, Nat.zero_le _, by simp, fun no => absurd rfl no⟩
  | chunk any s _ ih => exact stands_next any s reads small ih

theorem Stands.frame {f : File} {n : Nat} {cs : List Chunk} {now : ApngWalk} (stands : Stands f cs now) (count : now.frames = n + 1) :
    ∃ c, (cs.filter isFrame)[n]? = some c ∧ Sees f c now.frame := by
  obtain ⟨_, done, rest, -, rfl, -, size, -, frame, -⟩ := stands
  rw [count] at size
  have last : (done.filter isFrame).getLast? = (done.filter isFrame)[n]? := by rw [List.getLast?_eq_getElem?, ← size]; rfl
  obtain ⟨c, get⟩ : ∃ c, (done.filter isFrame)[n]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  refine ⟨c, ?_, frame c (last.trans get)⟩
  rw [List.filter_append, List.getElem?_append_left (by omega), get]

/-- Each chunk takes at least 12 bytes. -/
theorem chunks_few {f : File} : ∀ {steps i : Nat} {cs : List Chunk}, chunks f steps i = .ok cs → i + cs.length ≤ f.size := by
  intro steps
  induction steps with
  | zero => intro i cs ok; cases ok
  | succ steps ih =>
    intro i cs ok
    unfold chunks at ok
    obtain ⟨c, one, ok⟩ := ok_bind ok
    have := (sees one).inside
    split at ok
    · cases ok; simp only [List.length_singleton]; omega
    · obtain ⟨others, next, ok⟩ := ok_bind ok
      cases ok
      have := ih next
      simp only [List.length_cons]; omega

/- ---- What the definition says ---- -/

/-- Each fcTL chunk begins a frame. -/
theorem by_frame (cs : List Chunk) : (byFrame cs).2.map Prod.fst = (cs.filter isFrame).map (·.data) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold byFrame
    by_cases yes : c.type = "fcTL"
    · simp [yes, isFrame, ih]
    · simp [yes, isFrame, ih]

theorem frame_ok {l : Look} {first : Bool} {fctl : File} {cs : List Chunk} {step : Step} (ok : frame l first fctl cs = .ok step) :
    fctl.size = 26 ∧ step.place = ⟨big32 fctl 12, big32 fctl 16, big32 fctl 4, big32 fctl 8⟩ ∧ (step.after = .keep ↔ (fctl.get! 24).toNat = 0) ∧
    Inside l.header.w l.header.h step.place := by
  unfold frame at ok
  obtain ⟨_, size, ok⟩ := ok_bind ok
  obtain ⟨w, hw, ok⟩ := ok_bind ok
  obtain ⟨h, hh, ok⟩ := ok_bind ok
  obtain ⟨x, hx, ok⟩ := ok_bind ok
  obtain ⟨y, hy, ok⟩ := ok_bind ok
  obtain ⟨_, some', ok⟩ := ok_bind ok
  obtain ⟨_, inside, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨way, hway, ok⟩ := ok_bind ok
  have size := of_decide_eq_true (rule_ok size)
  have some' := rule_ok some'
  have inside := rule_ok inside
  simp only [Bool.and_eq_true, decide_eq_true_eq] at some' inside
  have way' : (fctl.get! 24).toNat = way := by
    unfold byte at hway
    rw [dite_eq_left (show 24 < fctl.size by omega)] at hway
    cases hway
    rw [ReadFacts.get_at (by omega)]
  have place : (⟨x, y, w, h⟩ : Rect) = ⟨big32 fctl 12, big32 fctl 16, big32 fctl 4, big32 fctl 8⟩ := by
    rw [number_of' hx, number_of' hy, number_of' hw, number_of' hh]
  have on : Inside l.header.w l.header.h ⟨x, y, w, h⟩ := ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega⟩
  dsimp only at ok
  split at ok
  all_goals obtain ⟨after, ha, ok⟩ := ok_bind ok
  case h_4 => cases ha
  all_goals
    cases ha
    obtain ⟨_, _, ok⟩ := ok_bind ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    split at ok
    · obtain ⟨_, _, ok⟩ := ok_bind ok
      obtain ⟨_, _, ok⟩ := ok_bind ok
      obtain ⟨_, _, ok⟩ := ok_bind ok
      obtain ⟨_, _, ok⟩ := ok_bind ok
      cases ok
      refine ⟨size, place, ?_, on⟩
      rw [way']
      first | (simp; done) | (dsimp only; split <;> simp)
    · obtain ⟨_, _, ok⟩ := ok_bind ok
      obtain ⟨_, _, ok⟩ := ok_bind ok
      cases ok
      refine ⟨size, place, ?_, on⟩
      rw [way']
      first | (simp; done) | (dsimp only; split <;> simp)

theorem animation_ok {l : Look} {cs : List Chunk} {actl : File} {steps : List Step} {plays : Option Nat} (ok : animation l cs actl = .ok (steps, plays)) :
    actl.size = 8 ∧ steps.length = big32 actl 0 ∧ 0 < steps.length ∧ steps.length = (cs.filter isFrame).length ∧
    ∀ (n : Nat) (c : Chunk), (cs.filter isFrame)[n]? = some c → ∃ step first own, steps[n]? = some step ∧ frame l first c.data own = .ok step := by
  unfold animation at ok
  obtain ⟨_, size, ok⟩ := ok_bind ok
  obtain ⟨all, count, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  simp only at ok
  generalize parted : byFrame (cs.filter fun c => ["fcTL", "IDAT", "fdAT"].contains c.type) = both at ok
  obtain ⟨front, frames⟩ := both
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨_, many, ok⟩ := ok_bind ok
  obtain ⟨found, each, ok⟩ := ok_bind ok
  cases ok
  have size := of_decide_eq_true (rule_ok size)
  have many := rule_ok many
  simp only [Bool.and_eq_true, decide_eq_true_eq] at many
  obtain rfl := number_of' count
  have same := by_frame (cs.filter fun c => ["fcTL", "IDAT", "fdAT"].contains c.type)
  rw [parted, List.filter_filter, show (fun a => isFrame a && ["fcTL", "IDAT", "fdAT"].contains a.type) = isFrame from by
    funext c
    by_cases yes : c.type = "fcTL" <;> simp [isFrame, yes]] at same
  simp only at same
  obtain ⟨length, each⟩ := mapM_ok each
  rw [List.length_zipIdx] at length
  dsimp only at length each
  have lengths := congrArg List.length same
  rw [List.length_map, List.length_map] at lengths
  refine ⟨size, by omega, by omega, by omega, fun n c get => ?_⟩
  have get2 := congrArg (·[n]?) same
  simp only [List.getElem?_map, get, Option.map_some] at get2
  cases part : frames[n]? with
  | none => rw [part] at get2; cases get2
  | some p =>
    rw [part] at get2
    obtain ⟨fctl, own⟩ := p
    simp only [Option.map_some, Option.some.injEq] at get2
    subst get2
    obtain ⟨step, get3, ok⟩ := each n ((c.data, own), n) (by rw [List.getElem?_zipIdx, part]; simp)
    exact ⟨step, _, own, get3, ok⟩

theorem look_header {h : Header} {cs : List Chunk} {l : Look} (ok : look h cs = .ok l) : l.header = h := by
  unfold look at ok
  dsimp only at ok
  split at ok
  all_goals obtain ⟨_, no, ok⟩ := ok_bind ok
  case h_2 => cases no
  all_goals
    split at ok <;> (obtain ⟨_, _, ok⟩ := ok_bind ok; cases ok; rfl)

theorem header_ok {data : File} {h : Header} (ok : header data = .ok h) : data.size = 13 ∧ h.w = big32 data 0 ∧ h.h = big32 data 4 := by
  unfold header at ok
  obtain ⟨_, size, ok⟩ := ok_bind ok
  obtain ⟨w, hw, ok⟩ := ok_bind ok
  obtain ⟨g, hg, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  split at ok
  · cases ok
  · obtain ⟨_, _, ok⟩ := ok_bind ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    cases ok
    exact ⟨of_decide_eq_true (rule_ok size), number_of' hw, number_of' hg⟩

/-- A valid file with an animation: its chunks, its size, its only acTL chunk and its frames -/
theorem file_ok {f : File} {m : Movie} (ok : readPng f = .ok m) (animated : m.animated = true) :
    ∃ cs l, chunks f f.size 8 = .ok cs ∧ l.header.w = m.w ∧ l.header.h = m.h ∧
      (∀ c, cs.head? = some c → c.data.size = 13 ∧ m.w = big32 c.data 0 ∧ m.h = big32 c.data 4) ∧
      ∃ actl plays, (∀ c ∈ cs, isControl c = true → c.data = actl) ∧ animation l cs actl = .ok (m.steps, plays) := by
  unfold readPng at ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨cs, all, ok⟩ := ok_bind ok
  obtain ⟨_, order, ok⟩ := ok_bind ok
  obtain ⟨h, hh, ok⟩ := ok_bind ok
  obtain ⟨l, hl, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  dsimp only at ok
  split at ok
  case h_2 =>
    obtain ⟨⟨_, _⟩, _, ok⟩ := ok_bind ok
    cases ok
    simp_all
  rename_i actl some'
  obtain ⟨⟨steps, plays⟩, moves, ok⟩ := ok_bind ok
  cases ok
  dsimp only
  obtain ⟨thirteen, wide, high⟩ := header_ok hh
  have own := look_header hl
  refine ⟨cs, l, all, by rw [own], by rw [own], fun c head => ?_, ?_⟩
  · unfold ordered at order
    obtain ⟨_, first, _⟩ := ok_bind order
    have begins := rule_ok first
    rw [head] at begins
    obtain ⟨others, rfl⟩ : ∃ others, cs = c :: others := by
      cases cs with
      | nil => cases head
      | cons d others => cases head; exact ⟨others, rfl⟩
    have same : (find (c :: others) "IHDR").getD .empty = c.data := by
      have begins : (c.type == "IHDR") = true := begins
      simp [find, begins]
    rw [same] at thirteen wide high
    exact ⟨thirteen, wide, high⟩
  · refine ⟨actl, plays, fun c mem is => ?_, moves⟩
    simp only [find, Option.map_eq_some_iff] at some'
    obtain ⟨d, found, rfl⟩ := some'
    have mem2 := (List.takeWhile_prefix _).subset (List.mem_of_find?_eq_some found)
    have is2 : isControl d = true := List.find?_some found
    unfold ordered at order
    obtain ⟨_, _, order⟩ := ok_bind order
    obtain ⟨_, _, order⟩ := ok_bind order
    obtain ⟨_, twice, _⟩ := ok_bind order
    have twice := rule_ok twice
    simp only [List.all_eq_true, decide_eq_true_eq] at twice
    have one := twice "acTL" (by simp)
    rw [List.countP_eq_length_filter] at one
    have c1 : c ∈ cs.filter (·.type == "acTL") := List.mem_filter.mpr ⟨mem, is⟩
    have d1 : d ∈ cs.filter (·.type == "acTL") := List.mem_filter.mpr ⟨mem2, is2⟩
    generalize cs.filter (·.type == "acTL") = controls at one c1 d1
    match controls, one with
    | [], _ => cases c1
    | [x], _ => rw [List.mem_singleton.mp c1, List.mem_singleton.mp d1]

/- ---- What the C program says about a chunk ---- -/

/-- A number in C, as it is in the file -/
theorem number_same {f : File} {data : Nat → Nat} (reads : Reads f data) (small : f.size ≤ 2 ^ 23) {i : Nat} (inside : i + 4 ≤ f.size) :
    (((((((16777216 * (data i)) % 2 ^ 32) + ((65536 * (data ((i + 1) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) + ((256 * (data ((i + 2) % 2 ^ 32))) % 2 ^ 32)) % 2 ^ 32) +
      (data ((i + 3) % 2 ^ 32))) % 2 ^ 32 = big32 f i := by
  have e (k : Nat) (less : k < 4) : (i + k) % 2 ^ 32 = i + k := by omega
  rw [e 1 (by omega), e 2 (by omega), e 3 (by omega), reads i (by omega), reads (i + 1) (by omega), reads (i + 2) (by omega), reads (i + 3) (by omega)]
  have := (f.get! i).toNat_lt; have := (f.get! (i + 1)).toNat_lt; have := (f.get! (i + 2)).toNat_lt; have := (f.get! (i + 3)).toNat_lt
  unfold big32
  omega

theorem small_int {n : Nat} (less : n < 2 ^ 31) : Int.bmod ((n : Nat) : Int) (2 ^ 32) = n := by rw [Int.bmod_def]; omega

theorem says_canvas (any : Any) (s : State) {f : File} {data : Nat → Nat} (reads : Reads f data) (small : f.size ≤ 2 ^ 23) (inside : 24 ≤ f.size)
    (wide : big32 f 16 < 2 ^ 31) (high : big32 f 20 < 2 ^ 31) : apngSaysCanvas any s data (big32 f 16) (big32 f 20) ≠ 0 := by
  have a := number_same reads small (i := 16) (by omega)
  have b := number_same reads small (i := 20) (by omega)
  simp only [Nat.reduceAdd, Nat.reduceMod, Nat.reducePow] at a b
  simp only [apngSaysCanvas, Nat.reducePow, a, b]
  rw [show (4294967296 : Nat) = 2 ^ 32 from rfl] at *
  simp [small_int wide, small_int high]

theorem says_frames (any : Any) (s : State) {f : File} {data : Nat → Nat} (reads : Reads f data) (small : f.size ≤ 2 ^ 23) {control n : Nat}
    (inside : control + 12 ≤ f.size) (count : n = big32 f (control + 8)) (few : n < 2 ^ 30) : apngSaysFrames any s data control n ≠ 0 := by
  have a := number_same reads small (i := control + 8) (by omega)
  have e : (control + 8) % 2 ^ 32 = control + 8 := by omega
  simp only [apngSaysFrames, e, a, ← count]
  simp [show n < 1073741824 by omega]

theorem says_counts (any : Any) (s : State) {f : File} {data : Nat → Nat} (reads : Reads f data) {frame : Nat}
    (inside : frame + 38 ≤ f.size) (sides : big32 f (frame + 12) < 2 ^ 31 ∧ big32 f (frame + 16) < 2 ^ 31 ∧ big32 f (frame + 20) < 2 ^ 31 ∧ big32 f (frame + 24) < 2 ^ 31)
    {r : Frames.Followed.Rect} {gone : Int} (says : apngSaysCounts any s (behind data frame) r.x r.y r.w r.h gone ≠ 0) :
    r = rectOf ⟨big32 f (frame + 20), big32 f (frame + 24), big32 f (frame + 12), big32 f (frame + 16)⟩ ∧ (gone = 0 ↔ (f.get! (frame + 32)).toNat = 0) := by
  have four (k : Nat) (less : k + 4 ≤ 38) : ((((16777216 * behind data frame k) % 2 ^ 32 + (65536 * behind data frame (k + 1)) % 2 ^ 32) % 2 ^ 32 +
      (256 * behind data frame (k + 2)) % 2 ^ 32) % 2 ^ 32 + behind data frame (k + 3)) % 2 ^ 32 = big32 f (frame + k) := by
    have b (j : Nat) (less : j < 38) : behind data frame j = (f.get! (frame + j)).toNat := reads _ (by omega)
    have small (j : Nat) := (f.get! (frame + j)).toNat_lt
    rw [b k (by omega), b (k + 1) (by omega), b (k + 2) (by omega), b (k + 3) (by omega)]
    have := small k; have := small (k + 1); have := small (k + 2); have := small (k + 3)
    simp only [big32, Nat.add_assoc] at *
    omega
  have w := four 12 (by omega); have h := four 16 (by omega); have x := four 20 (by omega); have y := four 24 (by omega)
  simp only [Nat.reduceAdd] at w h x y
  have last : behind data frame 32 = (f.get! (frame + 32)).toNat := reads _ (by omega)
  simp only [apngSaysCounts, w, h, x, y, last, small_int sides.1, small_int sides.2.1, small_int sides.2.2.1, small_int sides.2.2.2] at says
  obtain ⟨x, y, w, h⟩ := r
  simp only [ne_eq, Int.natCast_eq_zero, Bool.toNat_eq_zero, Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq] at says
  obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, ends⟩ := says
  refine ⟨rfl, ?_⟩
  rw [Bool.eq_iff_iff] at ends
  simpa using ends

theorem counted : Counted := by
  intro f m data outW outH valid animated small reads sizes
  obtain ⟨cs, l, all, wide, high, header, actl, plays, control, moves⟩ := file_ok valid animated
  obtain ⟨eight, number, positive, count, each⟩ := animation_ok moves
  have ⟨w1, w2, h1, h2, _, _, _, _⟩ := sizes
  refine ⟨fun any s => ?_, fun any s now walked => ?_, fun n sum counts => ?_⟩
  · obtain ⟨c, _, one, more⟩ := head_of all
    have here := sees one
    have inside := here.inside
    obtain ⟨thirteen, w, h⟩ := header c (by rcases more with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;> rfl)
    rw [here.number (by omega)] at w h
    simp only [Nat.reduceAdd] at w h
    rw [w, h]
    exact says_canvas any s reads small (by omega) (by omega) (by omega)
  · obtain ⟨_, done, rest, -, split, last, frames, few, -, found⟩ := stands reads small all walked
    have most : (cs.filter isFrame).length = (done.filter isFrame).length + (rest.filter isFrame).length := by rw [split, List.filter_append, List.length_append]
    refine ⟨fun some' => ?_, by omega, fun ended => ?_⟩
    · obtain ⟨c, mem, is, here⟩ := found some'
      have inside := here.inside
      have same := control c (by rw [split]; simp [mem]) is
      have few' : m.steps.length < 2 ^ 30 := by
        have := List.length_filter_le isFrame cs
        have := chunks_few all
        omega
      exact says_frames any s reads small (by rw [← same] at eight; omega) (by rw [number, ← same, here.number (by rw [same]; omega)]) few'
    · have none' : rest.filter isFrame = [] := by
        rw [List.filter_eq_nil_iff]
        intro c mem
        rw [isFrame, last ended c mem]
        decide
      rw [none', List.length_nil] at most
      omega
  have full : m.steps ≠ [] := by
    intro none'
    rw [none'] at positive
    exact absurd positive (by decide)
  suffices n ≤ m.steps.length ∧ Frames.After m outW outH n sum from ⟨this.1, Frames.after_all full this.2⟩
  induction counts with
  | start => exact ⟨Nat.zero_le _, Frames.after_start m outW outH⟩
  | @frame n sum now any s r gone any2 s2 _ walked many says ih =>
    obtain ⟨c, get, here⟩ := (stands reads small all walked).frame many
    obtain ⟨step, _, _, get, ok⟩ := each n c get
    obtain ⟨size, place, ends, on⟩ := frame_ok ok
    have fits := here.inside
    rw [wide, high] at on
    rw [here.number (by omega), here.number (by omega), here.number (by omega), here.number (by omega)] at place
    rw [here.bytes 24 (by omega)] at ends
    have ⟨a1, a2, a3, a4⟩ := on
    rw [place] at a1 a2 a3 a4
    simp only [Nat.add_assoc, Nat.reduceAdd] at place ends a1 a2 a3 a4
    obtain ⟨same, gone'⟩ := says_counts any s reads (by omega) (by omega) says
    rw [← place] at same
    rw [same]
    exact ⟨(List.getElem?_eq_some_iff.mp get).1, Frames.after_next any2 s2 sizes ih.2 get on (gone'.trans ends.symm)⟩

/-- info: 'Kotsubu.Spec.Png.Moving.counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms counted

end Kotsubu.Spec.Png.Moving
