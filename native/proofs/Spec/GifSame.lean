import Spec.GifPlacesProof
import Spec.GifFollowed

/-! # The program in C that follows our GIF reader is the one in Lean

The proofs of the C code compare the reader with a program of their own (native/proofs/memory/gif.h).
GifFollowed.lean is a translation of it. Here, both walk through a file in the same way, and draw the
same. The C program only looks at the plays of an extension where it ends. -/

namespace Kotsubu.Spec.GifPlaces.Same

open Places (at0 at0_small)

/-- `data` has the bytes of the file. -/
def Reads (f : File) (data : Nat → Nat) : Prop := ∀ i, i < f.size → data i = at0 f i

def statusOf : Status → Int
  | .block => 0
  | .extension => 1
  | .image => 2
  | .ended => 3
  | .damaged => 4

def afterOf : After → Int
  | .keep => 1
  | .clear => 2
  | .restore => 3

def transparentOf : Option Nat → Int
  | none => -1
  | some i => i

structure SameControl (a : Followed.WalkControl) (b : Gif.Control) : Prop where
  transparent : a.transparent = transparentOf b.transparent
  after : a.after = afterOf b.after
  delay : a.delay = b.delay

structure SameImage (a : Followed.Image) (b : Found) : Prop where
  control : SameControl a.control b.control
  x : a.x = b.place.x
  y : a.y = b.place.y
  w : a.w = b.place.w
  h : a.h = b.place.h
  interlaced : a.interlaced = (b.interlaced.toNat : Int)
  table : a.table = b.table
  colors : a.colors = b.colors
  bits : a.bits = b.bits
  data : a.data = b.data

/-- What an extension says about the plays, if its label is at place i -/
def playsOf (f : File) (i : Nat) : Nat := if two f (i + 15) = 0 then 0 else two f (i + 15) + 1

/-- Both programs know the same. Before the first image, nobody knows anything about it. -/
structure Agree (f : File) (a : Followed.Walk) (b : Walk) : Prop where
  status : a.status = statusOf b.status
  «at» : a.«at» = b.«at»
  table : a.table = b.table
  colors : a.colors = b.colors
  control : SameControl a.control b.control
  image : b.image.data ≠ 0 → SameImage a.image b.image
  images : a.images = b.images
  plays : b.status ≠ .damaged → b.plays = if b.status = .extension ∧ saysPlays f (a.«from» + 1) then playsOf f (a.«from» + 1) else a.plays
  /-- The sub-blocks of an extension with plays: 11 bytes, then three, and then any others -/
  inside : b.status = .extension → a.«from» < f.size ∧ (saysPlays f (a.«from» + 1) → b.«at» = a.«from» + 2 ∨ b.«at» = a.«from» + 14 ∨ a.«from» + 18 ≤ b.«at»)

/-- The numbers are far from 2^32. -/
structure Small (f : File) (b : Walk) : Prop where
  file : f.size ≤ 2 ^ 30
  «at» : b.«at» ≤ f.size + 1024
  images : b.images ≤ b.«at»

theorem size_small (packed : Nat) : 2 ≤ tableSize packed ∧ tableSize packed ≤ 256 := by
  have : ∀ k, k < 8 → 2 ≤ 2 ^ (k + 1) ∧ 2 ^ (k + 1) ≤ 256 := by decide
  exact this _ (Nat.mod_lt _ (by omega))

theorem start_small (f : File) (file : f.size ≤ 2 ^ 30) : Small f (.start f) := by
  have := size_small (at0 f 10)
  by_cases own : at0 f 10 < 128
  · by_cases short : f.size < 13 <;> constructor <;> simp [Walk.start, own, short] <;> omega
  · by_cases short : f.size < 13 + 3 * tableSize (at0 f 10) <;> constructor <;> simp [Walk.start, own, short] <;> omega

theorem step_small {f : File} {b : Walk} (small : Small f b) : Small f (b.step f) := by
  obtain ⟨file, place, images⟩ := small
  have := at0_small f b.«at»
  have := size_small (at0 f (b.«at» + 9))
  by_cases over : b.status = .ended ∨ b.status = .damaged
  · constructor <;> simp [Walk.step, over] <;> omega
  by_cases out : f.size ≤ b.«at»
  · constructor <;> simp [Walk.step, over, out] <;> omega
  by_cases on : b.status = .block
  · by_cases h1 : at0 f b.«at» = 59
    · constructor <;> simp [Walk.step, on, out, h1] <;> omega
    by_cases h2 : at0 f b.«at» = 33
    · constructor <;> simp [Walk.step, on, out, h2] <;> omega
    by_cases h3 : at0 f b.«at» = 44
    · by_cases own : 128 ≤ at0 f (b.«at» + 9) <;> constructor <;> simp [Walk.step, on, out, h3, own] <;> omega
    · constructor <;> simp [Walk.step, on, out, h1, h2, h3] <;> omega
  · by_cases zero : at0 f b.«at» = 0
    · by_cases image : b.status = .image <;> constructor <;> simp [Walk.step, over, on, out, zero, image] <;> omega
    · constructor <;> simp [Walk.step, over, on, out, zero] <;> omega

/- ---- What the numbers of the C program are ---- -/

theorem read_eq {f : File} {data : Nat → Nat} (reads : Reads f data) (i : Nat) : (if i < f.size then data i else 0) = at0 f i := by
  split
  · next h => exact reads i h
  · next h => simp [at0, h]

theorem two_eq (f : File) (i : Nat) : (at0 f i + 256 * at0 f (i + 1) % 4294967296) % 4294967296 = two f i := by
  have := at0_small f i
  have := at0_small f (i + 1)
  unfold two; omega

theorem two_small (f : File) (i : Nat) : two f i < 65536 := by
  have := at0_small f i
  have := at0_small f (i + 1)
  unfold two; omega

theorem size_eq (packed : Nat) : 2 <<< (packed % 8) % 4294967296 = tableSize packed := by
  have : ∀ k, k < 8 → 2 <<< k % 4294967296 = 2 ^ (k + 1) := by decide
  exact this _ (Nat.mod_lt _ (by omega))

theorem small_mod (n : Nat) (h : n < 2147483648) : Int.bmod (n : Int) 4294967296 = n := by
  rw [Int.bmod_def]; omega

theorem usual_same : SameControl Followed.walkUsual {} := ⟨rfl, rfl, rfl⟩

theorem disposal_same (packed : Nat) :
    (if (packed : Int) / 4 % 8 = 2 then (2 : Int) else if (packed : Int) / 4 % 8 = 3 ∨ (packed : Int) / 4 % 8 = 4 then 3 else 1) = afterOf (Gif.disposal (packed / 4 % 8)) := by
  have all : ∀ k : Nat, k < 8 → (if (k : Int) = 2 then (2 : Int) else if (k : Int) = 3 ∨ (k : Int) = 4 then 3 else 1) = afterOf (Gif.disposal k) := by decide
  have same : (packed : Int) / 4 % 8 = ((packed / 4 % 8 : Nat) : Int) := by omega
  rw [same]
  exact all _ (Nat.mod_lt _ (by omega))

/- ---- What an `if` changes ----
Often, both states only differ in one field. -/

@[local simp] theorem if_seen_of_state (c : Prop) [Decidable c] (a b : Followed.State) : (if c then a else b).seen = if c then a.seen else b.seen := by split <;> rfl
@[local simp] theorem if_walk_of_state (c : Prop) [Decidable c] (a b : Followed.State) : (if c then a else b).walk = if c then a.walk else b.walk := by split <;> rfl
@[local simp] theorem if_status_of_walk (c : Prop) [Decidable c] (a b : Followed.Walk) : (if c then a else b).status = if c then a.status else b.status := by split <;> rfl
@[local simp] theorem if_at_of_walk (c : Prop) [Decidable c] (a b : Followed.Walk) : (if c then a else b).«at» = if c then a.«at» else b.«at» := by split <;> rfl
@[local simp] theorem if_from_of_walk (c : Prop) [Decidable c] (a b : Followed.Walk) : (if c then a else b).«from» = if c then a.«from» else b.«from» := by split <;> rfl
@[local simp] theorem if_table_of_walk (c : Prop) [Decidable c] (a b : Followed.Walk) : (if c then a else b).table = if c then a.table else b.table := by split <;> rfl
@[local simp] theorem if_colors_of_walk (c : Prop) [Decidable c] (a b : Followed.Walk) : (if c then a else b).colors = if c then a.colors else b.colors := by split <;> rfl
@[local simp] theorem if_control_of_walk (c : Prop) [Decidable c] (a b : Followed.Walk) : (if c then a else b).control = if c then a.control else b.control := by split <;> rfl
@[local simp] theorem if_image_of_walk (c : Prop) [Decidable c] (a b : Followed.Walk) : (if c then a else b).image = if c then a.image else b.image := by split <;> rfl
@[local simp] theorem if_images_of_walk (c : Prop) [Decidable c] (a b : Followed.Walk) : (if c then a else b).images = if c then a.images else b.images := by split <;> rfl
@[local simp] theorem if_plays_of_walk (c : Prop) [Decidable c] (a b : Followed.Walk) : (if c then a else b).plays = if c then a.plays else b.plays := by split <;> rfl
@[local simp] theorem if_scans_of_walk (c : Prop) [Decidable c] (a b : Followed.Walk) : (if c then a else b).scans = if c then a.scans else b.scans := by split <;> rfl
@[local simp] theorem if_data_of_walk (c : Prop) [Decidable c] (a b : Followed.Walk) : (if c then a else b).data = if c then a.data else b.data := by split <;> rfl
@[local simp] theorem if_size_of_walk (c : Prop) [Decidable c] (a b : Followed.Walk) : (if c then a else b).size = if c then a.size else b.size := by split <;> rfl
@[local simp] theorem if_transparent_of_control (c : Prop) [Decidable c] (a b : Followed.WalkControl) : (if c then a else b).transparent = if c then a.transparent else b.transparent := by split <;> rfl
@[local simp] theorem if_after_of_control (c : Prop) [Decidable c] (a b : Followed.WalkControl) : (if c then a else b).after = if c then a.after else b.after := by split <;> rfl
@[local simp] theorem if_delay_of_control (c : Prop) [Decidable c] (a b : Followed.WalkControl) : (if c then a else b).delay = if c then a.delay else b.delay := by split <;> rfl

/- ---- The first place ---- -/

theorem start_same (any : Followed.Any) (s : Followed.State) (f : File) (data : Nat → Nat) (reads : Reads f data) :
    Agree f (Followed.gifSaysStart any s data f.size).walk (.start f) := by
  have r := read_eq reads
  have size := size_small (at0 f 10)
  have table : (13 + 3 * tableSize (at0 f 10) % 4294967296) % 4294967296 = 13 + 3 * tableSize (at0 f 10) := by omega
  by_cases own : at0 f 10 < 128
  · by_cases short : f.size < 13
    all_goals
      constructor <;> simp [Followed.gifSaysStart, Walk.start, r, own, short, Nat.not_le.mpr own, statusOf, usual_same]
  · have own2 := Nat.not_lt.mp own
    by_cases short : f.size < 13 + 3 * tableSize (at0 f 10)
    all_goals
      constructor <;> simp [Followed.gifSaysStart, Walk.start, r, own, own2, short, size_eq, table, statusOf, usual_same]

/- ---- The plays ---- -/

theorem get_at (f : File) (k : Nat) (h : k < f.size) : (f.get! k).toNat = at0 f k := by
  simp [at0, h, ByteArray.get!, Array.getElem!_eq_getD, ByteArray.getElem_eq_getElem_data]

/-- Eleven characters at place i -/
theorem name_same (f : File) (i a b c d e g h j k l m : Nat) (room : i + 11 ≤ f.size) :
    hasAt f i [a, b, c, d, e, g, h, j, k, l, m] = true ↔
      at0 f i = a ∧ at0 f (i + 1) = b ∧ at0 f (i + 2) = c ∧ at0 f (i + 3) = d ∧ at0 f (i + 4) = e ∧ at0 f (i + 5) = g ∧ at0 f (i + 6) = h ∧
        at0 f (i + 7) = j ∧ at0 f (i + 8) = k ∧ at0 f (i + 9) = l ∧ at0 f (i + 10) = m := by
  have byte (n : Nat) (less : n < 11) : (f.get! (i + n)).toNat = at0 f (i + n) := get_at f _ (by omega)
  have first := byte 0 (by omega)
  simp only [Nat.add_zero] at first
  simp [hasAt, List.zipIdx, room, first, byte 1 (by omega), byte 2 (by omega), byte 3 (by omega), byte 4 (by omega), byte 5 (by omega), byte 6 (by omega), byte 7 (by omega),
    byte 8 (by omega), byte 9 (by omega), byte 10 (by omega), and_assoc]

theorem name_room {f : File} {i : Nat} {text : List Nat} (h : hasAt f i text = true) : i + text.length ≤ f.size := by
  simp only [hasAt, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem names : ascii "NETSCAPE2.0" = [78, 69, 84, 83, 67, 65, 80, 69, 50, 46, 48] ∧ ascii "ANIMEXTS1.0" = [65, 78, 73, 77, 69, 88, 84, 83, 49, 46, 48] := by decide

/-- What the C program sees of an extension: its label at place i of the file, and the rest behind that -/
structure Label (f : File) (i : Nat) (label : Nat → Nat) (rest : Nat) : Prop where
  total : i + rest = f.size
  same : ∀ k, k < rest → label k = at0 f (i + k)

theorem label_eq {f : File} {i : Nat} {label : Nat → Nat} {rest : Nat} (h : Label f i label rest) (k : Nat) : (if k < rest then label k else 0) = at0 f (i + k) := by
  have := h.total
  split
  · next less => exact h.same k less
  · next more => simp [at0]; omega

theorem plays_same (any : Followed.Any) (s : Followed.State) {f : File} {i : Nat} {label : Nat → Nat} {rest : Nat} (h : Label f i label rest) :
    (Followed.walkPlays any s label rest ≠ 0) ↔ saysPlays f i = true := by
  have r := label_eq h
  have total := h.total
  by_cases room : 13 ≤ rest
  · have q (k : Nat) (less : k ≤ 12) : label k = at0 f (i + k) := h.same _ (by omega)
    simp only [Followed.walkPlays, saysPlays, names, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, name_same f (i + 2) _ _ _ _ _ _ _ _ _ _ _ (by omega)]
    simp [r, room, q, Nat.add_assoc]
    grind
  · constructor
    · intro h
      simp [Followed.walkPlays, room] at h
    · intro h
      simp only [saysPlays, names, Bool.and_eq_true, Bool.or_eq_true] at h
      rcases h.1.1.2 with h | h <;> have := name_room h <;> simp at this <;> omega

/- ---- One step ---- -/

/-- A step for a sub-block -/
def partStep (any : Followed.Any) (s : Followed.State) (data : Nat → Nat) (size : Nat) : Followed.State :=
  if s.walk.status = 4 then s
  else if size ≤ s.walk.«at» ∨ data s.walk.«at» ≠ 0 then Followed.gifSaysMore any s data size
  else Followed.gifSaysLast any s (fun k => data (s.walk.«from» + 1 + k)) (size - (s.walk.«from» + 1))

theorem part_same (any : Followed.Any) (s : Followed.State) (f : File) (data : Nat → Nat) (reads : Reads f data) (b : Walk) (small : Small f b)
    (same : Agree f s.walk b) (part : b.status = .extension ∨ b.status = .image) :
    Agree f (partStep any s data f.size).walk (b.step f) := by
  obtain ⟨file, place, images⟩ := small
  have r := read_eq reads
  have byte := at0_small f b.«at»
  have i1 : (b.«at» + 1) % 4294967296 = b.«at» + 1 := by omega
  have i2 : (b.«at» + 1 + at0 f b.«at») % 4294967296 = b.«at» + 1 + at0 f b.«at» := by omega
  have i3 : (b.images + 1) % 4294967296 = b.images + 1 := by omega
  have i4 : b.images % 4294967296 = b.images := by omega
  by_cases out : f.size ≤ b.«at»
  · -- The file is too short.
    rcases part with on | on <;> have now := same.status <;> rw [on] at now
    all_goals
      have c : (partStep any s data f.size).walk = { s.walk with status := 4 } := by simp [partStep, Followed.gifSaysMore, Followed.gifSaysLast, now, statusOf, same.«at», out]
      have l : b.step f = { b with status := .damaged } := by simp [Walk.step, on, out]
      rw [c, l]
      exact { same with status := rfl, plays := by simp, inside := by simp }
  have here := reads b.«at» (by omega)
  by_cases more : at0 f b.«at» = 0
  · rcases part with on | on <;> have now := same.status <;> rw [on] at now
    · -- The end of an extension
      have p := same.plays (by simp [on])
      have l : b.step f = { b with status := .block, «at» := b.«at» + 1 } := by simp [Walk.step, on, out, more]
      obtain ⟨less, now2⟩ := same.inside on
      have label : Label f (s.walk.«from» + 1) (fun k => data (s.walk.«from» + 1 + k)) (f.size - (s.walk.«from» + 1)) := ⟨by omega, fun k less => reads _ (by omega)⟩
      have r := label_eq label
      by_cases plays : saysPlays f (s.walk.«from» + 1) = true
      · have now2 := now2 plays
        have found := (plays_same any s label).mpr plays
        have far : s.walk.«from» + 18 ≤ b.«at» := by
          simp only [saysPlays, Bool.and_eq_true, decide_eq_true_eq] at plays
          obtain ⟨⟨⟨⟨_, eleven⟩, _⟩, three⟩, _⟩ := plays
          rcases now2 with now2 | now2 | now2
          · rw [now2, show s.walk.«from» + 2 = s.walk.«from» + 1 + 1 by omega, eleven] at more; omega
          · rw [now2, show s.walk.«from» + 14 = s.walk.«from» + 1 + 13 by omega, three] at more; omega
          · exact now2
        have k5 : ¬f.size - (s.walk.«from» + 1) < 17 := by omega
        have k6 := two_small f (s.walk.«from» + 16)
        have k7 : (two f (s.walk.«from» + 16) + 1) % 4294967296 = two f (s.walk.«from» + 16) + 1 := by omega
        have r15 := r 15
        have r16 := r 16
        have t16 := two_eq f (s.walk.«from» + 16)
        simp only [Nat.add_assoc, Nat.reduceAdd] at t16 r15 r16 found
        have c : (partStep any s data f.size).walk = { s.walk with status := 0, «at» := b.«at» + 1, plays := playsOf f (s.walk.«from» + 1) } := by
          by_cases ever : two f (s.walk.«from» + 16) = 0 <;>
            simp [partStep, Followed.gifSaysMore, Followed.gifSaysLast, now, statusOf, same.«at», same.images, out, here, more, i1, i4, k5, k7, found, r15, r16, t16, playsOf, ever, Nat.add_assoc]
        rw [c, l]
        exact { same with status := rfl, «at» := rfl, plays := by simpa [on, plays] using p, inside := by simp }
      · have found : Followed.walkPlays any s (fun k => data (s.walk.«from» + 1 + k)) (f.size - (s.walk.«from» + 1)) = 0 := by
          have := mt (plays_same any s label).mp plays
          simpa using this
        simp only [Nat.add_assoc] at found
        have c : (partStep any s data f.size).walk = { s.walk with status := 0, «at» := b.«at» + 1 } := by
          simp [partStep, Followed.gifSaysMore, Followed.gifSaysLast, now, statusOf, same.«at», same.images, out, here, more, i1, i4, found, Nat.add_assoc]
        rw [c, l]
        exact { same with status := rfl, «at» := rfl, plays := by simpa [on, plays] using p, inside := by simp }
    · -- The end of an image
      have c : (partStep any s data f.size).walk = { s.walk with status := 0, «at» := b.«at» + 1, images := b.images + 1 } := by
        simp [partStep, Followed.gifSaysMore, Followed.gifSaysLast, now, statusOf, same.«at», same.images, out, here, more, i1, i3]
      have l : b.step f = { b with status := .block, «at» := b.«at» + 1, images := b.images + 1 } := by simp [Walk.step, on, out, more]
      have p := same.plays (by simp [on])
      rw [c, l]
      exact { same with status := rfl, «at» := rfl, images := rfl, plays := by simpa [on] using p, inside := by simp }
  · -- Another sub-block
    have c : (partStep any s data f.size).walk = { s.walk with «at» := b.«at» + 1 + at0 f b.«at» } := by
      rcases part with on | on <;> have now := same.status <;> rw [on] at now
      all_goals simp [partStep, Followed.gifSaysMore, Followed.gifSaysLast, now, statusOf, same.«at», out, here, more, i1, i2]
    have l : b.step f = { b with «at» := b.«at» + 1 + at0 f b.«at» } := by
      rcases part with on | on <;> simp [Walk.step, on, out, more]
    rw [c, l]
    refine { same with «at» := rfl, inside := ?_ }
    intro on
    obtain ⟨less, now⟩ := same.inside on
    refine ⟨less, fun plays => ?_⟩
    have now := now plays
    simp only [saysPlays, Bool.and_eq_true, decide_eq_true_eq] at plays
    obtain ⟨⟨⟨⟨_, eleven⟩, _⟩, three⟩, _⟩ := plays
    dsimp only
    rcases now with now | now | now
    · rw [now] at more ⊢; rw [show s.walk.«from» + 2 = s.walk.«from» + 1 + 1 by omega, eleven]; omega
    · rw [now] at more ⊢; rw [show s.walk.«from» + 14 = s.walk.«from» + 1 + 13 by omega, three]; omega
    · omega

/-- A step for whatever comes next. The reader knows that, and asks for one kind of a step: see `block_step` and the others.
    native/test/readers/gif.c has the same. -/
def oneStep (any : Followed.Any) (s : Followed.State) (data : Nat → Nat) (size : Nat) : Followed.State :=
  if s.walk.status = 0 then Followed.gifSaysBlock any s data size
  else if s.walk.status = 3 then s
  else partStep any s data size

theorem step_same (any : Followed.Any) (s : Followed.State) (f : File) (data : Nat → Nat) (reads : Reads f data) (b : Walk) (small : Small f b) (same : Agree f s.walk b) :
    Agree f (oneStep any s data f.size).walk (b.step f) := by
  have r := read_eq reads
  have ⟨file, place, images⟩ := small
  have now := same.status
  by_cases part : b.status = .extension ∨ b.status = .image
  · have : oneStep any s data f.size = partStep any s data f.size := by
      rcases part with on | on <;> rw [on] at now <;> simp [oneStep, now, statusOf]
    rw [this]
    exact part_same any s f data reads b small same part
  by_cases over : b.status = .ended ∨ b.status = .damaged
  · have c : (oneStep any s data f.size).walk = s.walk := by
      rcases over with on | on <;> rw [on] at now <;> simp [oneStep, partStep, now, statusOf]
    have l : b.step f = b := by simp [Walk.step, over]
    rw [c, l]; exact same
  have on : b.status = .block := by
    cases h : b.status <;> simp_all
  rw [on] at now
  by_cases out : f.size ≤ b.«at»
  · have c : (oneStep any s data f.size).walk = { s.walk with status := 4 } := by simp [oneStep, Followed.gifSaysBlock, now, statusOf, same.«at», out]
    have l : b.step f = { b with status := .damaged } := by simp [Walk.step, on, out]
    rw [c, l]
    exact { same with status := rfl, plays := by simp, inside := by simp }
  have here := reads b.«at» (by omega)
  have plays := same.plays (by simp [on])
  simp only [on, reduceCtorEq, false_and, ite_false] at plays
  have e (k : Nat) (less : k ≤ 1000) : (b.«at» + k) % 4294967296 = b.«at» + k := by omega
  by_cases trailer : at0 f b.«at» = 59
  · have c : (oneStep any s data f.size).walk = { s.walk with status := 3 } := by simp [oneStep, Followed.gifSaysBlock, now, statusOf, same.«at», out, here, trailer]
    have l : b.step f = { b with status := .ended } := by simp [Walk.step, on, out, trailer]
    rw [c, l]
    exact { same with status := rfl, plays := by simpa using plays, inside := by simp }
  by_cases extension : at0 f b.«at» = 33
  · have t4 := two_eq f (b.«at» + 4)
    simp only [Nat.add_assoc, Nat.reduceAdd] at t4
    have m1 := small_mod (at0 f (b.«at» + 6)) (by have := at0_small f (b.«at» + 6); omega)
    have m2 : ((at0 f (b.«at» + 3) : Int) / 4 % 8).bmod 4294967296 = (at0 f (b.«at» + 3) : Int) / 4 % 8 := by
      have same : (at0 f (b.«at» + 3) : Int) / 4 % 8 = ((at0 f (b.«at» + 3) / 4 % 8 : Nat) : Int) := by omega
      rw [same]; exact small_mod _ (by omega)
    have m3 := disposal_same (at0 f (b.«at» + 3))
    have bit : at0 f (b.«at» + 3) % 2 = 1 ∨ at0 f (b.«at» + 3) % 2 = 0 := by omega
    have e2 := e 2 (by omega)
    have e1 := e 1 (by omega)
    have e3 := e 3 (by omega)
    have e4 := e 4 (by omega)
    have e5 := e 5 (by omega)
    have e6 := e 6 (by omega)
    constructor
    case status => simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, extension]
    case «at» => simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, extension, e2]
    case table => simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, extension, same.table]
    case colors => simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, extension, same.colors]
    case images => simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, extension, same.images]
    case image => simpa [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, extension] using same.image
    case plays =>
      intro _
      simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, extension, playsOf, plays]
    case inside =>
      intro _
      simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, extension]
      omega
    case control =>
      by_cases l1 : at0 f (b.«at» + 1) = 249
      · constructor
        case transparent =>
          rcases bit with bit | bit <;>
            simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, extension, e1, e3, e6, r, l1, m1, bit, transparentOf]
        case after => simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, extension, e1, e3, r, l1, m2, m3]
        case delay => simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, extension, e1, e4, e5, r, l1, t4]
      · by_cases l2 : at0 f (b.«at» + 1) < 128
        · simpa [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, extension, e1, r, l1, l2] using usual_same
        · simpa [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, extension, e1, r, l1, l2] using same.control
  by_cases image : at0 f b.«at» = 44
  · have size := size_small (at0 f (b.«at» + 9))
    have more : (3 * tableSize (at0 f (b.«at» + 9))) % 4294967296 = 3 * tableSize (at0 f (b.«at» + 9)) := by omega
    have behind : (b.«at» + 10 + 3 * tableSize (at0 f (b.«at» + 9))) % 4294967296 = b.«at» + 10 + 3 * tableSize (at0 f (b.«at» + 9)) := by omega
    have last : (b.«at» + 10 + 3 * tableSize (at0 f (b.«at» + 9)) + 1) % 4294967296 = b.«at» + 10 + 3 * tableSize (at0 f (b.«at» + 9)) + 1 := by omega
    have m1 := small_mod (at0 f (b.«at» + 9) / 64 % 2) (by omega)
    have t1 := two_eq f (b.«at» + 1)
    have t3 := two_eq f (b.«at» + 3)
    have t5 := two_eq f (b.«at» + 5)
    have t7 := two_eq f (b.«at» + 7)
    simp only [Nat.add_assoc, Nat.reduceAdd] at t1 t3 t5 t7 behind last
    have bit : at0 f (b.«at» + 9) / 64 % 2 = 1 ∨ at0 f (b.«at» + 9) / 64 % 2 = 0 := by omega
    by_cases own : 128 ≤ at0 f (b.«at» + 9)
    all_goals
      constructor
      case status => simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, image]
      case «at» => simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, image, e, r, own, size_eq, more, behind, last, Nat.add_assoc]
      case table => simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, image, same.table]
      case colors => simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, image, same.colors]
      case control => simpa [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, image] using usual_same
      case images => simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, image, same.images]
      case plays => simpa [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, image] using plays
      case inside => simp [Walk.step, on, out, image]
      case image =>
        intro _
        constructor
        case control => simpa [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, image] using same.control
        case interlaced =>
          rcases bit with bit | bit <;> simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, image, e, r, bit, m1]
        all_goals simp [oneStep, Followed.gifSaysBlock, Walk.step, on, now, statusOf, same.«at», out, here, image, e, r, own, size_eq, more, behind, last, t1, t3, t5, t7,
          same.table, same.colors, Nat.add_assoc]
  · have c : (oneStep any s data f.size).walk = { s.walk with status := 4 } := by
      have n1 : ¬(at0 f b.«at» : Int) = 59 := by omega
      have n2 : ¬(at0 f b.«at» : Int) = 33 := by omega
      have n3 : ¬(at0 f b.«at» : Int) = 44 := by omega
      simp [oneStep, Followed.gifSaysBlock, now, statusOf, same.«at», out, here, n1, n2, n3]
    have l : b.step f = { b with status := .damaged } := by simp [Walk.step, on, out, trailer, extension, image]
    rw [c, l]
    exact { same with status := rfl, plays := by simp, inside := by simp }

/-- A scan begins like the reader, if the color table is there. -/
theorem scan_same (any : Followed.Any) (s : Followed.State) (data : Nat → Nat) (size : Nat) (there : (Followed.walkBegin any s data size).walk.status ≠ 4) :
    (Followed.walkScan any s data size).walk = { (Followed.walkBegin any s data size).walk with scans := 1 } := by
  have : (Followed.walkBegin any s data size).walk.status = 0 := by
    revert there
    simp [Followed.walkBegin, Followed.walkFile, Followed.gifSaysStart]
  simp only [Followed.walkScan]
  rw [← this]

/-- After so many steps of the C program -/
def follow (any : Followed.Any) (s : Followed.State) (data : Nat → Nat) (size : Nat) : Nat → Followed.State
  | 0 => Followed.walkBegin any s data size
  | n + 1 => oneStep any (follow any s data size n) data size

theorem walk_small (f : File) (file : f.size ≤ 2 ^ 30) : ∀ n, Small f (walk f n)
  | 0 => start_small f file
  | n + 1 => step_small (walk_small f file n)

/-- Whatever was in memory before, the C program goes through the file like the one that the claims in GifPlaces.lean are about. -/
theorem walk_same (any : Followed.Any) (s : Followed.State) (f : File) (data : Nat → Nat) (file : f.size ≤ 2 ^ 30) (reads : Reads f data) :
    ∀ n, Agree f (follow any s data f.size n).walk (walk f n)
  | 0 => by
    have same := start_same any s f data reads
    exact { same with }
  | n + 1 => step_same any _ f data reads _ (walk_small f file n) (walk_same any s f data file reads n)

/- ---- The steps that the reader asks for ----
The proofs of the C code show what these need: they are assertions there. -/

theorem block_step (any : Followed.Any) (s : Followed.State) (data : Nat → Nat) (size : Nat) (next : s.walk.status = 0 ∨ s.walk.status = 4) :
    Followed.walkBlock any s data size = oneStep any s data size := by
  rcases next with next | next <;> simp [Followed.walkBlock, oneStep, partStep, next]

theorem part_step (any : Followed.Any) (s : Followed.State) (data : Nat → Nat) (size : Nat) (next : s.walk.status = 1 ∨ s.walk.status = 2 ∨ s.walk.status = 4)
    (bytes : size ≤ s.walk.«at» ∨ data s.walk.«at» ≠ 0) : Followed.walkPart any s data size = oneStep any s data size := by
  rcases next with next | next | next <;> rcases bytes with bytes | bytes <;> simp [Followed.walkPart, oneStep, partStep, next, bytes]

/-- The same but for the plays. The reader of the frames doesn't look at them. -/
def But (a b : Followed.Walk) : Prop := ∃ plays, a = { b with plays }

theorem end_step (any : Followed.Any) (s : Followed.State) (data : Nat → Nat) (size : Nat) (next : s.walk.status = 1 ∨ s.walk.status = 2 ∨ s.walk.status = 4)
    (valid : (oneStep any s data size).walk.status ≠ 4) : But (Followed.walkEnd any s data size).walk (oneStep any s data size).walk := by
  refine ⟨s.walk.plays, ?_⟩
  revert valid
  have none : Followed.walkPlays any s data 0 = 0 := by simp [Followed.walkPlays]
  by_cases more : size ≤ s.walk.«at» ∨ data s.walk.«at» ≠ 0
  · rcases next with next | next | next <;> simp [Followed.walkEnd, oneStep, partStep, Followed.gifSaysMore, next, more] <;> split <;> simp
  · rcases next with next | next | next
    · simp only [not_or, ne_eq, Classical.not_not] at more
      by_cases plays : Followed.walkPlays any s (fun k => data (s.walk.«from» + 1 + k)) (size - (s.walk.«from» + 1)) = 0
      · simp [Followed.walkEnd, oneStep, partStep, Followed.gifSaysLast, next, more, none] at plays ⊢
        simp [plays]
      · simp [Followed.walkEnd, oneStep, partStep, Followed.gifSaysLast, next, more, none] at plays ⊢
        simp [plays]
        exact fun h => ⟨h, fun l => absurd l (by omega), fun l => absurd l (by omega)⟩
    · simp [Followed.walkEnd, oneStep, partStep, Followed.gifSaysLast, next, more]
    · simp [Followed.walkEnd, oneStep, partStep, Followed.gifSaysLast, next, more]

/-- The other steps don't look at the plays, either. -/
theorem block_but (any : Followed.Any) (r s : Followed.State) (data : Nat → Nat) (size : Nat) (same : But r.walk s.walk) :
    But (Followed.walkBlock any r data size).walk (Followed.walkBlock any s data size).walk := by
  obtain ⟨plays, same⟩ := same
  refine ⟨plays, ?_⟩
  obtain ⟨seen, a⟩ := r
  obtain ⟨other, b⟩ := s
  simp only at same
  subst same
  by_cases on : b.status = 0
  · by_cases out : size ≤ b.«at»
    · simp [Followed.walkBlock, Followed.gifSaysBlock, on, out]
    by_cases trailer : data b.«at» = 59
    · simp [Followed.walkBlock, Followed.gifSaysBlock, on, out, trailer]
    by_cases extension : data b.«at» = 33
    · by_cases l1 : (if (b.«at» + 1) % 4294967296 < size then data ((b.«at» + 1) % 4294967296) else 0) = 249
      · simp [Followed.walkBlock, Followed.gifSaysBlock, on, out, extension, l1]
      by_cases l2 : (if (b.«at» + 1) % 4294967296 < size then data ((b.«at» + 1) % 4294967296) else 0) < 128 <;>
        simp [Followed.walkBlock, Followed.gifSaysBlock, on, out, extension, l1, l2]
    by_cases image : data b.«at» = 44
    · simp [Followed.walkBlock, Followed.gifSaysBlock, on, out, image]
    · have n1 : ¬(data b.«at» : Int) = 59 := by omega
      have n2 : ¬(data b.«at» : Int) = 33 := by omega
      have n3 : ¬(data b.«at» : Int) = 44 := by omega
      simp [Followed.walkBlock, Followed.gifSaysBlock, on, out, n1, n2, n3]
  · simp [Followed.walkBlock, on]

theorem part_but (any : Followed.Any) (r s : Followed.State) (data : Nat → Nat) (size : Nat) (same : But r.walk s.walk) :
    But (Followed.walkPart any r data size).walk (Followed.walkPart any s data size).walk := by
  obtain ⟨plays, same⟩ := same
  refine ⟨plays, ?_⟩
  simp only [Followed.walkPart, Followed.gifSaysMore, same]
  repeat' split
  all_goals first | rfl | exact same

theorem end_image_step (any : Followed.Any) (s : Followed.State) (data : Nat → Nat) (size : Nat) (next : s.walk.status = 2 ∨ s.walk.status = 4)
    (last : s.walk.«at» < size ∧ data s.walk.«at» = 0) : Followed.walkEndImage any s data size = oneStep any s data size := by
  have : ¬size ≤ s.walk.«at» := by omega
  rcases next with next | next <;> simp [Followed.walkEndImage, oneStep, partStep, Followed.gifSaysLast, next, last.2, this]

theorem end_extension_step (any : Followed.Any) (s : Followed.State) (data : Nat → Nat) (size : Nat) (next : s.walk.status = 1 ∨ s.walk.status = 4)
    (last : s.walk.«at» < size ∧ data s.walk.«at» = 0) (small : size < 4294967296) (inside : s.walk.«from» < size) : Followed.walkEndExtension any s (fun k => data (s.walk.«from» + 1 + k)) size = oneStep any s data size := by
  have : ¬size ≤ s.walk.«at» := by omega
  have rest : ((size + (4294967296 - s.walk.«from»)) % 4294967296 + 4294967295) % 4294967296 = size - (s.walk.«from» + 1) := by omega
  rcases next with next | next <;> simp [Followed.walkEndExtension, oneStep, partStep, next, last.2, this, rest]

/- ---- A pixel ---- -/


theorem transparent_same (v : Nat) (o : Option Nat) : (v : Int) = transparentOf o ↔ o = some v := by
  cases o <;> simp [transparentOf] <;> omega

theorem has_same (any : Followed.Any) (s : Followed.State) (image : Found) (same : SameImage s.walk.image image) (x y : Nat)
    (small : image.place.x < 65536 ∧ image.place.y < 65536 ∧ image.place.w < 65536 ∧ image.place.h < 65536) :
    Followed.walkHas any s x y = ((image.place.has x y).toNat : Int) := by
  have e1 : (image.place.x + image.place.w) % 4294967296 = image.place.x + image.place.w := by omega
  have e2 : (image.place.y + image.place.h) % 4294967296 = image.place.y + image.place.h := by omega
  have := has_iff image.place x y
  cases h : image.place.has x y
  · simp only [h, Bool.false_eq_true, false_iff] at this
    simp [Followed.walkHas, same.x, same.y, same.w, same.h, e1, e2]
    omega
  · simp only [h, true_iff] at this
    simp [Followed.walkHas, same.x, same.y, same.w, same.h, e1, e2, this]

/-- The numbers of an image, and that its pixels fit in 2^26 -/
structure Fits (f : File) (image : Found) : Prop where
  place : image.place.x < 65536 ∧ image.place.y < 65536 ∧ image.place.w < 65536 ∧ image.place.h < 65536
  pixels : image.place.h * image.place.w ≤ 2 ^ 26
  table : image.table ≤ 2 ^ 30

/-- The parts of what `seen_index()` does, with names -/
def rawRow (im : Followed.Image) (v : Nat) : Nat := ((if (!(im.interlaced != 0)) then v else ((if ((v % 8) == 0) then (v / 8) else ((if ((v % 8) == 4) then (((((im.h + 7) % 2 ^ 32) / 8) + (v / 8)) % 2 ^ 32) else ((if ((v % 4) == 2) then (((((((im.h + 7) % 2 ^ 32) / 8) + (((im.h + 3) % 2 ^ 32) / 8)) % 2 ^ 32) + (v / 4)) % 2 ^ 32) else (((((((((im.h + 7) % 2 ^ 32) / 8) + (((im.h + 3) % 2 ^ 32) / 8)) % 2 ^ 32) + (((im.h + 1) % 2 ^ 32) / 4)) % 2 ^ 32) + (v / 2)) % 2 ^ 32)) : Nat)) : Nat)) : Nat)) : Nat)

def rawFrom (im : Followed.Image) (v u : Nat) : Nat := (((288 + ((rawRow im v * im.w) % 2 ^ 32)) % 2 ^ 32) + u) % 2 ^ 32

def rawMixed (data : Nat → Nat) (size : Nat) (rgba : Int) (i : Nat) : Nat := ((((4278190080 + ((256 * ((if (decide (((i + 1) % 2 ^ 32) < size)) then (data ((i + 1) % 2 ^ 32)) else 0) : Nat)) % 2 ^ 32)) % 2 ^ 32) + ((if (rgba != 0) then ((((if (decide (i < size)) then (data i) else 0) : Nat) + ((65536 * ((if (decide (((i + 2) % 2 ^ 32) < size)) then (data ((i + 2) % 2 ^ 32)) else 0) : Nat)) % 2 ^ 32)) % 2 ^ 32) else ((((65536 * ((if (decide (i < size)) then (data i) else 0) : Nat)) % 2 ^ 32) + ((if (decide (((i + 2) % 2 ^ 32) < size)) then (data ((i + 2) % 2 ^ 32)) else 0) : Nat)) % 2 ^ 32)) : Nat)) % 2 ^ 32)

def rawColor (im : Followed.Image) (data : Nat → Nat) (size : Nat) (rgba e : Int) : Nat := ((if (e == im.control.transparent) then 0 else ((if (decide (im.colors ≤ (e % 2 ^ 32).toNat)) then 0 else ((if (im.table != 0) then rawMixed data size rgba ((im.table + ((3 * (e % 2 ^ 32).toNat) % 2 ^ 32)) % 2 ^ 32) else ((if (e != 0) then 4294967295 else 4278190080) : Nat)) : Nat)) : Nat)) : Nat)

theorem row_same (im : Followed.Image) (image : Found) (same : SameImage im image) (v u : Nat) (inside : v < image.place.h) (column : u < image.place.w)
    (small : image.place.h < 65536) (pixels : image.place.h * image.place.w ≤ 2 ^ 26) :
    rawFrom im v u = Places.front + dataRow v image.place.h image.interlaced * image.place.w + u := by
  have row : rawRow im v = dataRow v image.place.h image.interlaced := by
    unfold rawRow dataRow
    rw [same.interlaced, same.h]
    cases image.interlaced
    · simp
    · simp only [Bool.toNat_true, beq_iff_eq]
      by_cases c1 : v % 8 = 0
      · simp [c1]
      by_cases c2 : v % 8 = 4
      · simp [c2]; omega
      by_cases c3 : v % 4 = 2
      · simp [c1, c2, c3]; omega
      · simp [c1, c2, c3]; omega
  have less := dataRow_less image.interlaced inside
  unfold rawFrom
  rw [row, same.w]
  have : (dataRow v image.place.h image.interlaced + 1) * image.place.w ≤ image.place.h * image.place.w := Nat.mul_le_mul_right _ less
  rw [Nat.add_mul, Nat.one_mul] at this
  generalize dataRow v image.place.h image.interlaced * image.place.w = k at this ⊢
  unfold Places.front
  omega

/-- The same color for a canvas that has red first -/
def redFirst (c : Nat) : Nat := if c = 0 then 0 else 0xff000000 + 65536 * (c % 256) + 256 * (c / 256 % 256) + c / 65536 % 256

/-- A color, as it is on a canvas of this kind -/
def order (rgba : Int) (c : Nat) : Nat := if rgba = 0 then c else redFirst c

theorem order_zero (rgba : Int) (c : Nat) : order rgba c = 0 ↔ c = 0 := by
  unfold order redFirst
  repeat' split
  all_goals omega

@[simp] theorem order_none (rgba : Int) : order rgba 0 = 0 := (order_zero rgba 0).mpr rfl

theorem mixed_same (f : File) (data : Nat → Nat) (reads : Reads f data) (file : f.size ≤ 2 ^ 30) (rgba : Int) (i : Nat) (small : i ≤ 2 ^ 30 + 2 ^ 10) :
    rawMixed data f.size rgba i = order rgba (0xff000000 + 65536 * at0 f i + 256 * at0 f (i + 1) + at0 f (i + 2)) := by
  have r := read_eq reads
  have e1 : (i + 1) % 2 ^ 32 = i + 1 := by omega
  have e2 : (i + 2) % 2 ^ 32 = i + 2 := by omega
  have := at0_small f i
  have := at0_small f (i + 1)
  have := at0_small f (i + 2)
  unfold rawMixed order redFirst
  simp only [e1, e2, r, decide_eq_true_eq]
  by_cases kind : rgba = 0
  · simp only [kind, bne_self_eq_false, Bool.false_eq_true, if_false, if_true]; omega
  · have : (rgba != 0) = true := by simp [kind]
    simp only [this, kind, if_true, if_false]
    generalize at0 f i = a, at0 f (i + 1) = b, at0 f (i + 2) = c at *
    rw [if_neg (by omega)]
    have c1 : (4278190080 + 65536 * a + 256 * b + c) % 256 = c := by omega
    have c2 : (4278190080 + 65536 * a + 256 * b + c) / 256 % 256 = b := by omega
    have c3 : (4278190080 + 65536 * a + 256 * b + c) / 65536 % 256 = a := by omega
    rw [c1, c2, c3]
    omega

theorem color_same (im : Followed.Image) (image : Found) (same : SameImage im image) (f : File) (data : Nat → Nat) (reads : Reads f data) (file : f.size ≤ 2 ^ 30)
    (rgba : Int) (e : Nat) (byte : e < 256) (table : image.table ≤ 2 ^ 30) : rawColor im data f.size rgba e = order rgba (image.color f e) := by
  have entry : ((e : Int) % 2 ^ 32).toNat = e := by omega
  have t2 : (image.table + 3 * e % 2 ^ 32) % 2 ^ 32 = image.table + 3 * e := by omega
  unfold rawColor Found.color
  rw [same.control.transparent, same.colors, same.table, entry, t2, mixed_same f data reads file rgba _ (by omega)]
  by_cases c1 : image.control.transparent = some e
  · have : ((e : Int) == transparentOf image.control.transparent) = true := by simp [c1, transparentOf]
    rw [if_pos this, if_pos (Or.inl c1), order_none]
  have : ((e : Int) == transparentOf image.control.transparent) = false := by
    rw [beq_eq_false_iff_ne]; exact fun h => c1 ((transparent_same e _).mp h)
  rw [if_neg (by simp [this])]
  by_cases c2 : image.colors ≤ e
  · rw [if_pos (by simp [c2]), if_pos (Or.inr c2), order_none]
  rw [if_neg (by simp [c2]), if_neg (show ¬(image.control.transparent = some e ∨ image.colors ≤ e) from fun h => h.elim c1 c2)]
  by_cases c3 : image.table = 0
  · by_cases c4 : e = 0
    · simp [c3, c4, order, redFirst]
    · simp [c3, c4, order, redFirst]
  · simp [c3]

theorem either {α : Type} (c : Prop) [Decidable c] (a b : α) (p : α → Prop) (first : p a) (second : p b) : p (if c then a else b) := by split <;> assumption

/-- What `seen_index()` leaves -/
theorem index_same (any : Followed.Any) (s : Followed.State) (data indices : Nat → Nat) (size : Nat) (rgba : Int) (valid : s.walk.status ≠ 4)
    (has : ∀ u : Followed.State, u.walk.image = s.walk.image → Followed.walkHas any u (any.column % 2 ^ 32).toNat (any.row % 2 ^ 32).toNat = 1) :
    let t := Followed.seenIndex any s indices data size rgba
    let im := s.walk.image
    t.seen.color = rawColor im data size rgba (indices (rawFrom im (((any.row % 2 ^ 32).toNat + (2 ^ 32 - im.y)) % 2 ^ 32) (((any.column % 2 ^ 32).toNat + (2 ^ 32 - im.x)) % 2 ^ 32)) : Nat) ∧
      t.walk.image = s.walk.image ∧ t.seen.below = s.seen.below := by
  have ended : (s.walk.status == 4) = false := by simp [valid]
  dsimp only [Followed.seenIndex]
  rw [if_neg (by simp [ended]), if_neg (by rw [has] <;> first | decide | rfl)]
  exact either _ _ _ (fun t : Followed.State => t.seen.color = _ ∧ t.walk.image = s.walk.image ∧ t.seen.below = s.seen.below) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩

/-- The reader has the indices of an image and draws it. This changes what the C program knows about any pixel like `Pixel.draw`. -/
theorem draw_same (any : Followed.Any) (s : Followed.State) (f : File) (data indices : Nat → Nat) (reads : Reads f data) (file : f.size ≤ 2 ^ 30) (bytes : ∀ i, indices i < 256)
    (image : Found) (same : SameImage s.walk.image image) (fits : Fits f image) (x y : Nat) (column : any.column = x) (row : any.row = y) (screen : x < 65536 ∧ y < 65536)
    (valid : s.walk.status ≠ 4) (rgba : Int) (pixel : Pixel) (below : s.seen.below = order rgba pixel.below) :
    let t := Followed.seenImage any (Followed.seenIndex any s indices data f.size rgba)
    t.seen.shown = order rgba (pixel.draw f image indices x y).shown ∧ t.seen.below = order rgba (pixel.draw f image indices x y).below := by
  have cx : (any.column % 2 ^ 32).toNat = x := by omega
  have cy : (any.row % 2 ^ 32).toNat = y := by omega
  have cx2 : (any.column % 4294967296).toNat = x := cx
  have cy2 : (any.row % 4294967296).toNat = y := cy
  have has (u : Followed.State) (e : u.walk.image = s.walk.image) : Followed.walkHas any u x y = ((image.place.has x y).toNat : Int) := has_same any u image (e ▸ same) x y fits.place
  have after := same.control.after
  cases inside : image.place.has x y
  · have none : (Followed.seenIndex any s indices data f.size rgba).seen.color = 0 ∧ (Followed.seenIndex any s indices data f.size rgba).walk.image = s.walk.image ∧
        (Followed.seenIndex any s indices data f.size rgba).seen.below = s.seen.below := by
      have ended : (s.walk.status == 4) = false := by simp [valid]
      dsimp only [Followed.seenIndex]
      rw [if_neg (by simp [ended]), if_pos (by rw [cx, cy, has, inside] <;> first | decide | rfl)]
      exact ⟨rfl, rfl, rfl⟩
    generalize Followed.seenIndex any s indices data f.size rgba = u at none ⊢
    have after2 : u.walk.image.control.after = afterOf image.control.after := by rw [none.2.1]; exact after
    cases next : image.control.after <;>
      simp [Followed.seenImage, Followed.gifSaysDrawn, cx2, cy2, has, inside, none, after, after2, next, afterOf, below, Pixel.draw]
  have ⟨x1, x2, y1, y2⟩ := (has_iff _ _ _).mp inside
  have small := fits.place
  have ⟨color, im, kept⟩ := index_same any s data indices f.size rgba valid (fun u e => by rw [cx, cy, has u e, inside]; rfl)
  have ex : (x + (2 ^ 32 - image.place.x)) % 2 ^ 32 = x - image.place.x := by omega
  have ey : (y + (2 ^ 32 - image.place.y)) % 2 ^ 32 = y - image.place.y := by omega
  rw [cx, cy, same.x, same.y, ex, ey, row_same s.walk.image image same _ _ (by omega) (by omega) fits.place.2.2.2 fits.pixels,
    color_same s.walk.image image same f data reads file rgba _ (bytes _) fits.table] at color
  generalize Followed.seenIndex any s indices data f.size rgba = u at color im kept ⊢
  have after2 : u.walk.image.control.after = afterOf image.control.after := by rw [im]; exact after
  generalize hp : Places.front + dataRow (y - image.place.y) image.place.h image.interlaced * image.place.w + (x - image.place.x) = at_ at color
  by_cases none : image.color f (indices at_) = 0 <;> cases next : image.control.after <;>
    simp [Followed.seenImage, Followed.gifSaysDrawn, cx2, cy2, has, im, inside, color, kept, below, after, after2, next, afterOf, Pixel.draw, hp, none, order_zero]

/-- In front of the first image, there is nothing on the canvas. -/
theorem seen_start (any : Followed.Any) (s : Followed.State) (rgba : Int) :
    (Followed.seenBegin any s).seen.shown = order rgba ({} : Pixel).shown ∧ (Followed.seenBegin any s).seen.below = order rgba ({} : Pixel).below := by
  simp [Followed.seenBegin]

end Kotsubu.Spec.GifPlaces.Same
