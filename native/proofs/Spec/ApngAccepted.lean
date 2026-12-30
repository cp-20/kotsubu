import Spec.ApngAcceptedFollowed
import Spec.ApngCounted
import Spec.PngEndsSame

/-! # Refusals while locating an APNG frame

An fcTL of a valid animation is long enough and names a rectangle
on the canvas. Its data chunks have complete sequence numbers and
contribute exactly the bytes given to the inflater. -/

namespace Kotsubu.Spec.Png.Moving.Accepted

open AcceptedFollowed
open GifPlaces (ok_bind rule_ok byte_ok)
open _root_.Kotsubu.Spec.Png.Places (big32 nameAt outside_big chunk_of letters_number)

variable {file : File} {data : Nat → Nat} {m : Movie} {n : Nat}

/-- The size fields are unsigned. In the C expression the two sums
    are made with 64 bits, so a sum cannot wrap back onto the canvas. -/
theorem fits {w h : Nat} {r : Rect} (inside : Frames.Inside w h r)
    (width : w < 2 ^ 64) (height : h < 2 ^ 64) :
    apngAcceptPlace default default w h r.x r.y r.w r.h ≠ 0 := by
  obtain ⟨w1, h1, right, bottom⟩ := inside
  rw [apngAcceptPlace, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt right width),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt bottom height)]
  simp [Nat.ne_of_gt w1, Nat.ne_of_gt h1, right, bottom]

/-- When the walk stops in read_frame it has found the requested
    control chunk, and neither of the two header checks can fail. -/
theorem next (valid : readPng file = .ok m) (animated : m.animated = true)
    (reads : Reads file data) (small : file.size ≤ 2 ^ 23) (more : n < m.steps.length)
    {now : FramesFollowed.ApngWalk} (walk : Walked data file.size now)
    (stop : now.frames = n ∧ now.ended ≠ 0 ∨ now.frames = n + 1) :
    now.frames = n + 1 ∧ now.frame + 38 ≤ file.size ∧
    apngAcceptControl default default (big32 file now.frame) ≠ 0 ∧
    apngAcceptPlace default default m.w m.h (big32 file (now.frame + 20)) (big32 file (now.frame + 24))
      (big32 file (now.frame + 12)) (big32 file (now.frame + 16)) ≠ 0 := by
  obtain ⟨cs, l, all, wide, high, header, _, _, _, moves⟩ := file_ok valid animated
  obtain ⟨_, _, _, count, each⟩ := animation_ok moves
  have on := stands reads small all walk
  have number : now.frames = n + 1 := by
    rcases stop with ⟨seen, ended⟩ | reached
    · obtain ⟨_, done, rest, _, split, last, frames, _, _, _⟩ := on.here
      have none' : rest.filter isFrame = [] := by
        rw [List.filter_eq_nil_iff]
        intro c mem
        rw [isFrame, last ended c mem]
        decide
      rw [split, List.filter_append, none', List.append_nil] at count
      omega
    · exact reached
  obtain ⟨c, get, here⟩ := on.frame number
  obtain ⟨step, _, _, _, ok⟩ := each n c get
  obtain ⟨size, place, _, inside⟩ := frame_ok ok
  have room := here.inside
  have width : m.w < 2 ^ 64 ∧ m.h < 2 ^ 64 := by
    cases cs with
    | nil => simp at get
    | cons first more =>
      obtain ⟨_, a, b⟩ := header first rfl
      rw [a, b]
      have := big32_small first.data 0
      have := big32_small first.data 4
      omega
  refine ⟨number, by omega, by rw [← here.size, size]; decide, ?_⟩
  rw [wide, high, place, here.number (by omega), here.number (by omega),
    here.number (by omega), here.number (by omega)] at inside
  simp only [Nat.add_assoc, Nat.reduceAdd] at inside
  exact fits inside width.1 width.2

/-- The chunks read_start can keep belong to a separate part of the
    file. Count even their length, type and CRC against this allowance. -/
def shared (c : Chunk) : Nat :=
  if c.type = "IDAT" ∨ c.type = "fdAT" then 0 else 12 + c.data.size

/-- The sequence number is not part of the compressed stream. -/
def piece (c : Chunk) : Nat :=
  if c.type = "IDAT" then c.data.size else if c.type = "fdAT" then c.data.size - 4 else 0

def Numbered (c : Chunk) : Prop := c.type = "fdAT" → 4 ≤ c.data.size

/-- The classification and length are computed on the original bytes.
    In particular ancillary chunks neither stop the walk nor add data. -/
theorem one {i : Nat} {c : Chunk} (ok : chunk file i = .ok c) (small : file.size ≤ 2 ^ 23) (enough : Numbered c) :
    (apngAcceptCut default default (nameAt file i) ≠ 0 ↔ c.type = "fcTL" ∨ c.type = "IEND") ∧
    apngAcceptShort default default (nameAt file i) (big32 file i) = 0 ∧
    apngAcceptShared default default (nameAt file i) (big32 file i) = shared c ∧
    apngAcceptBytes default default (nameAt file i) (big32 file i) = piece c := by
  have here := sees ok
  obtain ⟨_, inside, name⟩ := chunk_of ok
  have eight : i + 8 ≤ file.size := by omega
  have idat : c.type = "IDAT" ↔ nameAt file i = 1229209940 :=
    (name "IDAT" rfl).trans (letters_number (a := 73) (b := 68) (c := 65) (d := 84) rfl eight
      (by decide) (by decide) (by decide) (by decide))
  have fdat : c.type = "fdAT" ↔ nameAt file i = 1717846356 :=
    (name "fdAT" rfl).trans (letters_number (a := 102) (b := 100) (c := 65) (d := 84) rfl eight
      (by decide) (by decide) (by decide) (by decide))
  have fctl : c.type = "fcTL" ↔ nameAt file i = 1717785676 := by simpa [isFrame] using here.frame
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [apngAcceptCut, fctl, here.last, or_comm]
    by_cases last : nameAt file i = 1229278788 <;> simp [last]
  · by_cases fd : c.type = "fdAT"
    · simp [apngAcceptShort, fdat.mp fd, ← here.size, Nat.not_lt.mpr (enough fd)]
    · simp [apngAcceptShort, mt fdat.mpr fd]
  · have room := here.inside
    have short : c.data.size + 12 < 2 ^ 32 := by omega
    simp [apngAcceptShared, ← here.size, shared, idat, fdat, Nat.mod_eq_of_lt short, Nat.add_comm 12]
  · rw [← here.size]
    by_cases id : c.type = "IDAT"
    · simp [apngAcceptBytes, idat.mp id, piece, id]
    by_cases fd : c.type = "fdAT"
    · have four := enough fd
      have small := big32_small file i
      rw [← here.size] at small
      simp only [apngAcceptBytes, fdat.mp fd, piece, fd]
      simp [four]
      omega
    · simp [apngAcceptBytes, mt idat.mpr id, mt fdat.mpr fd, piece, id, fd]

theorem nonempty {l : Look} {w h : Nat} {z : File} {picture : Image}
    (image : l.image w h z = .ok picture) : 0 < z.size := by
  unfold Look.image at image
  obtain ⟨_, inflate', _⟩ := ok_bind image
  unfold inflate at inflate'
  obtain ⟨_, plain, _⟩ := ok_bind inflate'
  unfold unchecked at plain
  obtain ⟨_, first, _⟩ := ok_bind plain
  exact (byte_ok first).1

theorem length_fold (cs : List Chunk) (start : File) (bytes : Chunk → File)
    (is : ∀ c ∈ cs, (bytes c).size = piece c) :
    (cs.foldl (fun all c => all ++ bytes c) start).size = start.size + (cs.map piece).sum := by
  induction cs generalizing start with
  | nil => simp
  | cons c cs ih =>
    rw [List.foldl_cons, ih _ (fun a mem => is a (by simp [mem])), ByteArray.size_append,
      is c (by simp), List.map_cons, List.sum_cons, Nat.add_assoc]

theorem idat_length {cs : List Chunk} (only : cs.all (·.type == "IDAT") = true) :
    (join cs "IDAT").size = (cs.map piece).sum := by
  have all := List.all_eq_true.mp only
  rw [join, List.filter_eq_self.mpr all, length_fold cs .empty (·.data)]
  · simp
  · intro c mem
    simp [piece, beq_iff_eq.mp (all c mem)]

theorem fdat_length {cs : List Chunk} {z : File} (ok : frameData cs = .ok z) :
    z.size = (cs.map piece).sum := by
  unfold frameData at ok
  obtain ⟨_, only, ok⟩ := ok_bind ok
  cases ok
  rw [length_fold cs .empty (fun c => c.data.extract 4 c.data.size)]
  · simp
  · intro c mem
    have fd := beq_iff_eq.mp (List.all_eq_true.mp (rule_ok only) c mem)
    simp [piece, fd, ByteArray.size_extract]

/-- The complete stream used by the spec has precisely the measured
    size. A valid stream must have at least the first zlib byte. -/
def Reaches (l : Look) (step : Step) (cs : List Chunk) : Prop :=
  ∃ z : File, l.image step.place.w step.place.h z = .ok step.image ∧
    z.size = (cs.map piece).sum ∧ 0 < z.size

theorem measured {l : Look} {first : Bool} {fctl : File} {cs : List Chunk} {step : Step}
    (ok : frame l first fctl cs = .ok step) : Reaches l step cs := by
  unfold frame at ok
  iterate 10 obtain ⟨_, _, ok⟩ := ok_bind ok
  dsimp only at ok
  split at ok
  all_goals obtain ⟨_, ha, ok⟩ := ok_bind ok
  case h_4 => cases ha
  all_goals
    cases ha
    obtain ⟨_, _, ok⟩ := ok_bind ok
    obtain ⟨_, _, ok⟩ := ok_bind ok
    split at ok
    · obtain ⟨_, only, ok⟩ := ok_bind ok
      obtain ⟨_, _, ok⟩ := ok_bind ok
      obtain ⟨_, hz, ok⟩ := ok_bind ok
      cases hz
      obtain ⟨_, image, ok⟩ := ok_bind ok
      cases ok
      exact ⟨_, image, idat_length (rule_ok only), nonempty image⟩
    · obtain ⟨_, hz, ok⟩ := ok_bind ok
      obtain ⟨_, image, ok⟩ := ok_bind ok
      cases ok
      exact ⟨_, image, fdat_length hz, nonempty image⟩

theorem account (c : Chunk) : shared c + piece c ≤ 12 + c.data.size := by
  by_cases id : c.type = "IDAT"
  · simp [shared, piece, id]
  by_cases fd : c.type = "fdAT"
  · simp [shared, piece, fd]
    omega
  · simp [shared, piece, id, fd]

theorem room : ∀ {steps i : Nat} {cs : List Chunk}, chunks file steps i = .ok cs →
    i + (cs.map shared).sum + (cs.map piece).sum ≤ file.size := by
  intro steps
  induction steps with
  | zero => intros; contradiction
  | succ steps ih =>
    intro i cs ok
    rw [chunks] at ok
    obtain ⟨c, head, ok⟩ := ok_bind ok
    have charged := account c
    have inside := (sees head).inside
    split at ok
    · cases ok
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      omega
    · obtain ⟨tail, rest, ok⟩ := ok_bind ok
      cases ok
      have := ih rest
      simp only [List.map_cons, List.sum_cons]
      omega

def selected (c : Chunk) : Bool := ["fcTL", "IDAT", "fdAT"].contains c.type

theorem filter_cost (cs : List Chunk) :
    ((cs.filter selected).map piece).sum ≤ (cs.map piece).sum := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [List.filter_cons]
    split <;> simp only [List.map_cons, List.sum_cons] <;> omega

/-- Splitting at a control neither repeats chunks nor charges one
    frame for another frame's data. -/
theorem own_cost (cs : List Chunk) :
    ((byFrame cs).1.map piece).sum ≤ (cs.map piece).sum ∧
    ∀ p ∈ (byFrame cs).2, (p.2.map piece).sum ≤ (cs.map piece).sum := by
  induction cs with
  | nil => simp [byFrame]
  | cons c cs ih =>
    obtain ⟨front, each⟩ := ih
    rw [byFrame]
    dsimp only
    split
    · refine ⟨Nat.zero_le _, ?_⟩
      intro p mem
      rcases List.mem_cons.mp mem with rfl | rest
      · simp only [List.map_cons, List.sum_cons]; omega
      · have := each p rest
        simp only [List.map_cons, List.sum_cons]; omega
    · refine ⟨?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons]; omega
      · intro p mem
        have := each p mem
        simp only [List.map_cons, List.sum_cons]; omega

theorem numbered {cs : List Chunk} {numbers : List Nat}
    (ok : ((cs.filter selected).filter (·.type != "IDAT")).mapM (fun c => number c.data 0) = .ok numbers) :
    ∀ c ∈ cs, Numbered c := by
  intro c mem fd
  have there : c ∈ (cs.filter selected).filter (·.type != "IDAT") := by simp [selected, mem, fd]
  obtain ⟨i, less, which⟩ := List.mem_iff_getElem.mp there
  obtain ⟨_, _, read⟩ := (Webp.mapM_ok ok).2 i c (by rw [List.getElem?_eq_getElem less, which])
  unfold number at read
  obtain ⟨_, found, _⟩ := ok_bind read
  apply Classical.byContradiction
  intro short
  obtain ⟨_, no⟩ := outside_big (f := c.data) (i := 0) (n := 3) (by omega)
  rw [no] at found
  contradiction

/-- A valid animation tests the sequence numbers of *all* fdAT chunks,
    even empty ones. For each displayed frame, the bytes counted by
    data_size are positive and fit beside the shared chunks. -/
theorem data_size (valid : readPng file = .ok m) (animated : m.animated = true) :
    ∃ cs l, chunks file file.size 8 = .ok cs ∧ (∀ c ∈ cs, Numbered c) ∧
      ∀ (n : Nat) (step : Step), m.steps[n]? = some step → ∃ fctl own,
        (byFrame (cs.filter selected)).2[n]? = some (fctl, own) ∧
        Reaches l step own ∧ (cs.map shared).sum + (own.map piece).sum ≤ file.size := by
  obtain ⟨cs, l, all, _, _, _, actl, plays, _, moves⟩ := file_ok valid animated
  unfold animation at moves
  iterate 3 obtain ⟨_, _, moves⟩ := ok_bind moves
  obtain ⟨numbers, read, moves⟩ := ok_bind moves
  refine ⟨cs, l, all, numbered read, ?_⟩
  obtain ⟨_, _, moves⟩ := ok_bind moves
  simp only at moves
  generalize parted : byFrame (cs.filter fun c => ["fcTL", "IDAT", "fdAT"].contains c.type) = both at moves
  obtain ⟨front, frames⟩ := both
  obtain ⟨_, _, moves⟩ := ok_bind moves
  obtain ⟨_, _, moves⟩ := ok_bind moves
  obtain ⟨found, each, moves⟩ := ok_bind moves
  cases moves
  obtain ⟨length, each⟩ := Webp.mapM_ok each
  rw [List.length_zipIdx] at length
  dsimp only at length each
  intro n step get
  change byFrame (cs.filter selected) = (front, frames) at parted
  obtain ⟨more, _⟩ := List.getElem?_eq_some_iff.mp get
  have nf : n < frames.length := by omega
  obtain ⟨fctl, own, at'⟩ : ∃ fctl own, frames[n]? = some (fctl, own) := by
    rw [List.getElem?_eq_getElem nf]
    exact ⟨_, _, rfl⟩
  obtain ⟨s, place, frame'⟩ := each n ((fctl, own), n) (by rw [List.getElem?_zipIdx, at']; simp)
  rw [get] at place
  cases place
  refine ⟨fctl, own, by rw [parted]; exact at', measured frame', ?_⟩
  have cost := (own_cost (cs.filter selected)).2 (fctl, own) (by rw [parted]; exact List.mem_of_getElem? at')
  have bound := room all
  have := filter_cost cs
  dsimp only at cost
  omega

/-- info: 'Kotsubu.Spec.Png.Moving.Accepted.data_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms data_size

/-- A pass through the data of a frame. Index and total are also
    recorded when a non-image chunk occurs between two data chunks. -/
inductive Scan (file : File) : Nat → List Chunk → Nat → Prop
  | cut {i c} (ok : chunk file i = .ok c)
      (stop : apngAcceptCut default default (nameAt file i) ≠ 0) : Scan file i [] 0
  | more {i c rest total} (ok : chunk file i = .ok c)
      (go : apngAcceptCut default default (nameAt file i) = 0)
      (long : apngAcceptShort default default (nameAt file i) (big32 file i) = 0)
      (tail : Scan file (i + 12 + big32 file i) rest total) :
      Scan file i (if selected c then c :: rest else rest)
        (apngAcceptBytes default default (nameAt file i) (big32 file i) + total)

def Located (file : File) (p : File × List Chunk) : Prop :=
  ∃ i c, chunk file i = .ok c ∧ c.type = "fcTL" ∧ c.data = p.1 ∧
    Scan file (i + 12 + big32 file i) p.2 (p.2.map piece).sum

/-- Each entry of byFrame corresponds to a pass in the unfiltered
    file, beginning immediately after its control. The last pass
    must stop at IEND and the others at the next fcTL. -/
theorem sections (small : file.size ≤ 2 ^ 23) :
    ∀ {steps i : Nat} {cs : List Chunk}, chunks file steps i = .ok cs →
    (∀ c ∈ cs, Numbered c) →
    Scan file i (byFrame (cs.filter selected)).1 (((byFrame (cs.filter selected)).1).map piece).sum ∧
    ∀ p ∈ (byFrame (cs.filter selected)).2, Located file p := by
  intro steps
  induction steps with
  | zero => intros; contradiction
  | succ steps ih =>
    intro i cs ok numbers
    rw [chunks] at ok
    obtain ⟨c, head, ok⟩ := ok_bind ok
    split at ok
    · rename_i last
      cases ok
      have stop := (one head small (numbers c (by simp))).1.mpr (.inr last)
      have skip : selected c = false := by simp [selected, last]
      simp only [List.filter_cons, skip, Bool.false_eq_true, ↓reduceIte, List.filter_nil, byFrame]
      exact ⟨.cut head stop, fun _ mem => by cases mem⟩
    · rename_i notLast
      obtain ⟨tail, next', ok⟩ := ok_bind ok
      cases ok
      obtain ⟨cut, long, _, size⟩ := one head small (numbers c (by simp))
      obtain ⟨front, old⟩ := ih next' (fun a mem => numbers a (by simp [mem]))
      rw [(sees head).size] at front
      by_cases ctl : c.type = "fcTL"
      · have keep : selected c = true := by simp [selected, ctl]
        simp only [List.filter_cons, keep, ↓reduceIte, byFrame, ctl]
        refine ⟨.cut head (cut.mpr (.inl ctl)), ?_⟩
        intro p mem
        rcases List.mem_cons.mp mem with rfl | earlier
        · exact ⟨i, c, head, ctl, rfl, front⟩
        · exact old p earlier
      · have go : apngAcceptCut default default (nameAt file i) = 0 := by
          by_cases yes : apngAcceptCut default default (nameAt file i) = 0
          · exact yes
          · exact False.elim ((cut.mp yes).elim ctl notLast)
        have step := Scan.more head go long front
        rw [size] at step
        cases use : selected c with
        | true =>
          simp only [List.filter_cons, use, ↓reduceIte, byFrame, ctl, List.map_cons, List.sum_cons]
          rw [ite_eq_left use] at step
          exact ⟨step, old⟩
        | false =>
          have idle : piece c = 0 := by
            simp [selected] at use
            simp [piece, use]
          simp only [List.filter_cons, use, Bool.false_eq_true, ↓reduceIte]
          simp only [use, Bool.false_eq_true, ↓reduceIte, idle, Nat.zero_add] at step
          exact ⟨step, old⟩

/-- What read_start could have kept from a prefix of the file. No
    chunk past IEND belongs to a prefix of a readable animation. -/
inductive Prefix (file : File) : Nat → Nat → Prop
  | done {i} : Prefix file i 0
  | step {i c cost} (ok : chunk file i = .ok c) (more : c.type ≠ "IEND")
      (rest : Prefix file (i + 12 + big32 file i) cost) :
      Prefix file i (apngAcceptShared default default (nameAt file i) (big32 file i) + cost)

theorem Prefix.le {i cost : Nat} (path : Prefix file i cost) (small : file.size ≤ 2 ^ 23)
    {steps : Nat} {cs : List Chunk} (all : chunks file steps i = .ok cs)
    (numbers : ∀ c ∈ cs, Numbered c) : cost ≤ (cs.map shared).sum := by
  induction path generalizing steps cs with
  | done => exact Nat.zero_le _
  | @step i c cost first more rest ih =>
    cases steps with
    | zero => contradiction
    | succ left =>
      rw [chunks] at all
      obtain ⟨a, head, walk⟩ := ok_bind all
      rw [first] at head
      cases head
      rw [ite_eq_right more] at walk
      obtain ⟨tail, after, walk⟩ := ok_bind walk
      cases walk
      have same := (one first small (numbers c (by simp))).2.2.1
      rw [(sees first).size] at after
      rw [List.map_cons, List.sum_cons, same]
      exact Nat.add_le_add_left (ih after (fun a mem => numbers a (by simp [mem]))) _

/-- For a valid frame neither an empty data stream nor a shortage
    of space beside the shared chunks can explain a refusal. -/
theorem payload (valid : readPng file = .ok m) (animated : m.animated = true)
    (small : file.size ≤ 2 ^ 23) (more : n < m.steps.length)
    {charged front : Nat} (prefix' : Prefix file 8 charged) (kept : front ≤ charged) :
    ∃ l step i own bytes, m.steps[n]? = some step ∧
      Scan file i own bytes ∧ Reaches l step own ∧
      bytes = (own.map piece).sum ∧ 0 < bytes ∧ bytes ≤ file.size - front := by
  obtain ⟨cs, l, all, numbers, each⟩ := data_size valid animated
  have get := List.getElem?_eq_getElem more
  obtain ⟨fctl, own, at', reaches, limit⟩ := each _ _ get
  obtain ⟨i, c, _, _, _, scan⟩ := (sections small all numbers).2 _ (List.mem_of_getElem? at')
  have ⟨_, _, size, positive⟩ := reaches
  have := prefix'.le small all numbers
  refine ⟨l, _, i + 12 + big32 file i, own, (own.map piece).sum, get, scan, reaches, rfl, ?_, ?_⟩
  · rw [← size]; exact positive
  · omega

/-- info: 'Kotsubu.Spec.Png.Moving.Accepted.payload' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms payload

/-- info: 'Kotsubu.Spec.Png.Moving.Accepted.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms next

end Kotsubu.Spec.Png.Moving.Accepted
