import Spec.ApngAccepted
import Spec.ApngCopyFollowed

/-! # The compressed bytes used by a single APNG frame

The two passes over a frame measure its data and copy its bytes.
For every byte of the stream used by the definition, follow the
second pass to its position in the original input. -/

namespace Kotsubu.Spec.Png.Moving.Copy

open Accepted AcceptedFollowed CopyFollowed
open GifPlaces (ok_bind rule_ok at0_get! at0_append)
open _root_.Kotsubu.Spec.Places (at0)
open _root_.Kotsubu.Spec.Png.Places (big32 nameAt chunk_of letters_number)

def bytes (c : Chunk) : File :=
  if c.type = "IDAT" then c.data else
  if c.type = "fdAT" then c.data.extract 4 c.data.size else .empty

def stream (cs : List Chunk) : File :=
  cs.foldr (fun c tail => bytes c ++ tail) .empty

theorem size_of (c : Chunk) : (bytes c).size = piece c := by
  unfold bytes piece
  split
  · rfl
  · split
    · simp [ByteArray.size_extract]
    · rfl

theorem length (cs : List Chunk) : (stream cs).size = (cs.map piece).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (bytes c ++ stream cs).size = _
    rw [ByteArray.size_append, size_of, ih, List.map_cons, List.sum_cons]

theorem append (cs : List Chunk) (start : File) (give : Chunk → File)
    (is : ∀ c ∈ cs, give c = bytes c) :
    cs.foldl (fun all c => all ++ give c) start = start ++ stream cs := by
  induction cs generalizing start with
  | nil => simp [stream]
  | cons c cs ih =>
    change (cs.foldl _ (start ++ give c)) = start ++ (bytes c ++ stream cs)
    rw [ih _ (fun a h => is a (by simp [h])), is _ (by simp), ByteArray.append_assoc]

theorem idat {cs : List Chunk} (only : cs.all (·.type == "IDAT") = true) :
    join cs "IDAT" = stream cs := by
  have all := List.all_eq_true.mp only
  rw [join, List.filter_eq_self.mpr all, append cs .empty (·.data)]
  · exact ByteArray.empty_append
  · intro c h
    simp [bytes, beq_iff_eq.mp (all c h)]

theorem fdat {cs : List Chunk} {z : File} (ok : frameData cs = .ok z) :
    z = stream cs := by
  unfold frameData at ok
  obtain ⟨_, only, ok⟩ := ok_bind ok
  cases ok
  rw [append cs .empty (fun c => c.data.extract 4 c.data.size)]
  · exact ByteArray.empty_append
  · intro c h
    simp [bytes, beq_iff_eq.mp (List.all_eq_true.mp (rule_ok only) c h)]

theorem image {l : Look} {first : Bool} {fctl : File} {cs : List Chunk} {step : Step}
    (ok : frame l first fctl cs = .ok step) :
    l.image step.place.w step.place.h (stream cs) = .ok step.image := by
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
      obtain ⟨_, read, ok⟩ := ok_bind ok
      cases ok
      rw [← idat (rule_ok only)]
      exact read
    · obtain ⟨_, hz, ok⟩ := ok_bind ok
      obtain ⟨_, read, ok⟩ := ok_bind ok
      cases ok
      rw [← fdat hz]
      exact read

variable {file : File} {c : Chunk} {i k : Nat}

theorem numbered_type (ok : chunk file i = .ok c) :
    c.type = "fdAT" ↔ nameAt file i = 1717846356 := by
  obtain ⟨_, inside, name⟩ := chunk_of ok
  exact (name "fdAT" rfl).trans (letters_number (a := 102) (b := 100) (c := 65) (d := 84) rfl
    (by omega) (by decide) (by decide) (by decide) (by decide))

/-- The computed address exists and contains the requested byte of
    the payload. The original length and sequence number are skipped. -/
theorem origin (ok : chunk file i = .ok c) (small : file.size ≤ 2 ^ 23)
    (within : k < (bytes c).size) :
    let at' := apngCopyOrigin default default i (nameAt file i) k
    at' < file.size ∧ at0 file at' = at0 (bytes c) k := by
  have here := sees ok
  have inside := here.inside
  have named := numbered_type ok
  have field (j : Nat) (valid : j < c.data.size) : at0 file (i + 8 + j) = at0 c.data j := by
    rw [← at0_get! file _ (by omega), ← at0_get! c.data _ valid, here.bytes j valid]
  by_cases id : c.type = "IDAT"
  · have no : nameAt file i ≠ 1717846356 := mt named.mpr (by rw [id]; decide)
    simp [bytes, id] at within
    simp [apngCopyOrigin, no, bytes, id, Nat.mod_eq_of_lt (show i + 8 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show i + 8 + k < 2 ^ 32 by omega), field k within]
    omega
  by_cases fd : c.type = "fdAT"
  · have four : 4 + k < c.data.size := by
      simp [bytes, fd, ByteArray.size_extract] at within
      omega
    have extracted : at0 (bytes c) k = at0 c.data (4 + k) := by
      rw [← at0_get! _ _ within, ← at0_get! _ _ four, ReadFacts.get_at within, ReadFacts.get_at four]
      simp [bytes, fd, ByteArray.getElem_extract]
    rw [extracted]
    simp [apngCopyOrigin, named.mp fd, Nat.mod_eq_of_lt (show i + 12 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show i + 12 + k < 2 ^ 32 by omega)]
    exact ⟨by omega, by rw [show i + 12 + k = i + 8 + (4 + k) by omega]; exact field _ four⟩
  · simp [bytes, id, fd] at within

/-- The second pass. The position in the destination advances by
    the number of compressed bytes, including zero for an empty
    or ancillary chunk. -/
inductive Taken (file : File) : Nat → Nat → Nat → Prop
  | here {i k : Nat} {c : Chunk} (ok : chunk file i = .ok c)
      (go : apngAcceptCut default default (nameAt file i) = 0)
      (fits : k < apngAcceptBytes default default (nameAt file i) (big32 file i))
      (inside : apngCopyOrigin default default i (nameAt file i) k < file.size) :
      Taken file i k (at0 file (apngCopyOrigin default default i (nameAt file i) k))
  | later {i k byte : Nat} {c : Chunk} (ok : chunk file i = .ok c)
      (go : apngAcceptCut default default (nameAt file i) = 0)
      (after : apngAcceptBytes default default (nameAt file i) (big32 file i) ≤ k)
      (tail : Taken file (i + 12 + big32 file i)
        (k - apngAcceptBytes default default (nameAt file i) (big32 file i)) byte) :
      Taken file i k byte

theorem fetch {cs : List Chunk} {total : Nat} (pass : Scan file i cs total)
    (small : file.size ≤ 2 ^ 23) (inside : k < (stream cs).size) :
    Taken file i k (at0 (stream cs) k) := by
  induction pass generalizing k with
  | cut => simp [stream] at inside
  | @more i c rest total head go long tail ih =>
    have enough : Numbered c := by
      intro fd
      have name := (numbered_type head).mp fd
      simp [apngAcceptShort, name, ← (sees head).size] at long
      exact long
    have written := (one head small enough).2.2.2
    rw [← size_of] at written
    have eq : stream (if selected c then c :: rest else rest) = bytes c ++ stream rest := by
      split
      · rfl
      · rename_i no
        simp [selected] at no
        simp [bytes, no]
    rw [eq, ByteArray.size_append] at inside
    rw [eq, at0_append]
    split
    · rename_i chosen
      obtain ⟨limit, same⟩ := origin head small chosen
      rw [← same]
      exact .here head go (by rw [written]; exact chosen) limit
    · rename_i passed
      refine .later head go (by rw [written]; omega) ?_
      rw [written]
      exact ih (by omega)

/-- Both the first picture made from IDAT chunks and any later
    picture made from fdAT chunks give the same compressed bytes
    to the inflater as the APNG definition. -/
theorem copied {m : Movie} {n : Nat} (valid : readPng file = .ok m) (animated : m.animated = true)
    (small : file.size ≤ 2 ^ 23) (more : n < m.steps.length) :
    ∃ (l : Look) (step : Step) (i : Nat) (own : List Chunk), m.steps[n]? = some step ∧
      Scan file i own (stream own).size ∧
      l.image step.place.w step.place.h (stream own) = .ok step.image ∧
      ∀ k, k < (stream own).size → Taken file i k (at0 (stream own) k) := by
  obtain ⟨cs, l, all, _, _, _, actl, plays, _, moves⟩ := file_ok valid animated
  unfold animation at moves
  iterate 3 obtain ⟨_, _, moves⟩ := ok_bind moves
  obtain ⟨_, read, moves⟩ := ok_bind moves
  have numbers := numbered read
  obtain ⟨_, _, moves⟩ := ok_bind moves
  simp only at moves
  generalize parted : byFrame (cs.filter fun c => ["fcTL", "IDAT", "fdAT"].contains c.type) = both at moves
  obtain ⟨front, frames⟩ := both
  obtain ⟨_, _, moves⟩ := ok_bind moves
  obtain ⟨_, _, moves⟩ := ok_bind moves
  obtain ⟨_, each, moves⟩ := ok_bind moves
  cases moves
  obtain ⟨len, each⟩ := Webp.mapM_ok each
  rw [List.length_zipIdx] at len
  dsimp only at len each
  change byFrame (cs.filter selected) = (front, frames) at parted
  have nf : n < frames.length := by omega
  obtain ⟨fctl, own, at'⟩ : ∃ fctl own, frames[n]? = some (fctl, own) := by
    rw [List.getElem?_eq_getElem nf]
    exact ⟨_, _, rfl⟩
  obtain ⟨s, get, frame'⟩ := each n ((fctl, own), n) (by rw [List.getElem?_zipIdx, at']; simp)
  have member : (fctl, own) ∈ (byFrame (cs.filter selected)).2 := by rw [parted]; exact List.mem_of_getElem? at'
  obtain ⟨i, c, _, _, _, scan⟩ := (sections small all numbers).2 _ member
  refine ⟨l, s, i + 12 + big32 file i, own, get, ?_, image frame', fun k hk => fetch scan small hk⟩
  rw [length]
  exact scan

/-- info: 'Kotsubu.Spec.Png.Moving.Copy.copied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copied

end Kotsubu.Spec.Png.Moving.Copy
