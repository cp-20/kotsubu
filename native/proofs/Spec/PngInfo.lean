import Spec.PngColors
import Spec.ReadFacts

/-! # What the chunks in front of the image data say

`Info` is what png-reader.c knows about a picture before the first row, and `readInfo` takes one
chunk after the other, as read_info() does. `InfoStatement` says that this is what the definition
says about the same chunks. The definition looks for each chunk in the whole file, so the order
and the number of chunks matter here.

Two things are not a part of this. Whether a color profile is valid is asked of the definition,
because its data is a stream of its own. And the table of levels for a gamma belongs to the
rows; here it's only about the exponent. -/

namespace Kotsubu.Spec.Png.Places

structure Info where
  w : Nat
  h : Nat
  depth : Nat
  /-- The number of the type of color, as in the file -/
  type : Nat
  interlaced : Bool
  /-- Can a pixel be transparent? -/
  alpha : Bool
  /-- How many colors of the table have a meaning, or 0 without a table -/
  entries : Nat := 0
  table : Nat → Color := fun _ => ⟨0, 0, 0, 255⟩
  /-- A pixel with these samples is transparent. -/
  key : Option (List Nat) := none
  /-- 100000 times the gamma, or 0 -/
  gamma : Nat := 0
  /-- Is there an sRGB chunk? -/
  known : Bool := false
  /-- The first iCCP chunk that isn't empty -/
  profile : Option File := none
  /-- An animation with one frame, and a frame in front of the image data -/
  moving : Bool := false
  framed : Bool := false

/-- A number with four bytes, whose first byte counts the most -/
def big32 (f : File) (i : Nat) : Nat :=
  2 ^ 24 * (f.get! i).toNat + 2 ^ 16 * (f.get! (i + 1)).toNat + 2 ^ 8 * (f.get! (i + 2)).toNat + (f.get! (i + 3)).toNat

/-- The steps end with a status if the reader refuses the file. -/
abbrev Step := Except Nat

/-- The depths for each type of color -/
def depthsOf : Nat → List Nat
  | 0 => [1, 2, 4, 8, 16]
  | 3 => [1, 2, 4, 8]
  | 2 | 4 | 6 => [8, 16]
  | _ => []

/-- read_image_header() -/
def Info.begin (data : File) : Step Info := do
  if data.size ≠ 13 then throw 422
  let w := big32 data 0
  let h := big32 data 4
  let depth := (data.get! 8).toNat
  let type := (data.get! 9).toNat
  if ¬(depthsOf type).contains depth then throw 422
  if w > 16384 ∨ h > 16384 then throw 413
  if w = 0 ∨ h = 0 then throw 422
  let gray (k : Nat) : Color := let v := (k * (255 / (2 ^ depth - 1))).toUInt8; ⟨v, v, v, 255⟩
  let few := type = 0 ∧ depth < 8
  return { w, h, depth, type, interlaced := (data.get! 12).toNat % 2 = 1, alpha := type = 4 ∨ type = 6,
           entries := if few then 2 ^ depth else 0, table := if few then gray else fun _ => ⟨0, 0, 0, 255⟩ }

/-- read_palette() -/
def Info.colors (i : Info) (data : File) : Info :=
  if i.type ≠ 3 then i
  else
    let count := min (data.size / 3) (2 ^ i.depth)
    { i with
      entries := count
      table := fun k => if k < count then ⟨data.get! (3 * k), data.get! (3 * k + 1), data.get! (3 * k + 2), 255⟩ else ⟨0, 0, 0, 255⟩ }

/-- read_transparency() -/
def Info.hidden (i : Info) (data : File) : Info :=
  if i.alpha ∨ (if i.type = 3 then data.size = 0 else data.size ≠ if i.type = 2 then 6 else 2) then i
  else if i.type = 3 then
    { i with alpha := true, table := fun k => if k < data.size ∧ k < i.entries then { i.table k with a := data.get! k } else i.table k }
  else if i.entries ≠ 0 then
    let k' := (data.get! 1).toNat % i.entries
    { i with alpha := true, table := fun k => if k = k' then { i.table k with a := 0 } else i.table k }
  else
    { i with
      alpha := true
      key := some <| (List.range (data.size / 2)).map fun k =>
        (if i.depth = 16 then 256 * (data.get! (2 * k)).toNat else 0) + (data.get! (2 * k + 1)).toNat }

/-- useful_gamma() -/
def usefulGamma (n : Nat) : Nat := if 1000 ≤ n ∧ n < 43182 ∨ 47847 < n ∧ n ≤ 10000000 then n else 0

/-- read_info_chunk() -/
def Info.chunk (i : Info) (c : Chunk) : Step Info :=
  match c.type with
  | "PLTE" => return i.colors c.data
  | "tRNS" => return i.hidden c.data
  | "iCCP" => return if (i.profile.getD .empty).size ≠ 0 then i else { i with profile := some c.data }
  | "sRGB" => return { i with known := i.known || (c.data.size = 1 && c.data.get! 0 ≤ 3) }
  | "gAMA" => return if c.data.size = 4 then { i with gamma := usefulGamma (big32 c.data 0) } else i
  | "acTL" => if c.data.size ≠ 8 ∨ big32 c.data 0 ≠ 1 then throw 416 else return { i with moving := true }
  | "fcTL" => return { i with framed := true }
  | _ => return i

/-- The loop of read_info() behind the first chunk -/
def Info.follow (i : Info) : List Chunk → Step Info
  | [] => throw 422
  | c :: rest =>
    if c.type = "IHDR" then throw 422
    else if c.type = "IDAT" then
      if i.type = 3 ∧ i.entries = 0 then throw 422 else if i.moving ∧ ¬i.framed then throw 416 else return i
    else do (← i.chunk c).follow rest

def readInfo : List Chunk → Step Info
  | [] => throw 422
  | c :: rest => if c.type = "IHDR" then do (← Info.begin c.data).follow rest else throw 422

/-- The gamma that counts: an sRGB chunk or a valid profile comes first. -/
def Info.power (i : Info) (h : Header) : Option Rat :=
  let gamma := if i.known ∨ (i.profile.any fun iccp => ((Png.profile h iccp).toOption.bind id).isSome) then 0 else i.gamma
  if gamma = 0 then none else some (100000 / (gamma * 2.2))

/-- The reader knows the same about the samples as the definition. -/
structure Info.Shows (i : Info) (l : Look) : Prop where
  sides : i.w = l.header.w ∧ i.h = l.header.h ∧ i.depth = l.header.depth ∧ i.interlaced = l.header.interlaced
  kind : (colorTypes.lookup i.type).map Prod.fst = some l.header.type
  /-- Indices without a color are black. -/
  palette : l.header.type = .indexed → ∀ k, k < 2 ^ i.depth → i.table k = l.palette[k]?.getD ⟨0, 0, 0, 255⟩
  /-- Few levels of gray are in the table, too, also a transparent one. -/
  grays : l.header.type = .gray → i.depth < 8 → i.key = none ∧ ∀ k, k < 2 ^ i.depth →
    let v := (k * (255 / (2 ^ i.depth - 1))).toUInt8
    i.table k = ⟨v, v, v, if l.transparent = some [k] then 0 else 255⟩
  /-- Everything else has no table, and the samples of a transparent pixel. -/
  others : l.header.type ≠ .indexed → ¬(l.header.type = .gray ∧ i.depth < 8) → i.entries = 0 ∧ i.key = l.transparent
  /-- If the reader says that all pixels are opaque, they are. -/
  solid : i.alpha = false → l.transparent = none ∧ (∀ c ∈ l.palette, c.a = 255) ∧
    l.header.type ≠ .grayAlpha ∧ l.header.type ≠ .colorAlpha
  power : i.power l.header = l.exponent

/-- For all chunks that the definition accepts, the reader knows the same as the definition when the
    image data begins. Only one with an animation can get another answer: 416, which means that the
    reader for animations has to take it. Larger pictures than 16384 pixels on a side get 413. -/
def InfoStatement : Prop :=
  ∀ (cs : List Chunk) (h : Header) (l : Look),
    ordered cs = .ok () → (∃ c ∈ cs, c.type = "IDAT") → header ((find cs "IHDR").getD .empty) = .ok h →
    look h cs = .ok l → h.w ≤ 16384 → h.h ≤ 16384 →
      match readInfo cs with
      | .ok i => i.Shows l
      | .error status => status = 416 ∧ (find (cs.takeWhile (·.type ≠ "IDAT")) "acTL").isSome

/- ---- Examples ---- -/

private def head (depth type : UInt8) : Chunk := ⟨"IHDR", ⟨#[0, 0, 0, 5, 0, 0, 0, 1, depth, type, 0, 0, 0]⟩⟩
private def picture' (depth type : UInt8) (front : List Chunk) : List Chunk := head depth type :: front ++ [⟨"IDAT", .empty⟩, ⟨"IEND", .empty⟩]
private def plte : Chunk := ⟨"PLTE", ⟨#[1, 2, 3, 4, 5, 6, 7, 8, 9]⟩⟩
private def gama : Chunk := ⟨"gAMA", ⟨#[0, 1, 0x86, 0xa0]⟩⟩

/-- What both sides say about some colors, the key and the gamma. The second one is the definition. -/
private def both (cs : List Chunk) : Option ((List Color × Option (List Nat) × Option Rat) × (List Color × Option (List Nat) × Option Rat)) :=
  match readInfo cs, (header ((find cs "IHDR").getD .empty)) with
  | .ok i, .ok h =>
    match look h cs with
    | .ok l => some (((List.range 4).map i.table, i.key, i.power h),
        ((List.range 4).map fun k => l.palette[k]?.getD ⟨0, 0, 0, 255⟩, l.transparent, l.exponent))
    | .error _ => none
  | _, _ => none

private def agrees (cs : List Chunk) : Bool := (ordered cs).isOk && (both cs).any fun (a, b) => a == b

-- A palette with three colors, two of them with alpha, and a gamma of 1
#guard agrees (picture' 2 3 [gama, plte, ⟨"tRNS", ⟨#[0, 128]⟩⟩])
#guard ((both (picture' 2 3 [gama, plte, ⟨"tRNS", ⟨#[0, 128]⟩⟩])).map (·.1.1)) ==
  some [⟨1, 2, 3, 0⟩, ⟨4, 5, 6, 128⟩, ⟨7, 8, 9, 255⟩, ⟨0, 0, 0, 255⟩]
-- Only the lower byte of a key counts if samples have 8 bits. An sRGB chunk makes gAMA useless.
#guard agrees (picture' 8 2 [gama, ⟨"sRGB", ⟨#[0]⟩⟩, ⟨"tRNS", ⟨#[1, 2, 0, 3, 0, 4]⟩⟩])
#guard ((both (picture' 8 2 [⟨"tRNS", ⟨#[1, 2, 0, 3, 0, 4]⟩⟩])).map (·.1.2.1)) == some (some [2, 3, 4])
#guard ((both (picture' 16 2 [⟨"tRNS", ⟨#[1, 2, 0, 3, 0, 4]⟩⟩])).map (·.1.2.1)) == some (some [258, 3, 4])
-- Few levels of gray are in the table, too, and one of them is transparent here: all 16 are the same on both sides.
#guard (List.range 16).all fun hidden =>
  let cs := picture' 4 0 [⟨"tRNS", ⟨#[0, hidden.toUInt8]⟩⟩]
  match readInfo cs with
  | .ok i => (List.range 16).all fun k => i.table k == ⟨(17 * k).toUInt8, (17 * k).toUInt8, (17 * k).toUInt8, if k = hidden then 0 else 255⟩
  | .error _ => false
-- A file with more alpha values than colors is damaged. The reader ignores the ones that are left over.
#guard (header (head 2 3).data).toOption.all fun h => !(look h (picture' 2 3 [plte, ⟨"tRNS", ⟨#[1, 2, 3, 4]⟩⟩])).isOk
#guard (readInfo (picture' 2 3 [plte, ⟨"tRNS", ⟨#[1, 2, 3, 4]⟩⟩])).toOption.any fun i =>
  (List.range 4).map i.table == [⟨1, 2, 3, 1⟩, ⟨4, 5, 6, 2⟩, ⟨7, 8, 9, 3⟩, ⟨0, 0, 0, 255⟩]
-- In the wrong order, both don't agree: the reader has no colors yet that could get an alpha. The
-- definition doesn't accept such a file.
#guard !(ordered (picture' 2 3 [⟨"tRNS", ⟨#[0, 128]⟩⟩, plte])).isOk
#guard (both (picture' 2 3 [⟨"tRNS", ⟨#[0, 128]⟩⟩, plte])).all fun (a, b) => a != b
-- A reader that swaps two bytes of a color says something else.
#guard (both (picture' 2 3 [plte])).any fun (a, _) => a.1 != [⟨2, 1, 3, 255⟩, ⟨4, 5, 6, 255⟩, ⟨7, 8, 9, 255⟩, ⟨0, 0, 0, 255⟩]

/- ---- Which chunks there are ---- -/

open ReadFacts

/-- What the rules about the order say about the chunks that matter here -/
structure InOrder (cs : List Chunk) : Prop where
  first : ∃ data rest, cs = ⟨"IHDR", data⟩ :: rest ∧ ∀ c ∈ rest, c.type ≠ "IHDR"
  once : ∀ type ∈ ["IHDR", "gAMA", "iCCP", "sRGB", "PLTE", "tRNS", "eXIf", "acTL"], cs.countP (·.type == type) ≤ 1
  ranks : List.Pairwise (· ≤ ·) (cs.filterMap fun c => rank (find cs "PLTE").isSome c.type)

theorem pairwise_of : ∀ ranks : List Nat, ((ranks.zip ranks.tail).all fun (a, b) => a ≤ b) = true → List.Pairwise (· ≤ ·) ranks
  | [], _ => .nil
  | [a], _ => by simp
  | a :: b :: rest, h => by
    simp only [List.tail_cons, List.zip_cons_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have next := pairwise_of (b :: rest) h.2
    refine List.pairwise_cons.mpr ⟨fun c hc => ?_, next⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact Nat.le_trans h.1 (List.rel_of_pairwise_cons next hc)

theorem in_order {cs : List Chunk} (ok : ordered cs = .ok ()) : InOrder cs := by
  unfold ordered at ok
  obtain ⟨head, ok⟩ := rule_ok.mp ok
  obtain ⟨ranks, ok⟩ := rule_ok.mp ok
  obtain ⟨once, _⟩ := rule_ok.mp ok
  have once' : ∀ type ∈ ["IHDR", "gAMA", "iCCP", "sRGB", "PLTE", "tRNS", "eXIf", "acTL"], cs.countP (·.type == type) ≤ 1 := by
    simpa [List.all_eq_true] using once
  refine ⟨?_, once', pairwise_of _ ranks⟩
  cases cs with
  | nil => simp at head
  | cons c rest =>
    obtain ⟨type, data⟩ := c
    have is : type = "IHDR" := by simpa using head
    subst is
    refine ⟨data, rest, rfl, fun c hc other => ?_⟩
    have := once' "IHDR" (by simp)
    rw [List.countP_cons_of_pos (by simp)] at this
    have more : 0 < rest.countP (·.type == "IHDR") := List.countP_pos_iff.mpr ⟨c, hc, by simpa using other⟩
    omega

theorem find_append (a b : List Chunk) (type : String) : find (a ++ b) type = (find a type).or (find b type) := by
  simp only [find, List.find?_append]
  cases a.find? (·.type == type) <;> simp

theorem find_cons (c : Chunk) (cs : List Chunk) (type : String) : find (c :: cs) type = if c.type = type then some c.data else find cs type := by
  simp only [find, List.find?_cons]
  by_cases h : c.type = type
  · simp [h]
  · have no : (c.type == type) = false := by simpa using h
    rw [no, ite_eq_right h]

theorem find_nil (type : String) : find [] type = none := rfl

theorem find_none {cs : List Chunk} {type : String} : find cs type = none ↔ ∀ c ∈ cs, c.type ≠ type := by
  simp [find]

/-- A chunk that there is only once isn't there before. -/
theorem not_yet {done rest : List Chunk} {c : Chunk} (once : (done ++ c :: rest).countP (·.type == c.type) ≤ 1) : find done c.type = none := by
  refine find_none.mpr fun d hd same => ?_
  rw [List.countP_append, List.countP_cons_of_pos (by simp)] at once
  have more : 0 < done.countP (·.type == c.type) := List.countP_pos_iff.mpr ⟨d, hd, by simpa using same⟩
  omega

/- ---- The state after some chunks ---- -/

def Info.set (i : Info) (gamma : Nat) (known : Bool) (profile : Option File) (moving framed : Bool) : Info :=
  { i with gamma, known, profile, moving, framed }

def Info.tables (i : Info) (colors alphas : Option File) : Info :=
  let j := match colors with | some data => i.colors data | none => i
  match alphas with | some data => j.hidden data | none => j

def gammaOf : Option File → Nat
  | some data => if data.size = 4 then usefulGamma (big32 data 0) else 0
  | none => 0

/-- What the reader knows behind these chunks -/
def Info.after (i : Info) (done : List Chunk) : Info :=
  (i.tables (find done "PLTE") (find done "tRNS")).set (gammaOf (find done "gAMA")) ((find done "sRGB").any standard)
    (find done "iCCP") (find done "acTL").isSome (find done "fcTL").isSome

theorem colors_set (i : Info) (data : File) (g : Nat) (k : Bool) (p : Option File) (m r : Bool) :
    (i.set g k p m r).colors data = (i.colors data).set g k p m r := by
  unfold Info.colors Info.set; dsimp only; split <;> rfl

theorem hidden_set (i : Info) (data : File) (g : Nat) (k : Bool) (p : Option File) (m r : Bool) :
    (i.set g k p m r).hidden data = (i.hidden data).set g k p m r := by
  unfold Info.hidden Info.set; dsimp only; (repeat' split) <;> rfl

theorem hidden_type (i : Info) (data : File) : (i.hidden data).type = i.type := by
  unfold Info.hidden; (repeat' split) <;> rfl

theorem colors_other {i : Info} (h : i.type ≠ 3) (data : File) : i.colors data = i := by
  unfold Info.colors; rw [ite_eq_left h]

theorem chunk_step {i : Info} {done rest : List Chunk} {c : Chunk}
    (once : c.type ∈ ["gAMA", "iCCP", "sRGB", "PLTE", "tRNS", "acTL"] → (done ++ c :: rest).countP (·.type == c.type) ≤ 1)
    (late : i.type = 3 → c.type = "PLTE" → find done "tRNS" = none) :
    (i.after done).chunk c = .ok (i.after (done ++ [c])) ∨ ((i.after done).chunk c = .error 416 ∧ c.type = "acTL") := by
  obtain ⟨type, data⟩ := c
  have fresh := fun h => not_yet (once h)
  simp only at fresh late
  unfold Info.chunk
  split
  · next is =>
    simp only at is; subst is
    have none' := fresh (by simp)
    left
    simp only [Info.after, find_append, find_cons, find_nil, none', Info.tables, colors_set]
    simp only [String.reduceEq, ite_true, ite_false, Option.or_none, Option.none_or]
    congr 2
    by_cases three : i.type = 3
    · simp [late three rfl]
    · cases find done "tRNS" with
      | none => simp
      | some t => simp only [colors_other three]; rw [colors_other (by rw [hidden_type]; exact three)]
  · next is =>
    simp only at is; subst is
    have none' := fresh (by simp)
    left
    simp only [Info.after, find_append, find_cons, find_nil, none', Info.tables, hidden_set]
    simp [pure, Except.pure]
  · next is =>
    simp only at is; subst is
    have none' := fresh (by simp)
    left
    simp [Info.after, find_append, find_cons, find_nil, none', Info.set, pure, Except.pure]
  · next is =>
    simp only at is; subst is
    have none' := fresh (by simp)
    left
    simp [Info.after, find_append, find_cons, find_nil, none', Info.set, standard, pure, Except.pure]
  · next is =>
    simp only at is; subst is
    have none' := fresh (by simp)
    left
    simp only [Info.after, find_append, find_cons, find_nil, none', Info.set, gammaOf]
    split <;> simp_all [pure, Except.pure]
  · next is =>
    simp only at is; subst is
    have none' := fresh (by simp)
    split
    · exact .inr ⟨rfl, rfl⟩
    · left; simp [Info.after, find_append, find_cons, find_nil, none', Info.set, pure, Except.pure]
  · next is =>
    simp only at is; subst is
    left; simp [Info.after, find_append, find_cons, find_nil, Info.set, pure, Except.pure]
  · next a b c d e f' g =>
    simp only at a b c d e f' g
    left; simp only [Info.after, find_append, find_cons, find_nil, ite_eq_right a, ite_eq_right b, ite_eq_right c, ite_eq_right d, ite_eq_right e, ite_eq_right f', ite_eq_right g, Option.or_none]; rfl

/-- The loop, up to the first chunk with image data -/
theorem follow_front {i : Info} (tail : List Chunk) (image : File) (front done : List Chunk)
    (plain : ∀ c ∈ front, c.type ≠ "IHDR" ∧ c.type ≠ "IDAT")
    (once : ∀ type ∈ ["gAMA", "iCCP", "sRGB", "PLTE", "tRNS", "acTL"], (done ++ front).countP (·.type == type) ≤ 1)
    (late : i.type = 3 → ∀ a b, done ++ front = a ++ b → (∃ data, b.head? = some ⟨"PLTE", data⟩) → find a "tRNS" = none) :
    (i.after done).follow (front ++ ⟨"IDAT", image⟩ :: tail) = (i.after (done ++ front)).follow (⟨"IDAT", image⟩ :: tail) ∨
      ((i.after done).follow (front ++ ⟨"IDAT", image⟩ :: tail) = .error 416 ∧ ∃ c ∈ front, c.type = "acTL") := by
  induction front generalizing done with
  | nil => left; simp
  | cons c front ih =>
    obtain ⟨no, neither⟩ := plain c (by simp)
    have step := chunk_step (i := i) (done := done) (rest := front) (c := c)
      (fun h => once c.type h)
      (fun three is => late three done (c :: front) rfl ⟨c.data, by obtain ⟨t, d⟩ := c; simp only at is; subst is; rfl⟩)
    rw [List.cons_append, Info.follow, ite_eq_right no, ite_eq_right neither]
    rcases step with ok | ⟨bad, is⟩
    · rw [ok]
      have next := ih (done ++ [c]) (fun d hd => plain d (by simp [hd])) (by simpa using once) (by simpa using late)
      simp only [List.append_assoc, List.singleton_append] at next
      rcases next with next | ⟨next, d, hd, is⟩
      · exact .inl next
      · exact .inr ⟨next, d, by simp [hd], is⟩
    · rw [bad]; exact .inr ⟨rfl, c, by simp, is⟩

/- ---- What the order means for a chunk that is looked for ---- -/

theorem ranks_in_order {cs a b : List Chunk} {c d : Chunk} {m n : Nat} (ok : InOrder cs) (split : cs = a ++ c :: b) (there : d ∈ b)
    (hc : rank (find cs "PLTE").isSome c.type = some m) (hd : rank (find cs "PLTE").isSome d.type = some n) : m ≤ n := by
  have ranks := ok.ranks
  generalize (find cs "PLTE").isSome = palette at ranks hc hd
  subst split
  rw [List.filterMap_append, List.filterMap_cons, hc] at ranks
  have behind := (List.pairwise_append.mp ranks).2.1
  exact List.rel_of_pairwise_cons behind (List.mem_filterMap.mpr ⟨d, there, hd⟩)

/-- The chunks in front of the image data. Each one that the reader looks at is there if the file has it. -/
structure Front (cs : List Chunk) (data : File) (front : List Chunk) (image : File) (tail : List Chunk) : Prop where
  all : cs = ⟨"IHDR", data⟩ :: front ++ ⟨"IDAT", image⟩ :: tail
  plain : ∀ c ∈ front, c.type ≠ "IHDR" ∧ c.type ≠ "IDAT"
  same : ∀ type ∈ ["gAMA", "iCCP", "sRGB", "PLTE", "tRNS"], find cs type = find front type
  late : ∀ a b, front = a ++ b → (∃ data, b.head? = some ⟨"PLTE", data⟩) → find a "tRNS" = none

theorem front_of {cs : List Chunk} (ok : InOrder cs) (image : ∃ c ∈ cs, c.type = "IDAT") : ∃ data front first tail, Front cs data front first tail := by
  obtain ⟨data, rest, whole, only⟩ := ok.first
  have there : (rest.find? (·.type == "IDAT")).isSome := by
    obtain ⟨c, hc, is⟩ := image
    rw [whole] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp at is
    · exact List.find?_isSome.mpr ⟨c, hc, by simpa using is⟩
  obtain ⟨⟨type, first⟩, found⟩ := Option.isSome_iff_exists.mp there
  obtain ⟨is, front, tail, parts, before⟩ := List.find?_eq_some_iff_append.mp found
  have is : type = "IDAT" := by simpa using is
  subst is
  have all : cs = ⟨"IHDR", data⟩ :: front ++ ⟨"IDAT", first⟩ :: tail := by rw [whole, parts]; rfl
  refine ⟨data, front, first, tail, all, fun c hc => ⟨only c (by rw [parts]; simp [hc]), by simpa using before c hc⟩, fun type ht => ?_, ?_⟩
  · have behind : find (⟨"IDAT", first⟩ :: tail) type = none := by
      refine find_none.mpr fun d hd same => ?_
      rcases List.mem_cons.mp hd with rfl | hd
      · simp only at same; subst same; simp at ht
      · have image : rank (find cs "PLTE").isSome "IDAT" = some 4 := rfl
        have small : ∃ n, n < 4 ∧ rank (find cs "PLTE").isSome d.type = some n := by
          rw [same]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl | rfl | rfl
          · exact ⟨1, by decide, rfl⟩
          · exact ⟨1, by decide, rfl⟩
          · exact ⟨1, by decide, rfl⟩
          · exact ⟨2, by decide, rfl⟩
          · cases (find cs "PLTE").isSome
            · exact ⟨1, by decide, rfl⟩
            · exact ⟨3, by decide, rfl⟩
        obtain ⟨n, less, small⟩ := small
        have := ranks_in_order ok all hd image small
        omega
    have other : ("IHDR" : String) ≠ type := by rintro rfl; simp at ht
    rw [all, find_append, find_cons, ite_eq_right other, behind, Option.or_none]
  · rintro a b parts' ⟨colors, head⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = ⟨"PLTE", colors⟩ :: b' := by
      cases b with
      | nil => simp at head
      | cons c b => simp only [List.head?_cons, Option.some.injEq] at head; exact ⟨b, by rw [head]⟩
    refine find_none.mpr fun d hd is => ?_
    obtain ⟨x, y, rfl⟩ := List.append_of_mem hd
    have all' : cs = (⟨"IHDR", data⟩ :: x) ++ d :: (y ++ ⟨"PLTE", colors⟩ :: b ++ ⟨"IDAT", first⟩ :: tail) := by
      rw [all, parts']; simp
    have palette : (find cs "PLTE").isSome = true := by
      cases none : find cs "PLTE" with
      | some _ => rfl
      | none => exact absurd rfl (find_none.mp none ⟨"PLTE", colors⟩ (by rw [all, parts']; simp))
    have := ranks_in_order (d := ⟨"PLTE", colors⟩) (m := 3) (n := 2) ok all' (by simp) (by rw [palette, is]; rfl) (by rw [palette]; rfl)
    omega

/- ---- The header ---- -/

theorem big32_of {f : File} {i n : Nat} (ok : big f i 4 = .ok n) : n = big32 f i := by
  simp only [big] at ok
  obtain ⟨a, ok1, ok⟩ := bind_ok.mp ok
  obtain ⟨b, ok2, ok1⟩ := bind_ok.mp ok1
  obtain ⟨c, ok3, ok2⟩ := bind_ok.mp ok2
  obtain ⟨d, ok4, ok3⟩ := bind_ok.mp ok3
  cases ok4
  obtain ⟨_, ok3⟩ := byte_ok.mp ok3
  obtain ⟨_, ok2⟩ := byte_ok.mp ok2
  obtain ⟨_, ok1⟩ := byte_ok.mp ok1
  obtain ⟨_, ok⟩ := byte_ok.mp ok
  cases pure_ok.mp ok3; cases pure_ok.mp ok2; cases pure_ok.mp ok1; cases pure_ok.mp ok
  unfold big32
  simp only [Nat.add_zero]
  omega

theorem number_of' {f : File} {i n : Nat} (ok : number f i = .ok n) : n = big32 f i := by
  unfold number at ok
  obtain ⟨k, eq, ok⟩ := bind_ok.mp ok
  obtain ⟨_, ok⟩ := rule_ok.mp ok
  cases pure_ok.mp ok
  exact big32_of eq

/-- What the reader knows behind the header -/
def Info.fresh (h : Header) (type : Nat) : Info :=
  let few := type = 0 ∧ h.depth < 8
  let gray (k : Nat) : Color := let v := (k * (255 / (2 ^ h.depth - 1))).toUInt8; ⟨v, v, v, 255⟩
  { w := h.w, h := h.h, depth := h.depth, type, interlaced := h.interlaced, alpha := type = 4 ∨ type = 6,
    entries := if few then 2 ^ h.depth else 0, table := if few then gray else fun _ => ⟨0, 0, 0, 255⟩ }

/-- The pairs of a type and a depth that are allowed -/
def Allowed (type : Nat) (h : Header) : Prop := ∃ depths, colorTypes.lookup type = some (h.type, depths) ∧ h.depth ∈ depths

theorem depths_of (t : Nat) : depthsOf t = ((colorTypes.lookup t).map (·.2)).getD [] := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
  | n + 7 => rfl

theorem begin_ok {data : File} {h : Header} (ok : header data = .ok h) (hw : h.w ≤ 16384) (hh : h.h ≤ 16384) :
    ∃ type, Allowed type h ∧ Info.begin data = .ok (Info.fresh h type) := by
  unfold header at ok
  obtain ⟨size, ok⟩ := rule_ok.mp ok
  have size : data.size = 13 := by simpa using size
  obtain ⟨w, ow, ok⟩ := bind_ok.mp ok
  obtain ⟨hgt, oh, ok⟩ := bind_ok.mp ok
  obtain ⟨sides, ok⟩ := rule_ok.mp ok
  obtain ⟨_, ok⟩ := byte_ok.mp ok
  obtain ⟨_, ok⟩ := byte_ok.mp ok
  cases found : colorTypes.lookup (data.get! 9).toNat with
  | none => rw [found] at ok; cases ok
  | some entry =>
    obtain ⟨type, depths⟩ := entry
    rw [found] at ok
    simp only at ok
    obtain ⟨fits, ok⟩ := rule_ok.mp ok
    obtain ⟨_, ok⟩ := byte_ok.mp ok
    obtain ⟨_, ok⟩ := rule_ok.mp ok
    obtain ⟨_, ok⟩ := byte_ok.mp ok
    obtain ⟨_, ok⟩ := rule_ok.mp ok
    obtain ⟨_, ok⟩ := byte_ok.mp ok
    obtain ⟨way, ok⟩ := rule_ok.mp ok
    cases pure_ok.mp ok
    refine ⟨(data.get! 9).toNat, ⟨depths, found, by simpa using fits⟩, ?_⟩
    have w' := number_of' ow
    have h' := number_of' oh
    subst w' h'
    simp only at hw hh
    simp only [Bool.and_eq_true, decide_eq_true_eq] at sides way
    have lace : decide ((data.get! 12).toNat % 2 = 1) = decide ((data.get! 12).toNat = 1) := by
      congr 1; exact propext ⟨fun _ => by omega, fun _ => by omega⟩
    unfold Info.begin Info.fresh
    generalize (data.get! 9).toNat = t at found
    generalize (data.get! 8).toNat = d at fits
    have good : depthsOf t = depths := by
      rw [depths_of, found]; rfl
    simp only [good, fits, lace]
    rw [ite_eq_right (by omega), ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl

/- ---- Both sides ---- -/

theorem after_nil {h : Header} {type : Nat} : (Info.fresh h type).after [] = Info.fresh h type := rfl

theorem set_same (i : Info) (g : Nat) (k : Bool) (p : Option File) (m r : Bool) :
    let j := i.set g k p m r
    j.w = i.w ∧ j.h = i.h ∧ j.depth = i.depth ∧ j.type = i.type ∧ j.interlaced = i.interlaced ∧ j.alpha = i.alpha ∧
      j.entries = i.entries ∧ j.table = i.table ∧ j.key = i.key ∧
      j.gamma = g ∧ j.known = k ∧ j.profile = p ∧ j.moving = m ∧ j.framed = r := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem allowed_cases {t : Nat} {h : Header} (ok : Allowed t h) :
    (t = 0 ∧ h.type = .gray ∧ h.depth ∈ [1, 2, 4, 8, 16]) ∨ (t = 2 ∧ h.type = .color ∧ h.depth ∈ [8, 16]) ∨
    (t = 3 ∧ h.type = .indexed ∧ h.depth ∈ [1, 2, 4, 8]) ∨ (t = 4 ∧ h.type = .grayAlpha ∧ h.depth ∈ [8, 16]) ∨
    (t = 6 ∧ h.type = .colorAlpha ∧ h.depth ∈ [8, 16]) := by
  obtain ⟨depths, found, fits⟩ := ok
  match t with
  | 0 => cases found' : h.type <;> rw [found'] at found <;> cases found <;> simp_all
  | 1 => cases found
  | 2 => cases found' : h.type <;> rw [found'] at found <;> cases found <;> simp_all
  | 3 => cases found' : h.type <;> rw [found'] at found <;> cases found <;> simp_all
  | 4 => cases found' : h.type <;> rw [found'] at found <;> cases found <;> simp_all
  | 5 => cases found
  | 6 => cases found' : h.type <;> rw [found'] at found <;> cases found <;> simp_all
  | n + 7 => cases found

/-- The parts of a look -/
theorem look_ok {h : Header} {cs : List Chunk} {l : Look} (ok : look h cs = .ok l) :
    l.header = h ∧
    (h.type = .indexed → ∃ colors, find cs "PLTE" = some colors ∧ Png.palette colors ((find cs "tRNS").getD .empty) = .ok l.palette) ∧
    (h.type ≠ .indexed → l.palette = #[]) ∧
    l.transparent = (find cs "tRNS").bind (transparent h) ∧
    (∃ p, (match find cs "iCCP" with | some iccp => Png.profile h iccp | none => pure none) = .ok p ∧
      l.exponent = if p.isSome then none else if (find cs "sRGB").any standard then none else (find cs "gAMA").bind exponent) := by
  have inner : ∀ palette : Array Color,
      (match find cs "iCCP" with
        | some iccp => do
          let profile ← Png.profile h iccp
          pure { header := h, palette, transparent := (find cs "tRNS").bind (transparent h), profile, exponent :=
            if profile.isSome then none else if (find cs "sRGB").any standard then none else (find cs "gAMA").bind exponent }
        | none => do
          let profile ← pure none
          pure { header := h, palette, transparent := (find cs "tRNS").bind (transparent h), profile, exponent :=
            if profile.isSome then none else if (find cs "sRGB").any standard then none else (find cs "gAMA").bind exponent } : Read Look) = .ok l →
      l.header = h ∧ l.palette = palette ∧ l.transparent = (find cs "tRNS").bind (transparent h) ∧
      (∃ p, (match find cs "iCCP" with | some iccp => Png.profile h iccp | none => pure none) = .ok p ∧
        l.exponent = if p.isSome then none else if (find cs "sRGB").any standard then none else (find cs "gAMA").bind exponent) := by
    intro palette ok
    cases found : find cs "iCCP" with
    | some iccp =>
      rw [found] at ok
      obtain ⟨p, op, ok⟩ := bind_ok.mp ok
      cases pure_ok.mp ok
      exact ⟨rfl, rfl, rfl, p, op, rfl⟩
    | none =>
      rw [found] at ok
      cases pure_ok.mp ok
      exact ⟨rfl, rfl, rfl, none, rfl, rfl⟩
  unfold look at ok
  cases type : h.type with
  | indexed =>
    rw [type] at ok
    cases found : find cs "PLTE" with
    | none => rw [found] at ok; cases ok
    | some colors =>
      rw [found] at ok
      obtain ⟨palette, op, ok⟩ := bind_ok.mp ok
      obtain ⟨a, b, c, d⟩ := inner palette ok
      exact ⟨a, fun _ => ⟨colors, rfl, by rw [b]; exact op⟩, fun other => absurd rfl other, c, d⟩
  | _ =>
    rw [type] at ok
    obtain ⟨a, b, c, d⟩ := inner #[] ok
    exact ⟨a, (fun other => by cases other), fun _ => b, c, d⟩

/-- 100000 times the gamma stands for the same exponent on both sides. -/
theorem gamma_same (gama : Option File) :
    (if gammaOf gama = 0 then none else some ((100000 : Rat) / (gammaOf gama * 2.2))) = gama.bind exponent := by
  cases gama with
  | none => rfl
  | some data =>
    have value : gammaOf (some data) = if data.size = 4 then usefulGamma (big32 data 0) else 0 := rfl
    generalize gammaOf (some data) = g at value
    simp only [Option.bind_some, exponent]
    by_cases size : data.size = 4
    · rw [ite_eq_left size] at value
      cases found : big data 0 4 with
      | error e => simp [big, byte, size, Bind.bind, Except.bind, pure, Except.pure] at found
      | ok n =>
        have is := big32_of found
        subst is
        unfold usefulGamma at value
        by_cases use : 1000 ≤ big32 data 0 ∧ big32 data 0 < 43182 ∨ 47847 < big32 data 0 ∧ big32 data 0 ≤ 10000000
        · rw [ite_eq_left use] at value
          subst value
          rw [ite_eq_right (by omega)]
          simp only
          rw [ite_eq_left ⟨size, by omega⟩]
        · rw [ite_eq_right use] at value
          subst value
          simp only
          rw [ite_eq_left trivial, ite_eq_right (by omega)]
    · rw [ite_eq_right size] at value
      subst value
      rw [ite_eq_left rfl]
      cases big data 0 4 with
      | error e => rfl
      | ok n => simp only; rw [ite_eq_right (fun h => size h.1)]

theorem power_same {h : Header} {l : Look} (i : Info) (iccp srgb gama : Option File) {p : Option File} {m r : Bool}
    (op : (match iccp with | some iccp => Png.profile h iccp | none => pure none) = .ok p)
    (ol : l.exponent = if p.isSome then none else if srgb.any standard then none else gama.bind exponent) :
    (i.set (gammaOf gama) (srgb.any standard) iccp m r).power h = l.exponent := by
  have counts : (iccp.any fun iccp => ((Png.profile h iccp).toOption.bind id).isSome) = p.isSome := by
    cases iccp with
    | none => cases op; rfl
    | some data => simp only at op; simp only [Option.any_some, op]; rfl
  rw [ol]
  show (let gamma := if (srgb.any standard = true ∨ (iccp.any fun iccp => ((Png.profile h iccp).toOption.bind id).isSome) = true) then 0 else gammaOf gama
    if gamma = 0 then none else some ((100000 : Rat) / (gamma * 2.2))) = _
  rw [counts]
  cases p.isSome with
  | true => simp
  | false =>
    cases srgb.any standard with
    | true => simp
    | false => simpa using gamma_same gama

/-- What a picture with a palette has in its table -/
theorem indexed_shows {h : Header} {colors : File} {alphas : Option File} {table : Array Color} (type : h.type = .indexed)
    (ok : Png.palette colors (alphas.getD .empty) = .ok table) :
    let j := (Info.fresh h 3).tables (some colors) alphas
    j.entries ≠ 0 ∧ (∀ k, k < 2 ^ h.depth → j.table k = table[k]?.getD ⟨0, 0, 0, 255⟩) ∧ (j.alpha = false → ∀ c ∈ table, c.a = 255) := by
  unfold Png.palette at ok
  obtain ⟨sizes, ok⟩ := rule_ok.mp ok
  obtain ⟨fewer, ok⟩ := rule_ok.mp ok
  cases pure_ok.mp ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at sizes fewer
  have some' : min (colors.size / 3) (2 ^ h.depth) ≠ 0 := by
    have : 0 < 2 ^ h.depth := Nat.two_pow_pos _
    omega
  have plain : ∀ alpha : Nat → UInt8, ∀ k, k < 2 ^ h.depth →
      (if k < min (colors.size / 3) (2 ^ h.depth) then (⟨colors.get! (3 * k), colors.get! (3 * k + 1), colors.get! (3 * k + 2), alpha k⟩ : Color) else ⟨0, 0, 0, 255⟩) =
      ((Array.ofFn fun i : Fin (colors.size / 3) => (⟨colors.get! (3 * i), colors.get! (3 * i + 1), colors.get! (3 * i + 2), alpha i⟩ : Color))[k]?).getD ⟨0, 0, 0, 255⟩ := by
    intro alpha k hk
    rw [Array.getElem?_ofFn]
    by_cases inside : k < colors.size / 3
    · rw [ite_eq_left (by omega), dite_eq_left inside]; rfl
    · rw [ite_eq_right (by omega), dite_eq_right inside]; rfl
  have none' (empty : ∀ i, ¬i < (alphas.getD .empty).size) : ∀ c ∈ (Array.ofFn fun i : Fin (colors.size / 3) =>
      (⟨colors.get! (3 * i), colors.get! (3 * i + 1), colors.get! (3 * i + 2), if i < (alphas.getD .empty).size then (alphas.getD .empty).get! i else 255⟩ : Color)), c.a = 255 := by
    intro c hc
    obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp hc
    simp only [ite_eq_right (empty _)]
  have tabled : (Info.fresh h 3).colors colors = { Info.fresh h 3 with
      entries := min (colors.size / 3) (2 ^ h.depth)
      table := fun k => if k < min (colors.size / 3) (2 ^ h.depth) then ⟨colors.get! (3 * k), colors.get! (3 * k + 1), colors.get! (3 * k + 2), 255⟩ else ⟨0, 0, 0, 255⟩ } := by
    unfold Info.colors; rw [ite_eq_right (by simp [Info.fresh])]; rfl
  have opaque' (empty : (alphas.getD .empty).size = 0) (k : Nat) (hk : k < 2 ^ h.depth) := plain (fun i => if i < (alphas.getD .empty).size then (alphas.getD .empty).get! i else 255) k hk
  simp only [Info.tables, tabled]
  cases alphas with
  | none =>
    refine ⟨some', fun k hk => ?_, fun _ => none' (fun i => by simp)⟩
    rw [← plain (fun i => if i < ((none : Option File).getD .empty).size then ((none : Option File).getD .empty).get! i else 255) k hk]
    simp
  | some a =>
    simp only [Option.getD_some] at fewer none' plain ⊢
    unfold Info.hidden
    simp only [Info.fresh]
    by_cases empty : a.size = 0
    · rw [ite_eq_left (by simp [empty])]
      refine ⟨some', fun k hk => ?_, fun _ => none' (fun i => by omega)⟩
      rw [← plain (fun i => if i < a.size then a.get! i else 255) k hk]
      simp [empty]
    · rw [ite_eq_right (by simp [empty]), ite_eq_left trivial]
      refine ⟨some', fun k hk => ?_, fun no => by cases no⟩
      rw [← plain (fun i => if i < a.size then a.get! i else 255) k hk]
      simp only
      by_cases inside : k < min (colors.size / 3) (2 ^ h.depth)
      · by_cases has : k < a.size
        · rw [ite_eq_left ⟨has, inside⟩, ite_eq_left inside, ite_eq_left inside, ite_eq_left has]
        · rw [ite_eq_right (fun both => has both.1), ite_eq_left inside, ite_eq_left inside, ite_eq_right has]
      · rw [ite_eq_right (fun both => inside both.2), ite_eq_right inside, ite_eq_right inside]

/-- Few levels of gray -/
theorem grays_show {h : Header} (alphas : Option File) (type : h.type = .gray) (depth : h.depth = 1 ∨ h.depth = 2 ∨ h.depth = 4) :
    let j := match alphas with | some data => (Info.fresh h 0).hidden data | none => Info.fresh h 0
    j.key = none ∧ (∀ k, k < 2 ^ h.depth → let v := (k * (255 / (2 ^ h.depth - 1))).toUInt8
      j.table k = ⟨v, v, v, if alphas.bind (transparent h) = some [k] then 0 else 255⟩) ∧
    (j.alpha = false → alphas.bind (transparent h) = none) := by
  have small : h.depth < 8 := by omega
  have one : 2 ^ h.depth ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos _)
  cases alphas with
  | none => exact ⟨rfl, fun k _ => by simp [Info.fresh, small], fun _ => rfl⟩
  | some a =>
    simp only [Option.bind_some, transparent, type, ColorType.samples, true_or, true_and]
    unfold Info.hidden
    simp only [Info.fresh, small, and_self, ite_true]
    by_cases size : a.size = 2
    · rw [ite_eq_right (by simp [size]), ite_eq_right (by decide), ite_eq_left one, ite_eq_left (by omega)]
      refine ⟨rfl, fun k hk => ?_, fun no => by cases no⟩
      have same : (256 * (a.get! 0).toNat + (a.get! 1).toNat) % 2 ^ h.depth = (a.get! 1).toNat % 2 ^ h.depth := by
        rcases depth with d | d | d <;> rw [d] <;> omega
      simp only [List.range_one, List.map_cons, List.map_nil, Nat.mul_zero, Nat.zero_add, same, Option.some.injEq, List.cons.injEq, and_true]
      by_cases is : k = (a.get! 1).toNat % 2 ^ h.depth
      · rw [ite_eq_left is, ite_eq_left is.symm]
      · rw [ite_eq_right is, ite_eq_right (fun e => is e.symm)]
    · rw [ite_eq_left (by simp [size]), ite_eq_right (by omega)]
      exact ⟨rfl, fun k _ => by simp, fun _ => rfl⟩

/-- All pictures without a table -/
theorem others_show {h : Header} {t : Nat} (alphas : Option File) (allowed : Allowed t h) (other : h.type ≠ .indexed) (more : ¬(h.type = .gray ∧ h.depth < 8)) :
    let j := match alphas with | some data => (Info.fresh h t).hidden data | none => Info.fresh h t
    j.entries = 0 ∧ j.key = alphas.bind (transparent h) ∧ (j.alpha = false → alphas.bind (transparent h) = none ∧ h.type ≠ .grayAlpha ∧ h.type ≠ .colorAlpha) := by
  rcases allowed_cases allowed with ⟨rfl, type, depth⟩ | ⟨rfl, type, depth⟩ | ⟨rfl, type, depth⟩ | ⟨rfl, type, depth⟩ | ⟨rfl, type, depth⟩
  · have large : ¬h.depth < 8 := fun small => more ⟨type, small⟩
    have two : h.depth = 8 ∨ h.depth = 16 := by simp at depth; omega
    cases alphas with
    | none => simp [Info.fresh, large, type]
    | some a =>
      simp only [Option.bind_some, transparent, type, ColorType.samples, true_or, true_and]
      unfold Info.hidden
      simp only [Info.fresh, large, and_false, ite_false]
      by_cases size : a.size = 2
      · rw [ite_eq_right (by simp [size]), ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_left (by omega)]
        have low := (a.get! 1).toNat_lt
        have high := (a.get! 0).toNat_lt
        rcases two with d | d <;> simp [d, size] <;> omega
      · rw [ite_eq_left (by simp [size]), ite_eq_right (by omega)]; simp
  · have two : h.depth = 8 ∨ h.depth = 16 := by simpa using depth
    cases alphas with
    | none => simp [Info.fresh, type]
    | some a =>
      simp only [Option.bind_some, transparent, type, ColorType.samples, or_true, true_and]
      unfold Info.hidden
      simp only [Info.fresh]
      by_cases size : a.size = 6
      · have six : a.size = 2 * 3 := size
        rw [ite_eq_right (by simp [size]), ite_eq_right (by decide), ite_eq_right (by simp), ite_eq_left six]
        have b0 := (a.get! 0).toNat_lt; have b1 := (a.get! 1).toNat_lt; have b2 := (a.get! 2).toNat_lt
        have b3 := (a.get! 3).toNat_lt; have b4 := (a.get! 4).toNat_lt; have b5 := (a.get! 5).toNat_lt
        rcases two with d | d <;> simp [d, size, List.range_succ] <;> omega
      · have six : ¬a.size = 2 * 3 := size
        rw [ite_eq_left (by simp [size]), ite_eq_right six]; simp
  · exact absurd type other
  · cases alphas with
    | none => simp [Info.fresh]
    | some a => simp [Info.hidden, Info.fresh, transparent, type]
  · cases alphas with
    | none => simp [Info.fresh]
    | some a => simp [Info.hidden, Info.fresh, transparent, type]

theorem info_statement : InfoStatement := by
  intro cs h l ord image head known hw hh
  have ok := in_order ord
  obtain ⟨data, front, first, tail, F⟩ := front_of ok image
  have ihdr : find cs "IHDR" = some data := by rw [F.all, List.cons_append, find_cons, ite_eq_left rfl]
  rw [ihdr] at head
  change header data = .ok h at head
  obtain ⟨t, allowed, begins⟩ := begin_ok head hw hh
  obtain ⟨isHeader, plte, noTable, hidden, p, op, power⟩ := look_ok known
  have acts : (find front "acTL").isSome → (find (cs.takeWhile (·.type ≠ "IDAT")) "acTL").isSome := by
    intro there
    rw [F.all, List.takeWhile_append_of_pos (by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simp
      · simpa using (F.plain c hc).2), List.cons_append, find_cons, ite_eq_right (by simp), find_append]
    simp [there]
  have reads : readInfo cs = (Info.fresh h t).follow (front ++ ⟨"IDAT", first⟩ :: tail) := by
    rw [F.all]
    simp only [readInfo, List.cons_append, ite_true, begins]
    rfl
  have loop := follow_front (i := Info.fresh h t) tail first front [] F.plain
    (fun type ht => by
      have whole := ok.once type (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      rw [F.all, List.countP_append, List.countP_cons] at whole
      rw [List.nil_append]
      omega)
    (fun _ a b parts => F.late a b (by simpa using parts))
  rw [after_nil, List.nil_append] at loop
  rcases loop with loop | ⟨loop, c, hc, is⟩
  case inr =>
    rw [reads, loop]
    refine ⟨rfl, acts ?_⟩
    cases none : find front "acTL" with
    | some _ => rfl
    | none => exact absurd is (find_none.mp none c hc)
  rw [reads, loop]
  have gama := F.same "gAMA" (by simp)
  have iccp := F.same "iCCP" (by simp)
  have srgb := F.same "sRGB" (by simp)
  have colors := F.same "PLTE" (by simp)
  have trns := F.same "tRNS" (by simp)
  rw [iccp] at op
  rw [srgb, gama] at power
  rw [colors, trns] at plte
  rw [trns] at hidden
  have power := power_same ((Info.fresh h t).tables (find front "PLTE") (find front "tRNS")) (find front "iCCP") (find front "sRGB") (find front "gAMA")
    (m := (find front "acTL").isSome) (r := (find front "fcTL").isSome) op power
  have moving : ((Info.fresh h t).after front).moving = (find front "acTL").isSome := rfl
  change ((Info.fresh h t).after front).power h = l.exponent at power
  -- What the table and the key are
  have shows : (t = 3 → ((Info.fresh h t).after front).entries ≠ 0) ∧ ((Info.fresh h t).after front).type = t ∧ ((Info.fresh h t).after front).Shows l := by
    have sides : ∀ (P T : Option File), let j := (Info.fresh h t).tables P T
        j.w = h.w ∧ j.h = h.h ∧ j.depth = h.depth ∧ j.interlaced = h.interlaced ∧ j.type = t := by
      intro P T
      cases P <;> cases T <;> simp only [Info.tables, Info.colors, Info.hidden] <;> (repeat' split) <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨w', h', depth', lace', type'⟩ := sides (find front "PLTE") (find front "tRNS")
    have kind : (colorTypes.lookup t).map Prod.fst = some l.header.type := by
      obtain ⟨depths, found, _⟩ := allowed
      rw [found, isHeader]; rfl
    have kind' : (colorTypes.lookup ((Info.fresh h t).after front).type).map Prod.fst = some l.header.type := by
      have same : ((Info.fresh h t).after front).type = t := type'
      rw [same]; exact kind
    by_cases indexed : h.type = .indexed
    · obtain ⟨table, found, made⟩ := plte indexed
      have three : t = 3 := by
        rcases allowed_cases allowed with ⟨_, type, _⟩ | ⟨_, type, _⟩ | ⟨is, _, _⟩ | ⟨_, type, _⟩ | ⟨_, type, _⟩
        · rw [indexed] at type; cases type
        · rw [indexed] at type; cases type
        · exact is
        · rw [indexed] at type; cases type
        · rw [indexed] at type; cases type
      subst three
      obtain ⟨some', right, solid⟩ := indexed_shows indexed made
      have none' : l.transparent = none := by
        rw [hidden]; cases find front "tRNS" <;> simp [transparent, indexed]
      rw [← found] at some' right solid
      refine ⟨fun _ => some', type', ⟨⟨by rw [isHeader]; exact w', by rw [isHeader]; exact h', by rw [isHeader]; exact depth', by rw [isHeader]; exact lace'⟩,
        kind', fun _ k hk => right k (by rw [← depth']; exact hk), ?_, ?_, ?_, by rw [isHeader]; exact power⟩⟩
      · intro gray; rw [isHeader, indexed] at gray; cases gray
      · intro other; rw [isHeader] at other; exact absurd indexed other
      · intro no; exact ⟨none', solid no, by rw [isHeader, indexed]; exact ⟨by decide, by decide⟩⟩
    · have notThree : t ≠ 3 := by
        rintro rfl
        rcases allowed_cases allowed with ⟨is, _, _⟩ | ⟨is, _, _⟩ | ⟨_, type, _⟩ | ⟨is, _, _⟩ | ⟨is, _, _⟩
        · cases is
        · cases is
        · exact indexed type
        · cases is
        · cases is
      have noColors : ∀ T, (Info.fresh h t).tables (find front "PLTE") T = match T with | some data => (Info.fresh h t).hidden data | none => Info.fresh h t := by
        intro T
        cases find front "PLTE" with
        | none => cases T <;> rfl
        | some data => simp only [Info.tables]; rw [colors_other (i := Info.fresh h t) notThree]
      have empty := noTable indexed
      by_cases few : h.type = .gray ∧ h.depth < 8
      · have zero : t = 0 := by
          rcases allowed_cases allowed with ⟨is, _, _⟩ | ⟨_, type, _⟩ | ⟨_, type, _⟩ | ⟨_, type, _⟩ | ⟨_, type, _⟩
          · exact is
          · rw [few.1] at type; cases type
          · rw [few.1] at type; cases type
          · rw [few.1] at type; cases type
          · rw [few.1] at type; cases type
        have depths : h.depth = 1 ∨ h.depth = 2 ∨ h.depth = 4 := by
          rcases allowed_cases allowed with ⟨_, _, d⟩ | ⟨_, type, _⟩ | ⟨_, type, _⟩ | ⟨_, type, _⟩ | ⟨_, type, _⟩
          · have := few.2; simp at d; omega
          · rw [few.1] at type; cases type
          · rw [few.1] at type; cases type
          · rw [few.1] at type; cases type
          · rw [few.1] at type; cases type
        subst zero
        obtain ⟨key, right, solid⟩ := grays_show (find front "tRNS") few.1 depths
        rw [← noColors] at key right solid
        refine ⟨fun is => absurd is notThree, type', ⟨⟨by rw [isHeader]; exact w', by rw [isHeader]; exact h', by rw [isHeader]; exact depth', by rw [isHeader]; exact lace'⟩,
          kind', ?_, ?_, ?_, ?_, by rw [isHeader]; exact power⟩⟩
        · intro is; rw [isHeader] at is; exact absurd is indexed
        · intro _ _
          refine ⟨key, ?_⟩
          have depth'' : ((Info.fresh h 0).after front).depth = h.depth := depth'
          rw [depth'', hidden]
          exact right
        · intro _ more; exact absurd ⟨by rw [isHeader]; exact few.1, by have : ((Info.fresh h 0).after front).depth = h.depth := depth'; rw [this]; exact few.2⟩ more
        · intro no
          exact ⟨by rw [hidden]; exact solid no, by rw [empty]; simp, by rw [isHeader, few.1]; exact ⟨by decide, by decide⟩⟩
      · obtain ⟨entries, key, solid⟩ := others_show (find front "tRNS") allowed indexed few
        rw [← noColors] at entries key solid
        have depth'' : ((Info.fresh h t).after front).depth = h.depth := depth'
        refine ⟨fun is => absurd is notThree, type', ⟨⟨by rw [isHeader]; exact w', by rw [isHeader]; exact h', by rw [isHeader]; exact depth', by rw [isHeader]; exact lace'⟩,
          kind', ?_, ?_, ?_, ?_, by rw [isHeader]; exact power⟩⟩
        · intro is; rw [isHeader] at is; exact absurd is indexed
        · intro gray small; rw [isHeader] at gray; rw [depth''] at small; exact absurd ⟨gray, small⟩ few
        · intro _ _; exact ⟨entries, by rw [hidden]; exact key⟩
        · intro no
          obtain ⟨a, b, c⟩ := solid no
          exact ⟨by rw [hidden]; exact a, by rw [empty]; simp, by rw [isHeader]; exact ⟨b, c⟩⟩
  obtain ⟨table, type, shows⟩ := shows
  rw [Info.follow, ite_eq_right (by simp), ite_eq_left rfl, type, ite_eq_right (fun both => table both.1 both.2)]
  by_cases still : ((Info.fresh h t).after front).moving ∧ ¬((Info.fresh h t).after front).framed
  · rw [ite_eq_left still]
    exact ⟨rfl, acts (by rw [← moving]; exact still.1)⟩
  · rw [ite_eq_right still]
    exact shows

/-- info: 'Kotsubu.Spec.Png.Places.info_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms info_statement

end Kotsubu.Spec.Png.Places
