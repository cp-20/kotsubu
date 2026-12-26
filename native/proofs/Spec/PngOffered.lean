import Spec.PngInflated

/-! # The parts of the file that the decompressor gets

The data of a picture is cut into IDAT chunks, anywhere. The reader goes from chunk to chunk and
gives the decompressor what there is of each one. A file can arrive in pieces, so a chunk can be
there only in part. `Offers` has these steps, and `offered` proves that the decompressor gets
the stream of the definition, from the first byte on, without gaps. -/

namespace Kotsubu.Spec.Png.Places

/-- The length of the chunk at this place, and whether it has image data -/
def lengthAt (f : File) (at' : Nat) : Nat := (big f at' 4).toOption.getD 0
def typeAt (f : File) (at' : Nat) (type : String) : Bool := hasAt f (at' + 4) (ascii type)

/-- The reader is at the chunk at this place. The decompressor has `fed` bytes of its data, and
    `got` is everything that it has. -/
inductive Offers (f : File) : (at' fed : Nat) → (got : File) → Prop where
  | start : Offers f 8 0 .empty
  /-- The chunk has `size` bytes up to now, and the decompressor gets those that are new. -/
  | data {at' fed got} (size : Nat) (before : Offers f at' fed got) (image : typeAt f at' "IDAT" = true)
      (new : fed ≤ size) (inside : size ≤ lengthAt f at') :
    Offers f at' size (got ++ f.extract (at' + 8 + fed) (at' + 8 + size))
  /-- The next chunk. Nothing of this one is left if it has image data. -/
  | next {at' fed got} (before : Offers f at' fed got) (goes : typeAt f at' "IEND" = false)
      (all : typeAt f at' "IDAT" = true → fed = lengthAt f at') :
    Offers f (at' + 12 + lengthAt f at') 0 got

/-- If the file has the chunks `cs`, the decompressor gets the first bytes of their image data. When
    the reader is at the last chunk, these are all. -/
def OffersStatement : Prop :=
  ∀ (f : File) (cs : List Chunk) (at' fed : Nat) (got : File),
    chunks f f.size 8 = .ok cs → Offers f at' fed got →
      (∃ rest, got ++ rest = join cs "IDAT") ∧ (typeAt f at' "IEND" = true → got = join cs "IDAT")

/- ---- An example ---- -/

/-- A chunk with this data -/
private def chunkOf (type : String) (data : List UInt8) : List UInt8 :=
  let named := type.toUTF8.toList ++ data
  let four (n : Nat) := [(n / 2 ^ 24).toUInt8, (n / 2 ^ 16).toUInt8, (n / 2 ^ 8).toUInt8, n.toUInt8]
  four data.length ++ named ++ four (crc ⟨named.toArray⟩)

/-- Three chunks with image data, one of them empty, and one with text in front -/
private def example' : File := ⟨(List.replicate 8 0 ++ chunkOf "tEXt" [9] ++ chunkOf "IDAT" [1, 2, 3] ++
  chunkOf "IDAT" [] ++ chunkOf "IDAT" [4, 5] ++ chunkOf "IEND" []).toArray⟩

/-- Everything that a reader offers which gets the first `have'` bytes of the file, and then all of it. It
    starts again at the chunk where it was. If it forgets that, it begins with the first byte. -/
private def walk (f : File) (forgets : Bool) (have' : Nat) : (steps at' fed : Nat) → (got : List UInt8) → List UInt8
  | 0, _, _, got => got
  | steps + 1, at', fed, got =>
    let n := lengthAt f at'
    let size := min n (have' - at' - 8)
    let got := if typeAt f at' "IDAT" then got ++ (f.extract (at' + 8 + fed) (at' + 8 + size)).toList else got
    if have' < at' + 12 + n then walk f forgets f.size steps at' (if forgets then 0 else size) got
    else if typeAt f at' "IEND" then got
    else walk f forgets have' steps (at' + 12 + n) 0 got

private def joined : List UInt8 := ((chunks example' example'.size 8).toOption.map fun cs => (join cs "IDAT").toList).getD []

#guard joined == [1, 2, 3, 4, 5]
-- The first piece can end anywhere behind the start of a chunk with image data.
#guard (List.range' 33 (example'.size - 33)).all fun n => walk example' false n 9 8 0 [] == joined
-- After 31 bytes, the first two bytes of the image data are there. They must not be offered twice.
#guard walk example' true (8 + 13 + 8 + 2 + 4) 9 8 0 [] != joined

/- ---- One chunk ---- -/

open ReadFacts

theorem number_of {f : File} {i n : Nat} (ok : number f i = .ok n) : n = lengthAt f i := by
  unfold number at ok
  obtain ⟨k, eq, ok⟩ := bind_ok.mp ok
  obtain ⟨_, ok⟩ := rule_ok.mp ok
  cases pure_ok.mp ok
  simp [lengthAt, eq, Except.toOption]

/-- Four bytes are these letters if their numbers are the same. -/
theorem letters {a b c d : UInt8} {type : String} :
    String.ofList ([a, b, c, d].map fun b => Char.ofNat b.toNat) = type ↔ [a.toNat, b.toNat, c.toNat, d.toNat] = ascii type := by
  have back (b : UInt8) : (Char.ofNat b.toNat).toNat = b.toNat := by
    have valid : b.toNat.isValidChar := .inl (by have := b.toNat_lt; omega)
    rw [Char.ofNat, dite_eq_left valid]; rfl
  constructor
  · rintro rfl
    simp [ascii, back]
  · intro same
    have h := congrArg (List.map Char.ofNat) same
    simp only [ascii, List.map_map] at h
    rw [show (Char.ofNat ∘ Char.toNat) = id from funext Char.ofNat_toNat, List.map_id] at h
    apply String.toList_inj.mp
    rw [String.toList_ofList, ← h]
    rfl

theorem four_listed {g : ByteArray} (size : g.size = 4) : g.toList = [g.get! 0, g.get! 1, g.get! 2, g.get! 3] := by
  unfold ByteArray.toList
  iterate 5 (unfold ByteArray.toList.loop; simp only [size])
  simp

theorem four_bytes {f : File} {i : Nat} (inside : i + 4 ≤ f.size) :
    (f.extract i (i + 4)).toList = [f.get! i, f.get! (i + 1), f.get! (i + 2), f.get! (i + 3)] := by
  have size : (f.extract i (i + 4)).size = 4 := by rw [ByteArray.size_extract]; omega
  have same (k : Nat) (h : k < 4) : (f.extract i (i + 4)).get! k = f.get! (i + k) := by
    rw [get_at (by omega), get_at (by omega), ByteArray.getElem_extract]
  rw [four_listed size, same 0 (by omega), same 1 (by omega), same 2 (by omega), same 3 (by omega)]
  rfl

/-- What a chunk of the definition has -/
theorem chunk_of {f : File} {i : Nat} {c : Chunk} (ok : chunk f i = .ok c) :
    c.data = f.extract (i + 8) (i + 8 + lengthAt f i) ∧ i + 12 + lengthAt f i ≤ f.size ∧
      ∀ type, (ascii type).length = 4 → (c.type = type ↔ typeAt f i type = true) := by
  unfold chunk at ok
  obtain ⟨n, length, ok⟩ := bind_ok.mp ok
  obtain rfl := number_of length
  obtain ⟨name, ok⟩ := part_ok.mp ok
  obtain ⟨inside, ok⟩ := part_ok.mp ok
  obtain ⟨_, ok⟩ := rule_ok.mp ok
  obtain ⟨sum, there, ok⟩ := bind_ok.mp ok
  obtain ⟨_, ok⟩ := part_ok.mp ok
  obtain ⟨_, ok⟩ := rule_ok.mp ok
  cases pure_ok.mp ok
  have behind : i + 8 + lengthAt f i + 4 ≤ f.size := by
    simp only [big] at there
    obtain ⟨_, _, there⟩ := bind_ok.mp there
    obtain ⟨last, _⟩ := byte_ok.mp there
    omega
  refine ⟨rfl, by omega, fun type size => ?_⟩
  rw [show i + 4 + 4 = (i + 4) + 4 from rfl, four_bytes name, letters]
  obtain ⟨a, b, c, d, eq⟩ : ∃ a b c d, ascii type = [a, b, c, d] := by
    match ascii type, size with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  simp [typeAt, hasAt, eq, List.zipIdx, name]

/- ---- All chunks ---- -/

theorem join_nil (type : String) : join [] type = .empty := rfl

theorem joins (cs : List Chunk) (type : String) (first : ByteArray) :
    (cs.filter (·.type == type)).foldl (fun all c => all ++ c.data) first = first ++ join cs type := by
  unfold join
  generalize cs.filter (·.type == type) = rest
  induction rest generalizing first with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (.empty ++ c.data)]
    simp [ByteArray.append_assoc]

theorem join_cons (c : Chunk) (cs : List Chunk) (type : String) :
    join (c :: cs) type = (if c.type = type then c.data else .empty) ++ join cs type := by
  by_cases h : c.type = type
  · rw [join, List.filter_cons]; simp [h, joins]
  · rw [join, List.filter_cons]; simp [h, join]

/-- Where the reader is among the chunks: `before` is what those in front of this one have. -/
structure At (f : File) (cs : List Chunk) (at' fed : Nat) (got : File) : Prop where
  here : ∃ steps rest before, chunks f steps at' = .ok rest ∧ join cs "IDAT" = before ++ join rest "IDAT" ∧
    got = before ++ f.extract (at' + 8) (at' + 8 + fed)
  inside : fed ≤ lengthAt f at'
  other : typeAt f at' "IDAT" = false → fed = 0

theorem head_of {f : File} {steps i : Nat} {cs : List Chunk} (ok : chunks f steps i = .ok cs) :
    ∃ c steps' , chunk f i = .ok c ∧ (c.type = "IEND" ∧ cs = [c] ∨
      c.type ≠ "IEND" ∧ ∃ rest, cs = c :: rest ∧ chunks f steps' (i + 12 + c.data.size) = .ok rest) := by
  cases steps with
  | zero => cases ok
  | succ steps =>
    rw [chunks] at ok
    obtain ⟨c, one, ok⟩ := bind_ok.mp ok
    refine ⟨c, steps, one, ?_⟩
    split at ok
    · next last => cases pure_ok.mp ok; exact .inl ⟨last, rfl⟩
    · next more =>
      obtain ⟨rest, found, ok⟩ := bind_ok.mp ok
      cases pure_ok.mp ok
      exact .inr ⟨more, rest, rfl, found⟩

theorem extract_all {f : File} {i n : Nat} (inside : i + n ≤ f.size) : (f.extract i (i + n)).size = n := by
  rw [ByteArray.size_extract]; omega

theorem extract_two (f : File) {i a b : Nat} (le : a ≤ b) : f.extract i (i + a) ++ f.extract (i + a) (i + b) = f.extract i (i + b) := by
  rw [ByteArray.extract_append_extract]; congr 1 <;> omega

theorem reached {f : File} {cs : List Chunk} (all : chunks f f.size 8 = .ok cs) {at' fed : Nat} {got : File}
    (offers : Offers f at' fed got) : At f cs at' fed got := by
  induction offers with
  | start => exact ⟨⟨f.size, cs, .empty, all, by simp, by simp⟩, Nat.zero_le _, fun _ => rfl⟩
  | data size _ image new inside ih =>
    obtain ⟨⟨steps, rest, before, ok, joined, rfl⟩, _, _⟩ := ih
    refine ⟨⟨steps, rest, before, ok, joined, ?_⟩, inside, fun no => by rw [image] at no; cases no⟩
    rw [ByteArray.append_assoc, extract_two f new]
  | @next at' fed got _ goes all' ih =>
    obtain ⟨⟨steps, rest, before, ok, joined, rfl⟩, inside, other⟩ := ih
    obtain ⟨c, steps', one, last | ⟨_, rest', rfl, more⟩⟩ := head_of ok
    · have := ((chunk_of one).2.2 "IEND" rfl).mp last.1
      rw [goes] at this; cases this
    · obtain ⟨data, fits, type⟩ := chunk_of one
      have size : c.data.size = lengthAt f at' := by rw [data]; exact extract_all (by omega)
      rw [size] at more
      refine ⟨⟨steps', rest', before ++ f.extract (at' + 8) (at' + 8 + fed), more, ?_, by simp⟩, Nat.zero_le _, fun _ => rfl⟩
      rw [joined, join_cons, ByteArray.append_assoc]
      congr 2
      by_cases image : typeAt f at' "IDAT" = true
      · rw [ite_eq_left ((type "IDAT" rfl).mpr image), all' image, data]
      · rw [ite_eq_right (fun h => image ((type "IDAT" rfl).mp h)), other (by simpa using image)]; simp

theorem offered : OffersStatement := by
  intro f cs at' fed got all offers
  obtain ⟨⟨steps, rest, before, ok, joined, rfl⟩, inside, other⟩ := reached all offers
  obtain ⟨c, steps', one, more⟩ := head_of ok
  obtain ⟨data, fits, type⟩ := chunk_of one
  obtain ⟨tail, eq⟩ : ∃ tail, rest = c :: tail := by
    rcases more with ⟨_, rfl⟩ | ⟨_, tail, rfl, _⟩
    · exact ⟨[], rfl⟩
    · exact ⟨tail, rfl⟩
  constructor
  · rw [joined, eq, join_cons]
    by_cases image : typeAt f at' "IDAT" = true
    · refine ⟨f.extract (at' + 8 + fed) (at' + 8 + lengthAt f at') ++ join tail "IDAT", ?_⟩
      rw [ite_eq_left ((type "IDAT" rfl).mpr image), data, ByteArray.append_assoc, ← ByteArray.append_assoc (a := f.extract _ _), extract_two f inside]
    · refine ⟨join tail "IDAT", ?_⟩
      rw [ite_eq_right (fun h => image ((type "IDAT" rfl).mp h)), other (by simpa using image)]; simp
  · intro last
    have ends := (type "IEND" rfl).mpr last
    have no : ¬typeAt f at' "IDAT" = true := fun h => by
      have := (type "IDAT" rfl).mpr h
      rw [ends] at this; exact absurd this (by decide)
    rcases more with ⟨_, rfl⟩ | ⟨goes, _⟩
    · rw [joined, join_cons, ite_eq_right (fun h => no ((type "IDAT" rfl).mp h)), other (by simpa using no)]
      simp [join_nil]
    · exact absurd ends goes

/-- info: 'Kotsubu.Spec.Png.Places.offered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms offered

/- ---- From the file to the rows ---- -/

/-- For every valid file, in whatever pieces it arrives: with the data that the reader offers, the
    rows are those of the definition, and there is no reason to refuse the data or to wait behind
    the last chunk. -/
theorem from_file {f got : File} {cs : List Chunk} {l : Look} {image : Image} {w h at' fed : Nat} {plain direct : Bool}
    {parts : Parts} {m : Machine} {s : Streams.State} (resizing : Bool)
    (all : chunks f f.size 8 = .ok cs) (ok : l.image w h (join cs "IDAT") = .ok image)
    (offers : Offers f at' fed got) (calls : Streams.Calls got s parts)
    (run : Machine.Run w h (l.header.type.samples * l.header.depth) plain direct (passes l.header.interlaced) parts m) :
    (m.finished w h (l.header.type.samples * l.header.depth) plain →
      (∀ x y, x < w → y < h →
        ((m.result plain).filter (writesAt ⟨w, h, l.header.interlaced, resizing⟩ x y)).length = 1) ∧
      display ⟨w, h, l.header.interlaced, resizing⟩ l (m.result plain) = image) ∧
    (s.status = .complete ∧ m.left ≤ m.pending.length ∨
      s.status = .running ∧ (typeAt f at' "IEND" = true →
        (Streams.step got s).status = .running ∨ (Streams.step got s).status = .complete)) := by
  obtain ⟨⟨rest, whole⟩, last⟩ := offered f cs at' fed got all offers
  rw [← whole] at ok
  obtain ⟨⟨data, stop⟩, inflated, _⟩ := bind_ok.mp (by rw [Look.image] at ok; exact ok)
  obtain ⟨rows, status⟩ := Machine.from_stream resizing inflated ok calls run
  refine ⟨rows, status.imp_right fun ⟨runs, next⟩ => ⟨runs, fun ends => next ?_⟩⟩
  have size := congrArg ByteArray.size whole
  rw [last ends, ByteArray.size_append] at size
  exact ByteArray.size_eq_zero_iff.mp (by omega)

/-- info: 'Kotsubu.Spec.Png.Places.from_file' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms from_file

end Kotsubu.Spec.Png.Places
