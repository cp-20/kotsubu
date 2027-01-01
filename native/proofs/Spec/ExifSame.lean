import Spec.ExifFollowed
import Spec.PngEndsSame
import Spec.PngInfoSame

/-! # The orientation and the answer in C are those of the definition

The proofs of exif.c, png-chunks.c and png-reader.c show that each step of them is one of
native/proofs/memory/exif-says.h and png-info.h. `exifSaid`, `turnSaid` and `endSaid` take the same steps
one after the other. Here follows that they are the functions of PngEnds.lean, so that `EndsStatement`
is about the reader in C. -/

namespace Kotsubu.Spec.Png.Places

open ReadFacts InfoFollowed

variable (any : ExifFollowed.Any) (s : ExifFollowed.State)

/- ---- Numbers in EXIF data ---- -/

theorem says_four {d : Nat → Nat} {f : File} (has : Has d f) {i : Nat} (inside : i + 4 ≤ f.size) (large : Nat) :
    ExifFollowed.exifSaysFour any s (fun k => d (i + k)) large = numberAt f (large != 0) i 4 := by
  have h0 := has i (by omega); have h1 := has (i + 1) (by omega); have h2 := has (i + 2) (by omega); have h3 := has (i + 3) (by omega)
  have a := (f.get! i).toNat_lt; have b := (f.get! (i + 1)).toNat_lt; have c := (f.get! (i + 2)).toNat_lt; have e := (f.get! (i + 3)).toNat_lt
  unfold ExifFollowed.exifSaysFour numberAt
  cases h : large != 0 <;> simp [List.range_succ, h0, h1, h2, h3] <;> omega

theorem says_two {d : Nat → Nat} {f : File} (has : Has d f) {i : Nat} (inside : i + 2 ≤ f.size) (large : Nat) :
    ExifFollowed.exifSaysTwo any s (fun k => d (i + k)) large = numberAt f (large != 0) i 2 := by
  have h0 := has i (by omega); have h1 := has (i + 1) (by omega)
  have a := (f.get! i).toNat_lt; have b := (f.get! (i + 1)).toNat_lt
  unfold ExifFollowed.exifSaysTwo numberAt
  cases h : large != 0 <;> simp [List.range_succ, h0, h1] <;> omega

/-- The entry at this place -/
theorem says_entry {d : Nat → Nat} {f : File} (has : Has d f) {i : Nat} (inside : i + 12 ≤ f.size) (large : Nat) :
    ExifFollowed.exifSaysEntry any s (fun k => d (i + k)) large =
      if numberAt f (large != 0) i 2 = 0x112 ∧ numberAt f (large != 0) (i + 2) 2 = 3 ∧ numberAt f (large != 0) (i + 4) 4 = 1 then
        if 1 ≤ numberAt f (large != 0) (i + 8) 2 ∧ numberAt f (large != 0) (i + 8) 2 ≤ 8 then numberAt f (large != 0) (i + 8) 2 else 1
      else 0 := by
  have h0 := says_two any s has (i := i) (by omega) large
  have h2 := says_two any s has (i := i + 2) (by omega) large
  have h4 := says_four any s has (i := i + 4) (by omega) large
  have h8 := says_two any s has (i := i + 8) (by omega) large
  simp only [Nat.add_assoc] at h2 h4 h8
  unfold ExifFollowed.exifSaysEntry
  simp only [h0, h2, h4, h8]
  simp [and_assoc]

/- ---- exif_orientation() ---- -/

/-- Its loop, from an entry on: the first one with an orientation has the answer. -/
def entriesSaid (d : Nat → Nat) (size large : Nat) : (left at' : Nat) → Nat
  | 0, _ => 1
  | left + 1, at' =>
    if size < at' + 12 then 1
    else
      let said := ExifFollowed.exifSaysEntry any s (fun k => d (at' + k)) large
      if said ≠ 0 then said else entriesSaid d size large left (at' + 12)

def tiffSaid (d : Nat → Nat) (size : Nat) : Nat :=
  let order := ExifFollowed.exifSaysOrder any s d size
  if order = 0 then 1
  else
    let large := if order = 1 then 1 else 0
    let start := ExifFollowed.exifSaysDirectory any s d size large
    if start = size then 1 else entriesSaid any s d size large (ExifFollowed.exifSaysTwo any s (fun k => d (start + k)) large) (start + 2)

def exifSaid (d : Nat → Nat) (size : Nat) : Nat :=
  let skips := ExifFollowed.exifSaysSkips any s d size
  tiffSaid any s (fun k => d (skips + k)) (size - skips)

theorem entries_said {d : Nat → Nat} {f : File} (has : Has d f) (large : Nat) : ∀ left i : Nat,
    entriesSaid any s d f.size large left i = exifEntries (numberAt f (large != 0)) f.size left i
  | 0, _ => rfl
  | left + 1, i => by
    rw [entriesSaid, exifEntries]
    by_cases short : f.size < i + 12
    · rw [ite_eq_left short, ite_eq_left short]
    · rw [ite_eq_right short, ite_eq_right short]
      simp only [says_entry any s has (i := i) (by omega) large]
      by_cases tag : numberAt f (large != 0) i 2 = 0x112 ∧ numberAt f (large != 0) (i + 2) 2 = 3 ∧ numberAt f (large != 0) (i + 4) 4 = 1
      · rw [ite_eq_left tag, ite_eq_left tag]
        by_cases fits : 1 ≤ numberAt f (large != 0) (i + 8) 2 ∧ numberAt f (large != 0) (i + 8) 2 ≤ 8
        · rw [ite_eq_left fits, ite_eq_left (by omega)]
        · rw [ite_eq_right fits]; rfl
      · rw [ite_eq_right tag, ite_eq_right tag, ite_eq_right (by simp)]
        exact entries_said has large left (i + 12)

theorem tiff_said {d : Nat → Nat} {f : File} (has : Has d f) (small : f.size < 2 ^ 32) :
    tiffSaid any s d f.size =
      if f.size < 8 then 1
      else if ¬numberAt f true 0 4 = 0x4d4d002a ∧ numberAt f true 0 4 ≠ 0x49492a00 then 1
      else
        let large := decide (numberAt f true 0 4 = 0x4d4d002a)
        if f.size - 2 < numberAt f large 4 4 then 1
        else exifEntries (numberAt f large) f.size (numberAt f large (numberAt f large 4 4) 2) (numberAt f large 4 4 + 2) := by
  unfold tiffSaid ExifFollowed.exifSaysOrder
  by_cases tiny : f.size < 8
  · simp [tiny]
  have first := says_four any s has (i := 0) (by omega) 1
  simp only [Nat.zero_add] at first
  have directory (large : Nat) : ExifFollowed.exifSaysDirectory any s d f.size large =
      if f.size - 2 < numberAt f (large != 0) 4 4 then f.size else numberAt f (large != 0) 4 4 := by
    have := says_four any s has (i := 4) (by omega) large
    unfold ExifFollowed.exifSaysDirectory
    simp only [this]
    rw [show (f.size + (2 ^ 32 - 2)) % 2 ^ 32 = f.size - 2 by omega]
    by_cases far : f.size - 2 < numberAt f (large != 0) 4 4
    · rw [ite_eq_left far, ite_eq_right (by simpa using far)]
    · rw [ite_eq_right far, ite_eq_left (by simpa using far)]
  have rest (large : Nat) :
      (let start := ExifFollowed.exifSaysDirectory any s d f.size large
        if start = f.size then 1 else entriesSaid any s d f.size large (ExifFollowed.exifSaysTwo any s (fun k => d (start + k)) large) (start + 2)) =
      if f.size - 2 < numberAt f (large != 0) 4 4 then 1
      else exifEntries (numberAt f (large != 0)) f.size (numberAt f (large != 0) (numberAt f (large != 0) 4 4) 2) (numberAt f (large != 0) 4 4 + 2) := by
    simp only [directory large]
    by_cases far : f.size - 2 < numberAt f (large != 0) 4 4
    · simp only [ite_eq_left far, ite_true]
    · simp only [ite_eq_right far]
      rw [ite_eq_right (by omega), says_two any s has (by omega) large, entries_said any s has large]
  simp only [first, tiny, decide_false, Bool.false_eq_true, ite_false]
  by_cases mm : numberAt f true 0 4 = 0x4d4d002a
  · have := rest 1
    simpa [mm] using this
  · by_cases ii : numberAt f true 0 4 = 0x49492a00
    · have := rest 0
      simpa [ii] using this
    · simp [mm, ii]

/-- The steps in C give the orientation of the definition. -/
theorem exif_said {d : Nat → Nat} {data : File} (has : Has d data) (small : data.size < 2 ^ 32) :
    exifSaid any s d data.size = exifNumber data := by
  have skips : ExifFollowed.exifSaysSkips any s d data.size =
      if 6 ≤ data.size ∧ numberAt data true 0 4 = 0x45786966 ∧ numberAt data true 4 2 = 0 then 6 else 0 := by
    unfold ExifFollowed.exifSaysSkips
    by_cases six : 6 ≤ data.size
    · have first := says_four any s has (i := 0) (by omega) 1
      have h4 := has 4 (by omega); have h5 := has 5 (by omega)
      have zeros : numberAt data true 4 2 = 0 ↔ (data.get! 4).toNat = 0 ∧ (data.get! 5).toNat = 0 := by
        simp only [numberAt, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, ite_true,
          List.foldl_cons, List.foldl_nil, Nat.add_zero, Nat.reduceAdd]
        omega
      simp only [Nat.zero_add] at first
      simp only [first, h4, h5, zeros]
      by_cases a : numberAt data true 0 4 = 0x45786966 <;> by_cases b : (data.get! 4).toNat = 0 <;> by_cases c : (data.get! 5).toNat = 0 <;>
        simp [six, a, b, c]
    · simp [six]
  unfold exifSaid
  rw [skips]
  unfold exifNumber
  by_cases six : 6 ≤ data.size ∧ numberAt data true 0 4 = 0x45786966 ∧ numberAt data true 4 2 = 0
  · rw [ite_eq_left six, ite_eq_left six]
    have size : (data.extract 6 data.size).size = data.size - 6 := by simp
    have inner : Has (fun k => d (6 + k)) (data.extract 6 data.size) := by
      intro k inside
      rw [size] at inside
      change d (6 + k) = _
      rw [has (6 + k) (by omega), get_at (by omega), get_at (by omega)]
      simp [ByteArray.getElem_extract]
    change tiffSaid any s (fun k => d (6 + k)) (data.size - 6) = _
    rw [← size, tiff_said any s inner (by omega)]
  · rw [ite_eq_right six, ite_eq_right six]
    have inner : (fun k => d (0 + k)) = d := by funext k; rw [Nat.zero_add]
    change tiffSaid any s (fun k => d (0 + k)) (data.size - 0) = _
    rw [inner, Nat.sub_zero, tiff_said any s has small]

/- ---- png_orientation() ---- -/

variable (any' : InfoFollowed.Any) (s' : InfoFollowed.State)

/-- From chunk to chunk -/
def turnSaid (f : File) : (steps at' : Nat) → Nat
  | 0, _ => 0
  | steps + 1, at' =>
    let next := at' + 12 + big32 f at'
    if pngInfoLook any' s' (bytesAt f at') (f.size - at') = 1 then 0
    else if pngInfoLook any' s' (bytesAt f at') (f.size - at') = 2 then exifSaid any s (bytesAt f (at' + 8)) (big32 f at')
    else turnSaid f steps next

theorem length_number {f : File} {i : Nat} (inside : i + 4 ≤ f.size) : lengthAt f i = big32 f i ∧ big32 f i < 2 ^ 32 := by
  have a := (f.get! i).toNat_lt; have b := (f.get! (i + 1)).toNat_lt; have c := (f.get! (i + 2)).toNat_lt; have d := (f.get! (i + 3)).toNat_lt
  refine ⟨?_, by unfold big32; omega⟩
  have := inside_number (f := f) (large := true) (i := i) (n := 4) (.inr rfl) inside
  simp only [ordered', ite_true] at this
  rw [lengthAt, this]
  simp [Except.toOption, numberAt, List.range_succ, big32]
  omega

/-- Without a whole number there, the length is 0. -/
theorem no_length {f : File} {i : Nat} (short : f.size < i + 4) : lengthAt f i = 0 := by
  obtain ⟨e, wrong⟩ := outside_big (f := f) (i := i) (n := 3) (by omega)
  rw [lengthAt, wrong]; rfl

theorem look_same {f : File} {i : Nat} (small : f.size < 2 ^ 32) :
    pngInfoLook any' s' (bytesAt f i) (f.size - i) =
      if f.size < i + 12 + lengthAt f i ∨ typeAt f i "IEND" then 1 else if typeAt f i "eXIf" then 2 else 0 := by
  unfold pngInfoLook
  by_cases short : f.size < i + 12
  · rw [ite_eq_left (by simp; omega), ite_eq_left (.inl (by omega))]
  obtain ⟨same, _⟩ := length_number (f := f) (i := i) (by omega)
  have has : Has (bytesAt f i) (f.extract i f.size) := by
    intro k inside
    have : k < f.size - i := by simpa using inside
    change (f.get! (i + k)).toNat = _
    rw [get_at (by omega), get_at (by simpa using this)]
    simp [ByteArray.getElem_extract]
  have ending := letters_number (f := f) (i := i) (type := "IEND") (a := 73) (b := 69) (c := 78) (d := 68) rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have exif := letters_number (f := f) (i := i) (type := "eXIf") (a := 101) (b := 88) (c := 73) (d := 102) rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have number (k : Nat) (_ : k + 4 ≤ 12) : (((((((16777216 * bytesAt f i k) % 2 ^ 32 + (65536 * bytesAt f i (k + 1)) % 2 ^ 32) % 2 ^ 32) +
      (256 * bytesAt f i (k + 2)) % 2 ^ 32) % 2 ^ 32) + bytesAt f i (k + 3)) % 2 ^ 32) = big32 f (i + k) :=
    bytes_number (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _)
  have long := number 0 (by omega)
  have name := number 4 (by omega)
  simp only [Nat.zero_add, Nat.add_zero, Nat.reduceAdd] at long name
  rw [long, name, ← same]
  change typeAt f i "IEND" = true ↔ big32 f (i + 4) = 1229278788 at ending
  change typeAt f i "eXIf" = true ↔ big32 f (i + 4) = 1700284774 at exif
  rw [show (f.size - i + (2 ^ 32 - 12)) % 2 ^ 32 = f.size - i - 12 by omega]
  by_cases low : f.size < i + 12 + lengthAt f i
  · rw [ite_eq_left (by simp; omega), ite_eq_left (.inl low)]
  · by_cases last : big32 f (i + 4) = 1229278788
    · rw [ite_eq_left (by simp [last]), ite_eq_left (.inr (ending.mpr last))]
    · have no : ¬(f.size < i + 12 + lengthAt f i ∨ typeAt f i "IEND" = true) := fun h => h.elim low fun h => last (ending.mp h)
      rw [ite_eq_right no]
      by_cases is : big32 f (i + 4) = 1700284774
      · rw [ite_eq_left (exif.mpr is)]
        simp [is]; omega
      · rw [ite_eq_right (fun h => is (exif.mp h))]
        simp [is, last]; omega

theorem turn_said {f : File} (small : f.size < 2 ^ 32) : ∀ steps i : Nat, turnSaid any s any' s' f steps i = orientationOf f steps i
  | 0, _ => rfl
  | steps + 1, i => by
    rw [turnSaid, orientationOf]
    simp only [look_same any' s' small]
    by_cases stop : f.size < i + 12 + lengthAt f i ∨ typeAt f i "IEND" = true
    · simp only [ite_eq_left stop, ite_true]
    · obtain ⟨same, _⟩ := length_number (f := f) (i := i) (by omega)
      simp only [ite_eq_right stop, ← same]
      by_cases is : typeAt f i "eXIf" = true
      · simp only [is, ite_true]
        have size : (f.extract (i + 8) (i + 12 + lengthAt f i - 4)).size = lengthAt f i := by simp; omega
        have has : Has (bytesAt f (i + 8)) (f.extract (i + 8) (i + 12 + lengthAt f i - 4)) := by
          rw [show i + 12 + lengthAt f i - 4 = i + 8 + lengthAt f i by omega]
          exact has_bytes (by omega)
        have := exif_said any s has (by omega)
        rw [size] at this
        simpa using this
      · simp only [is, Bool.false_eq_true, ite_false]
        simpa using turn_said small steps (i + 12 + lengthAt f i)

/- ---- The answer at each chunk ---- -/

/-- png_info_answer() is the answer of PngEnds.lean, if the stream has no mistake, where −1 stands for the next chunk. -/
theorem answer_said {f : File} (small : f.size < 2 ^ 32) (rows : Bool) (i : Nat) :
    pngInfoAnswer any' s' (bytesAt f i) (f.size - i) rows.toNat 0 = ((answer f rows i).map Int.ofNat).getD (-1) := by
  unfold pngInfoAnswer answer
  by_cases short : f.size < i + 12
  · rw [ite_eq_left (by simp; omega)]; simp [short]
  obtain ⟨same, _⟩ := length_number (f := f) (i := i) (by omega)
  have ending := letters_number (f := f) (i := i) (type := "IEND") (a := 73) (b := 69) (c := 78) (d := 68) rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have image := letters_number (f := f) (i := i) (type := "IDAT") (a := 73) (b := 68) (c := 65) (d := 84) rfl (by omega) (by omega) (by omega) (by omega) (by omega)
  have number (k : Nat) (_ : k + 4 ≤ 12) : (((((((16777216 * bytesAt f i k) % 2 ^ 32 + (65536 * bytesAt f i (k + 1)) % 2 ^ 32) % 2 ^ 32) +
      (256 * bytesAt f i (k + 2)) % 2 ^ 32) % 2 ^ 32) + bytesAt f i (k + 3)) % 2 ^ 32) = big32 f (i + k) :=
    bytes_number (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _)
  have long := number 0 (by omega)
  have name := number 4 (by omega)
  simp only [Nat.zero_add, Nat.add_zero, Nat.reduceAdd] at long name
  rw [long, name, ← same]
  change typeAt f i "IEND" = true ↔ big32 f (i + 4) = 1229278788 at ending
  change typeAt f i "IDAT" = true ↔ big32 f (i + 4) = 1229209940 at image
  rw [show (f.size - i + (2 ^ 32 - 12)) % 2 ^ 32 = f.size - i - 12 by omega]
  by_cases large : 32 * 2 ^ 20 < lengthAt f i
  · rw [ite_eq_left (by simp; omega)]; simp [short, large]
  by_cases low : f.size < i + 12 + lengthAt f i
  · rw [ite_eq_left (by simp; omega)]; simp [short, large, low]
  rw [ite_eq_right (by simp; omega)]
  simp only [short, large, low, ite_false, image, ending]
  by_cases a : big32 f (i + 4) = 1229209940
  · simp [a]
  · cases rows <;> by_cases b : big32 f (i + 4) = 1229278788 <;> simp [a, b]

/-- info: 'Kotsubu.Spec.Png.Places.turn_said' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms turn_said
/-- info: 'Kotsubu.Spec.Png.Places.answer_said' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms answer_said

end Kotsubu.Spec.Png.Places
