import Spec.PngEnds
import Spec.PngInfo

/-! # The reader gets to the end of a valid file

The proof of `EndsStatement` in PngEnds.lean. -/

namespace Kotsubu.Spec.Png.Places

open ReadFacts

/- ---- Numbers ---- -/

theorem outside_big {f : File} {i n : Nat} (short : f.size < i + (n + 1)) : ∃ e, big f i (n + 1) = .error e := by
  rw [big]
  cases h : big f i n with
  | error e => exact ⟨e, rfl⟩
  | ok k => exact ⟨.damaged "nothing is missing at the end", by simp [Bind.bind, Except.bind, byte, show ¬i + n < f.size by omega]⟩

theorem outside_little {f : File} : ∀ {n i : Nat}, f.size < i + (n + 1) → ∃ e, little f i (n + 1) = .error e
  | n, i, short => by
    rw [little]
    by_cases h : i < f.size
    · cases n with
      | zero => omega
      | succ n =>
        obtain ⟨e, wrong⟩ := outside_little (f := f) (n := n) (i := i + 1) (by omega)
        exact ⟨e, by simp [Bind.bind, Except.bind, byte, h, wrong]⟩
    · exact ⟨.damaged "nothing is missing at the end", by simp [Bind.bind, Except.bind, byte, h]⟩

/-- A number in the order of bytes that EXIF data says -/
def ordered' (f : File) (large : Bool) : Nat → Nat → Read Nat := if large then big f else little f

theorem inside_number {f : File} {large : Bool} {i n : Nat} (few : n = 2 ∨ n = 4) (inside : i + n ≤ f.size) :
    ordered' f large i n = .ok (numberAt f large i n) := by
  rcases few with rfl | rfl
  · have a : i < f.size := by omega
    have b : i + 1 < f.size := by omega
    cases large
    · simp [ordered', little, byte, a, b, numberAt, List.range_succ, get_at, Bind.bind, Except.bind, pure, Except.pure]; omega
    · simp [ordered', big, byte, a, b, numberAt, List.range_succ, get_at, Bind.bind, Except.bind, pure, Except.pure]; omega
  · have a : i < f.size := by omega
    have b : i + 1 < f.size := by omega
    have c : i + 2 < f.size := by omega
    have d : i + 3 < f.size := by omega
    have c' : i + 1 + 1 < f.size := by omega
    have d' : i + 1 + 1 + 1 < f.size := by omega
    cases large
    · simp [ordered', little, byte, a, b, c', d', numberAt, List.range_succ, get_at, Bind.bind, Except.bind, pure, Except.pure, Nat.add_assoc]; omega
    · simp [ordered', big, byte, a, b, c, d, numberAt, List.range_succ, get_at, Bind.bind, Except.bind, pure, Except.pure]; omega

theorem outside_number {f : File} {large : Bool} {i n : Nat} (short : f.size < i + (n + 1)) : ∃ e, ordered' f large i (n + 1) = .error e := by
  cases large
  · exact outside_little short
  · exact outside_big short

/- ---- The orientation in EXIF data ---- -/

/-- What the definition makes of a result -/
def turnedBy (found : Read (Option Nat)) : Nat :=
  match found with
  | .ok (some n) => if 1 ≤ n ∧ n ≤ 8 then n else 1
  | _ => 1

/-- What the definition does with entry number k -/
def entry (f : File) (large : Bool) (directory k : Nat) : Read (Option Nat) := do
  let entry := directory + 2 + 12 * k
  let _ ← part f entry 12
  if (← ordered' f large entry 2) = 274 ∧ (← ordered' f large (entry + 2) 2) = 3 ∧ (← ordered' f large (entry + 4) 4) = 1
  then return some (← ordered' f large (entry + 8) 2)
  else return none

theorem entry_short {f : File} {large : Bool} {directory k : Nat} (short : f.size < directory + 2 + 12 * k + 12) :
    ∃ e, entry f large directory k = .error e :=
  ⟨.damaged "nothing is missing at the end",
    by simp [entry, part, rule, show ¬directory + 2 + 12 * k + 12 ≤ f.size by omega, Bind.bind, Except.bind]⟩

theorem entry_there {f : File} {large : Bool} {directory k i : Nat} (at' : i = directory + 2 + 12 * k) (there : i + 12 ≤ f.size) :
    entry f large directory k = .ok (if numberAt f large i 2 = 274 ∧ numberAt f large (i + 2) 2 = 3 ∧ numberAt f large (i + 4) 4 = 1
      then some (numberAt f large (i + 8) 2) else none) := by
  have a := inside_number (f := f) (large := large) (i := i) (n := 2) (.inl rfl) (by omega)
  have b := inside_number (f := f) (large := large) (i := i + 2) (n := 2) (.inl rfl) (by omega)
  have c := inside_number (f := f) (large := large) (i := i + 4) (n := 4) (.inr rfl) (by omega)
  have d := inside_number (f := f) (large := large) (i := i + 8) (n := 2) (.inl rfl) (by omega)
  unfold entry
  simp only [← at', part, rule, there, decide_true, ite_true, a, b, c, d, Bind.bind, Except.bind, pure, Except.pure]
  split <;> rfl

theorem entries_same {f : File} {large : Bool} {directory : Nat} : ∀ left k : Nat,
    turnedBy ((List.range' k left).findSomeM? (entry f large directory)) = exifEntries (numberAt f large) f.size left (directory + 2 + 12 * k)
  | 0, k => by simp [turnedBy, exifEntries, pure, Except.pure]
  | left + 1, k => by
    have ih := entries_same (f := f) (large := large) (directory := directory) left (k + 1)
    rw [show directory + 2 + 12 * (k + 1) = directory + 2 + 12 * k + 12 by omega] at ih
    rw [List.range'_succ, List.findSomeM?_cons, exifEntries]
    by_cases short : f.size < directory + 2 + 12 * k + 12
    · obtain ⟨e, wrong⟩ := entry_short (large := large) short
      rw [ite_eq_left short, wrong]; rfl
    · rw [ite_eq_right short, entry_there rfl (by omega)]
      by_cases tag : numberAt f large (directory + 2 + 12 * k) 2 = 0x112 ∧ numberAt f large (directory + 2 + 12 * k + 2) 2 = 3 ∧
          numberAt f large (directory + 2 + 12 * k + 4) 4 = 1
      · rw [ite_eq_left tag, ite_eq_left tag]; rfl
      · rw [ite_eq_right tag, ite_eq_right tag]; exact ih

/-- Four bytes are these if their number is the same. -/
theorem has_four {f : File} {a b c d : Nat} (_ : a < 256) (_ : b < 256) (_ : c < 256) (_ : d < 256) :
    hasAt f 0 [a, b, c, d] = true ↔ 4 ≤ f.size ∧ numberAt f true 0 4 = 2 ^ 24 * a + 2 ^ 16 * b + 2 ^ 8 * c + d := by
  have h0 := (f.get! 0).toNat_lt; have h1 := (f.get! 1).toNat_lt; have h2 := (f.get! 2).toNat_lt; have h3 := (f.get! 3).toNat_lt
  simp [hasAt, numberAt, List.range_succ, List.zipIdx]
  omega

/-- What the definition does with a TIFF file in this order of bytes -/
def tiff (f : File) (large : Bool) : Read (Option Nat) := do
  let directory ← ordered' f large 4 4
  let count ← ordered' f large directory 2
  (List.range count).findSomeM? (entry f large directory)

theorem least (f : File) : 1 ≤ exifOrientation f := by
  change 1 ≤ turnedBy _
  unfold turnedBy
  split
  · split <;> omega
  · exact Nat.le_refl 1

theorem exif_same (f : File) : exifOrientation f =
    if f.size < 8 then 1
    else if ¬numberAt f true 0 4 = 0x4d4d002a ∧ numberAt f true 0 4 ≠ 0x49492a00 then 1
    else
      let large := decide (numberAt f true 0 4 = 0x4d4d002a)
      if f.size - 2 < numberAt f large 4 4 then 1
      else exifEntries (numberAt f large) f.size (numberAt f large (numberAt f large 4 4) 2) (numberAt f large 4 4 + 2) := by
  have mm : hasAt f 0 (ascii "MM" ++ [0, 42]) = true ↔ 4 ≤ f.size ∧ numberAt f true 0 4 = 0x4d4d002a :=
    has_four (a := 0x4d) (b := 0x4d) (c := 0) (d := 42) (by omega) (by omega) (by omega) (by omega)
  have ii : hasAt f 0 (ascii "II" ++ [42, 0]) = true ↔ 4 ≤ f.size ∧ numberAt f true 0 4 = 0x49492a00 :=
    has_four (a := 0x49) (b := 0x49) (c := 42) (d := 0) (by omega) (by omega) (by omega) (by omega)
  -- The same with one name for both orders
  have step (large : Bool) (is : exifOrientation f = turnedBy (tiff f large)) :
      exifOrientation f = if f.size < 8 then 1 else if f.size - 2 < numberAt f large 4 4 then 1
        else exifEntries (numberAt f large) f.size (numberAt f large (numberAt f large 4 4) 2) (numberAt f large 4 4 + 2) := by
    rw [is, tiff]
    by_cases tiny : f.size < 8
    · obtain ⟨e, wrong⟩ := outside_number (f := f) (large := large) (i := 4) (n := 3) (by omega)
      rw [wrong, ite_eq_left tiny]; rfl
    · rw [ite_eq_right tiny, inside_number (f := f) (large := large) (i := 4) (n := 4) (.inr rfl) (by omega)]
      change turnedBy (ordered' f large (numberAt f large 4 4) 2 >>= _) = _
      by_cases far : f.size - 2 < numberAt f large 4 4
      · obtain ⟨e, wrong⟩ := outside_number (f := f) (large := large) (i := numberAt f large 4 4) (n := 1) (by omega)
        rw [wrong, ite_eq_left far]; rfl
      · rw [ite_eq_right far, inside_number (f := f) (large := large) (i := numberAt f large 4 4) (n := 2) (.inl rfl) (by omega)]
        have := entries_same (f := f) (large := large) (directory := numberAt f large 4 4) (numberAt f large (numberAt f large 4 4) 2) 0
        rw [← List.range_eq_range'] at this
        exact this
  by_cases first : hasAt f 0 (ascii "MM" ++ [0, 42]) = true
  · rw [step true (by unfold exifOrientation; rw [ite_eq_left first]; rfl)]
    simp [(mm.mp first).2]
  · by_cases second : hasAt f 0 (ascii "II" ++ [42, 0]) = true
    · rw [step false (by unfold exifOrientation; rw [ite_eq_right first, ite_eq_left second]; rfl)]
      simp [(ii.mp second).2]
    · have none : exifOrientation f = 1 := by
        unfold exifOrientation
        rw [ite_eq_right first, ite_eq_right second]; rfl
      rw [none]
      split
      · rfl
      · rw [ite_eq_left ⟨fun h => first (mm.mpr ⟨by omega, h⟩), fun h => second (ii.mpr ⟨by omega, h⟩)⟩]

theorem number_same (data : File) : exifNumber data = orientation data := by
  have six : hasAt data 0 (ascii "Exif" ++ [0, 0]) = true ↔
      6 ≤ data.size ∧ numberAt data true 0 4 = 0x45786966 ∧ numberAt data true 4 2 = 0 := by
    have h0 := (data.get! 0).toNat_lt; have h1 := (data.get! 1).toNat_lt; have h2 := (data.get! 2).toNat_lt
    have h3 := (data.get! 3).toNat_lt; have h4 := (data.get! 4).toNat_lt; have h5 := (data.get! 5).toNat_lt
    have letters : ascii "Exif" ++ [0, 0] = [0x45, 0x78, 0x69, 0x66, 0, 0] := rfl
    rw [letters]
    simp [hasAt, numberAt, List.range_succ, List.zipIdx]
    omega
  unfold exifNumber orientation
  by_cases h : hasAt data 0 (ascii "Exif" ++ [0, 0]) = true
  · rw [ite_eq_left h, ite_eq_left (six.mp h), exif_same]
  · rw [ite_eq_right h, ite_eq_right (fun all => h (six.mpr all)), exif_same]

/- ---- Chunks ---- -/

theorem few {f : File} : ∀ {cs : List Chunk} {steps i : Nat}, chunks f steps i = .ok cs → cs.length ≤ steps
  | cs, 0, i, ok => by cases ok
  | cs, steps + 1, i, ok => by
    rw [chunks] at ok
    obtain ⟨c, _, ok⟩ := bind_ok.mp ok
    split at ok
    · cases pure_ok.mp ok; simp
    · obtain ⟨rest, more, ok⟩ := bind_ok.mp ok
      cases pure_ok.mp ok
      have := few more
      simp only [List.length_cons]; omega

theorem size_of {f : File} {i : Nat} {c : Chunk} (one : chunk f i = .ok c) : c.data.size = lengthAt f i ∧ i + 12 + lengthAt f i ≤ f.size := by
  obtain ⟨data, inside, _⟩ := chunk_of one
  exact ⟨by rw [data, extract_all (by omega)], inside⟩

theorem orientation_found {f : File} : ∀ {cs : List Chunk} {steps i more : Nat}, chunks f steps i = .ok cs → cs.length ≤ more →
    orientationOf f more i = ((find cs "eXIf").map exifNumber).getD 0
  | cs, steps, i, more, ok, enough => by
    obtain ⟨c, steps', one, ⟨last, rfl⟩ | ⟨goes, rest, rfl, next⟩⟩ := head_of ok
    all_goals
      obtain ⟨data, inside, names⟩ := chunk_of one
      have size := (size_of one).1
      have ending := names "IEND" rfl
      have exif := names "eXIf" rfl
      obtain ⟨more, rfl⟩ : ∃ m, more = m + 1 := ⟨more - 1, by simp only [List.length_cons] at enough; omega⟩
      rw [orientationOf, find_cons]
    · simp [ending.mp last, last, find_nil]
    · have no : typeAt f i "IEND" = false := by simpa using fun h => goes (ending.mpr h)
      have low : ¬f.size < i + 12 + lengthAt f i := by omega
      simp only [no, low, Bool.false_eq_true, or_self, ite_false]
      by_cases is : c.type = "eXIf"
      · rw [ite_eq_left (exif.mp is), ite_eq_left is, show i + 12 + lengthAt f i - 4 = i + 8 + lengthAt f i by omega, ← data]; rfl
      · rw [ite_eq_right (fun h => is (exif.mpr h)), ite_eq_right is, ← size]
        exact orientation_found next (by simp only [List.length_cons] at enough; omega)

/-- Nothing is between the chunks with image data that come next, and the first one is one of them, or there is none. -/
def Joined (cs : List Chunk) : Prop := ∀ c ∈ cs.dropWhile (·.type == "IDAT"), c.type ≠ "IDAT"

theorem join_none {cs : List Chunk} (none : ∀ c ∈ cs, c.type ≠ "IDAT") : join cs "IDAT" = .empty := by
  induction cs with
  | nil => rfl
  | cons c rest ih => rw [join_cons, ite_eq_right (none c (by simp)), ih fun d hd => none d (by simp [hd])]; rfl

theorem answer_of {f : File} {i : Nat} {c : Chunk} (small : f.size ≤ 8 * 2 ^ 20) (one : chunk f i = .ok c) (rows : Bool) :
    answer f rows i = if c.type = "IDAT" then none else if rows = false then some 422 else if c.type = "IEND" then some 0 else none := by
  obtain ⟨_, inside, names⟩ := chunk_of one
  have image := names "IDAT" rfl
  have last := names "IEND" rfl
  simp only [answer, ite_eq_right (show ¬f.size < i + 12 by omega), ite_eq_right (show ¬32 * 2 ^ 20 < lengthAt f i by omega),
    ite_eq_right (show ¬f.size < i + 12 + lengthAt f i by omega), image, last]
  cases rows <;> simp

theorem ends_zero {f : File} (small : f.size ≤ 8 * 2 ^ 20) {needed : Nat} : ∀ {cs : List Chunk} {steps i more got : Nat},
    chunks f steps i = .ok cs → cs.length ≤ more → Joined cs → needed ≤ got + (join cs "IDAT").size → ends f needed more i got = 0
  | cs, steps, i, more, got, ok, enough, joined, all => by
    obtain ⟨c, steps', one, ⟨last, rfl⟩ | ⟨goes, rest, rfl, next⟩⟩ := head_of ok
    all_goals
      obtain ⟨_, inside, names⟩ := chunk_of one
      have size := (size_of one).1
      have image := names "IDAT" rfl
      obtain ⟨more, rfl⟩ : ∃ m, more = m + 1 := ⟨more - 1, by simp only [List.length_cons] at enough; omega⟩
      simp only [ends]
      rw [answer_of small one]
    · have other : c.type ≠ "IDAT" := by rw [last]; decide
      have no : ¬typeAt f i "IDAT" = true := fun h => other (image.mpr h)
      rw [join_cons, ite_eq_right other, join_nil] at all
      have all : needed ≤ got := by simpa using all
      simp [no, other, last, all]
    · by_cases is : c.type = "IDAT"
      · rw [join_cons, ite_eq_left is, ByteArray.size_append, size] at all
        have joined : Joined rest := by simpa [Joined, is] using joined
        rw [ite_eq_left (image.mp is), ite_eq_left is, Option.getD_none, ← size]
        refine ends_zero small next (by simp only [List.length_cons] at enough; omega) joined ?_
        rw [size]; omega
      · have none : ∀ d ∈ c :: rest, d.type ≠ "IDAT" := by simpa [Joined, is] using joined
        have empty : join rest "IDAT" = .empty := join_none fun d hd => none d (by simp [hd])
        have no : ¬typeAt f i "IDAT" = true := fun h => is (image.mpr h)
        rw [join_none none] at all
        have all : needed ≤ got := by simpa using all
        have joined : Joined rest := fun d hd => none d (by simp [(List.dropWhile_sublist _).subset hd])
        rw [ite_eq_right no, ite_eq_right is]
        simp only [all, decide_true, goes, ite_false, Option.getD_none, Bool.true_eq_false, ← size]
        exact ends_zero small next (by simp only [List.length_cons] at enough; omega) joined (by omega)

theorem first_found {f : File} : ∀ {cs : List Chunk} {steps i more : Nat}, chunks f steps i = .ok cs → cs.length ≤ more →
    (∃ c ∈ cs, c.type = "IDAT") → ∃ at' steps', firstData f more i = some at' ∧ chunks f steps' at' = .ok (cs.dropWhile (·.type != "IDAT"))
  | cs, steps, i, more, ok, enough, some' => by
    have ok' := ok
    obtain ⟨c, steps', one, ⟨last, rfl⟩ | ⟨goes, rest, rfl, next⟩⟩ := head_of ok
    all_goals
      obtain ⟨_, inside, names⟩ := chunk_of one
      have size := (size_of one).1
      have image := names "IDAT" rfl
      obtain ⟨more, rfl⟩ : ∃ m, more = m + 1 := ⟨more - 1, by simp only [List.length_cons] at enough; omega⟩
      rw [firstData, ite_eq_right (show ¬f.size < i + 12 by omega)]
    · obtain ⟨d, hd, is⟩ := some'
      simp only [List.mem_singleton] at hd
      rw [← hd, is] at last
      exact absurd last (by decide)
    · by_cases is : c.type = "IDAT"
      · exact ⟨i, steps, by rw [ite_eq_left (image.mp is)], by simpa [is] using ok'⟩
      · rw [ite_eq_right (fun h => is (image.mpr h)), ← size]
        have : ∃ c ∈ rest, c.type = "IDAT" := by
          obtain ⟨d, hd, there⟩ := some'
          rcases List.mem_cons.mp hd with rfl | hd
          · exact absurd there is
          · exact ⟨d, hd, there⟩
        obtain ⟨at', steps'', found, same⟩ := first_found next (by simpa using enough) this
        exact ⟨at', steps'', found, by simpa [is] using same⟩

theorem join_first (cs : List Chunk) : join (cs.dropWhile (·.type != "IDAT")) "IDAT" = join cs "IDAT" := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    by_cases is : c.type = "IDAT"
    · simp [is]
    · rw [join_cons, ite_eq_right is, ← ih]
      simp [is]

/-- Nobody can decompress nothing. -/
theorem image_there {f : File} {movie : Movie} {cs : List Chunk} (ok : readPng f = .ok movie) (all : chunks f f.size 8 = .ok cs) :
    ordered cs = .ok () ∧ (∃ c ∈ cs, c.type = "IDAT") ∧ movie.orientation = ((find cs "eXIf").map orientation).getD 1 := by
  unfold readPng at ok
  obtain ⟨_, ok⟩ := rule_ok.mp ok
  obtain ⟨cs', same, ok⟩ := bind_ok.mp ok
  rw [all] at same
  cases same
  obtain ⟨⟨⟩, order, ok⟩ := bind_ok.mp ok
  obtain ⟨h, _, ok⟩ := bind_ok.mp ok
  obtain ⟨l, _, ok⟩ := bind_ok.mp ok
  obtain ⟨still, image, ok⟩ := bind_ok.mp ok
  refine ⟨order, ?_, ?_⟩
  · apply Classical.byContradiction
    intro none
    rw [join_none (cs := cs) fun c hc is => none ⟨c, hc, is⟩] at image
    unfold Look.image at image
    obtain ⟨_, data, _⟩ := bind_ok.mp image
    unfold inflate unchecked at data
    obtain ⟨_, data, _⟩ := bind_ok.mp data
    obtain ⟨inside, _⟩ := byte_ok.mp data
    exact absurd inside (by decide)
  · dsimp only at ok
    split at ok
    all_goals first
      | (cases pure_ok.mp ok; rfl)
      | (obtain ⟨⟨_, _⟩, _, ok⟩ := bind_ok.mp ok; cases pure_ok.mp ok; rfl)

theorem ends_statement : EndsStatement := by
  intro f movie cs needed ok all small enough
  obtain ⟨order, image, meant⟩ := image_there ok all
  obtain ⟨at', steps, found, next⟩ := first_found all (few all) image
  have shorter : (cs.dropWhile (·.type != "IDAT")).length ≤ f.size :=
    Nat.le_trans (List.dropWhile_sublist _).length_le (few all)
  have joined : Joined (cs.dropWhile (·.type != "IDAT")) := by
    unfold ordered at order
    obtain ⟨_, order⟩ := rule_ok.mp order
    obtain ⟨_, order⟩ := rule_ok.mp order
    obtain ⟨_, order⟩ := rule_ok.mp order
    obtain ⟨between, _⟩ := rule_ok.mp order
    simpa [Joined, List.all_eq_true] using between
  unfold reads
  rw [found, orientation_found all (few all), meant]
  refine Prod.ext ?_ ?_
  · simpa using ends_zero small next shorter joined (by rw [join_first]; omega)
  · cases h : find cs "eXIf" with
    | none => rfl
    | some data =>
      have least : 1 ≤ orientation data := least _
      simp only [Option.map_some, Option.getD_some, number_same]
      omega

/-- info: 'Kotsubu.Spec.Png.Places.ends_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ends_statement

end Kotsubu.Spec.Png.Places
