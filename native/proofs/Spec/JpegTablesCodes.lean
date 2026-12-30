import Spec.JpegTables
import Spec.JpegPlaces

/-! # The reader of JPEG files has the codes that the file says

This is the part of native/proofs/memory/jpeg-tables.h that follows the tables with codes: any table,
the codes with any number of bits, and any of their values. After each segment of a valid file, they
are those of the definition, and the typical ones are those of T.81. -/

namespace Kotsubu.Spec.Jpeg.TablesSame

open TablesFollowed ReadFacts

/-- Where the reader has the table with this number: four for first levels, then four for the others -/
def placeOf (number : Nat) : Nat := number / 16 * 4 + number % 16

/-- A table of the file can have these numbers. -/
def Numbered (number : Nat) : Prop := number / 16 ≤ 1 ∧ number % 16 ≤ 3

/-- The program knows this table: how many of its codes have so many bits, and one of the values. -/
structure HasCodes (number bits index : Nat) (all : Codes) (s : SaidDht) : Prop where
  fine : s.wrong = 0
  known : s.known ≠ 0 ↔ (all.lookup number).isSome
  right : ∀ c, all.lookup number = some c →
    s.count = (Places.count c bits : Nat) ∧ s.all = (c.counts.sum : Nat) ∧ (index < c.counts.sum → s.value = (c.values[index]! : Nat))

/-- The program follows this table, this length and this value. -/
structure Follows (any : Any) (number bits index : Nat) : Prop where
  table : any.codes = placeOf number
  numbered : Numbered number
  length : any.bits = bits
  one : 1 ≤ bits
  most : bits ≤ 16
  value : any.value = index
  byte : index < 256

/-- A file has no codes at first. -/
theorem no_codes (any : Any) (s : TablesFollowed.State) (number bits index : Nat) : HasCodes number bits index [] (jpegSaysFile any s).saidDht := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [jpegSaysFile]

/-- The data of a TIFF file goes on with the codes of another one. CBMC proves that the reader has what the program knew there. -/
theorem codes_again {any : Any} {s t : TablesFollowed.State} {number bits index : Nat} {all : Codes} (has : HasCodes number bits index all s.saidDht) :
    HasCodes number bits index all (jpegSaysSameCodes any t s.saidDht.known s.saidDht.count s.saidDht.all s.saidDht.value).saidDht := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [jpegSaysSameCodes]
  · exact has.known
  · exact has.right

/-- What it does with a segment that has n bytes. It has fewer than n tables. -/
def codeTables (any : Any) (data : Nat → Nat) (n : Nat) (typical : Int) : Nat → TablesFollowed.State → TablesFollowed.State
  | 0, s => s
  | most + 1, s => if s.saidDht.at < n then codeTables any data n typical most (jpegSaysCodes any s data n typical) else s

theorem byte_is {f : File} {i x : Nat} (h : byte f i = .ok x) : i < f.size ∧ x = (f.get! i).toNat := by
  by_cases inside : i < f.size
  · simp [byte, inside] at h
    exact ⟨inside, by rw [get_at inside]; exact h.symm⟩
  · simp [byte, inside] at h

theorem sum_16 (g : Nat → Nat) : ((List.range 16).map g).sum =
    g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 + g 10 + g 11 + g 12 + g 13 + g 14 + g 15 := by
  simp [List.range, List.range.loop]; omega

/-- One table -/
theorem codes_right {f : File} {data : Nat → Nat} {any : Any} {number bits index : Nat} {all : Codes} {s : TablesFollowed.State} {counts values : List Nat} {typical : Int}
    (reads : Reads f data) (small : f.size < 2 ^ 31) (follows : Follows any number bits index)
    (has : HasCodes number bits index all s.saidDht) (there : s.saidDht.at < f.size) (numbered : Numbered (f.get! s.saidDht.at).toNat)
    (length : counts.length = 16) (each : ∀ j (h : j < 16), byte f (s.saidDht.at + 1 + j) = .ok (counts[j]'(by omega)))
    (length' : values.length = counts.sum) (each' : ∀ j (h : j < counts.sum), byte f (s.saidDht.at + 17 + j) = .ok (values[j]'(by omega)))
    (few : counts.sum ≤ 256) :
    HasCodes number bits index (((f.get! s.saidDht.at).toNat, { counts, values := values.toArray }) :: all) (jpegSaysCodes any s data f.size typical).saidDht ∧
    (jpegSaysCodes any s data f.size typical).saidDht.at = s.saidDht.at + 17 + counts.sum ∧ s.saidDht.at + 17 + counts.sum ≤ f.size ∧
    (jpegSaysCodes any s data f.size typical).saidDqt = s.saidDqt := by
  obtain ⟨fine, known, right⟩ := has
  obtain ⟨table, numbered', bits_is, one, most, value_is, byte_small⟩ := follows
  have table_cast : (any.codes % 2 ^ 32).toNat = placeOf number := by rw [table]; unfold placeOf Numbered at *; omega
  have bits_cast : (any.bits % 2 ^ 32).toNat = bits := by rw [bits_is]; omega
  have value_cast : (any.value % 2 ^ 32).toNat = index := by rw [value_is]; omega
  have head_small := get_small f s.saidDht.at
  have last := (byte_is (each 15 (by omega))).1
  have room : s.saidDht.at + 17 + counts.sum ≤ f.size := by
    rcases Nat.eq_zero_or_pos counts.sum with none | some
    · omega
    · have := (byte_is (each' (counts.sum - 1) (by omega))).1
      omega
  -- The 16 counts
  have at_count : ∀ j, j < 16 → data (s.saidDht.at + 1 + j) = (f.get! (s.saidDht.at + 1 + j)).toNat := fun j h => reads _ (by omega)
  have counts_are : counts = (List.range 16).map fun j => data (s.saidDht.at + 1 + j) := by
    apply List.ext_getElem (by simp [length])
    intro j h h'
    have := byte_is (each j (by omega))
    simp only [List.getElem_map, List.getElem_range]
    rw [at_count j (by omega)]
    exact this.2
  have total := sum_16 fun j => data (s.saidDht.at + 1 + j)
  rw [← counts_are] at total
  have bytes : ∀ j, j < 16 → data (s.saidDht.at + 1 + j) < 256 := fun j h => by rw [at_count j h]; exact get_small _ _
  have mine : Places.count { counts, values := values.toArray } bits = data (s.saidDht.at + 1 + bits - 1) := by
    have : bits ≠ 0 := by omega
    simp only [Places.count, this, ite_false]
    rw [counts_are]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (show bits - 1 < 16 by omega), Option.map_some, Option.getD_some]
    congr 1
    omega
  have its_value : ∀ h : index < counts.sum, values.toArray[index]! = data (s.saidDht.at + 17 + index) := by
    intro h
    have := byte_is (each' index h)
    rw [reads _ this.1, ← this.2]
    simp [length', h]
  unfold jpegSaysCodes
  rw [reads _ there]
  unfold Numbered at numbered
  generalize (f.get! s.saidDht.at).toNat = head at *
  have m0 : (s.saidDht.at + 1) % 2 ^ 32 = s.saidDht.at + 1 := by omega
  have left : (f.size + (2 ^ 32 - (s.saidDht.at + 1))) % 2 ^ 32 = f.size - (s.saidDht.at + 1) := by omega
  have mods : ∀ j, j < 512 → (s.saidDht.at + 1 + j) % 2 ^ 32 = s.saidDht.at + 1 + j := by intro j h; omega
  have all_is : ((((data (s.saidDht.at + 1) : Nat) : Int) + ((data (s.saidDht.at + 1 + 1) : Nat) : Int) + ((data (s.saidDht.at + 1 + 2) : Nat) : Int) + ((data (s.saidDht.at + 1 + 3) : Nat) : Int) + ((data (s.saidDht.at + 1 + 4) : Nat) : Int) + ((data (s.saidDht.at + 1 + 5) : Nat) : Int) + ((data (s.saidDht.at + 1 + 6) : Nat) : Int) + ((data (s.saidDht.at + 1 + 7) : Nat) : Int) + ((data (s.saidDht.at + 1 + 8) : Nat) : Int) + ((data (s.saidDht.at + 1 + 9) : Nat) : Int) + ((data (s.saidDht.at + 1 + 10) : Nat) : Int) + ((data (s.saidDht.at + 1 + 11) : Nat) : Int) + ((data (s.saidDht.at + 1 + 12) : Nat) : Int) + ((data (s.saidDht.at + 1 + 13) : Nat) : Int) + ((data (s.saidDht.at + 1 + 14) : Nat) : Int) + ((data (s.saidDht.at + 1 + 15) : Nat) : Int)) % 2 ^ 32).toNat = counts.sum := by
    rw [total]
    simp only [Nat.add_zero]
    have b0 := bytes 0 (by omega)
    have b1 := bytes 1 (by omega)
    have b2 := bytes 2 (by omega)
    have b3 := bytes 3 (by omega)
    have b4 := bytes 4 (by omega)
    have b5 := bytes 5 (by omega)
    have b6 := bytes 6 (by omega)
    have b7 := bytes 7 (by omega)
    have b8 := bytes 8 (by omega)
    have b9 := bytes 9 (by omega)
    have b10 := bytes 10 (by omega)
    have b11 := bytes 11 (by omega)
    have b12 := bytes 12 (by omega)
    have b13 := bytes 13 (by omega)
    have b14 := bytes 14 (by omega)
    have b15 := bytes 15 (by omega)
    simp only [Nat.add_zero] at b0
    omega
  have c1 : (decide (head / 16 > 1) || decide (head % 16 > 3) || decide (f.size - (s.saidDht.at + 1) < 16)) = false := by
    have a : ¬head / 16 > 1 := by omega
    have b : ¬head % 16 > 3 := by omega
    have c : ¬f.size - (s.saidDht.at + 1) < 16 := by omega
    simp only [a, b, c, decide_false, Bool.or_false]
  have c2 : (decide (counts.sum > 256) || decide ((f.size - (s.saidDht.at + 1) + (2 ^ 32 - 16)) % 2 ^ 32 < counts.sum)) = false := by
    have a : ¬counts.sum > 256 := by omega
    have b : ¬(f.size - (s.saidDht.at + 1) + (2 ^ 32 - 16)) % 2 ^ 32 < counts.sum := by omega
    simp only [a, b, decide_false, Bool.or_false]
  have c3 : (((head / 16 * 4 % 2 ^ 32 + head % 16) % 2 ^ 32 == placeOf number) && decide ((bits + (2 ^ 32 - 1)) % 2 ^ 32 < 16)) = decide (head = number) := by
    have a : (bits + (2 ^ 32 - 1)) % 2 ^ 32 < 16 := by omega
    have b : (head / 16 * 4 % 2 ^ 32 + head % 16) % 2 ^ 32 = placeOf number ↔ head = number := by unfold placeOf Numbered at *; omega
    simp only [a, decide_true, Bool.and_true]
    by_cases same : head = number
    · rw [b.mpr same]; simp [same]
    · rw [beq_eq_false_iff_ne.mpr (mt b.mp same)]; simp [same]
  have p1 : ((s.saidDht.at + 1 + bits) % 2 ^ 32 + (2 ^ 32 - 1)) % 2 ^ 32 = s.saidDht.at + 1 + bits - 1 := by omega
  have p2 : ((s.saidDht.at + 1 + 16) % 2 ^ 32 + index) % 2 ^ 32 = s.saidDht.at + 17 + index := by omega
  have p3 : ((s.saidDht.at + 1 + 16) % 2 ^ 32 + counts.sum) % 2 ^ 32 = s.saidDht.at + 17 + counts.sum := by omega
  have wide : Int.bmod ((counts.sum : Nat) : Int) (2 ^ 32) = counts.sum := by simp only [Int.bmod]; split <;> omega
  have not_wrong : (s.saidDht.wrong != 0) = false := by simp [fine]
  simp only [m0, left, not_wrong, Bool.false_eq_true, ite_false, c1, table_cast, bits_cast, value_cast, c3, p1, p2]
  simp only [mods _ (show 1 < 512 by omega), mods _ (show 2 < 512 by omega), mods _ (show 3 < 512 by omega), mods _ (show 4 < 512 by omega), mods _ (show 5 < 512 by omega),
    mods _ (show 6 < 512 by omega), mods _ (show 7 < 512 by omega), mods _ (show 8 < 512 by omega), mods _ (show 9 < 512 by omega), mods _ (show 10 < 512 by omega),
    mods _ (show 11 < 512 by omega), mods _ (show 12 < 512 by omega), mods _ (show 13 < 512 by omega), mods _ (show 14 < 512 by omega), mods _ (show 15 < 512 by omega),
    all_is, c2, wide, p3, Bool.false_eq_true, ite_false, decide_eq_true_eq]
  by_cases same : head = number
  · subst same
    simp only [ite_true]
    by_cases more : index < counts.sum
    · simp only [more, ite_true]
      refine ⟨⟨fine, ?_, ?_⟩, trivial, room, trivial⟩
      · by_cases t : typical = 0 <;> simp [t]
      · intro c found
        simp at found
        subst found
        exact ⟨by rw [mine], rfl, fun h => by rw [its_value h]⟩
    · simp only [more, ite_false]
      refine ⟨⟨fine, ?_, ?_⟩, trivial, room, trivial⟩
      · by_cases t : typical = 0 <;> simp [t]
      · intro c found
        simp at found
        subst found
        exact ⟨by rw [mine], rfl, fun h => absurd h more⟩
  · have other : List.lookup number ((head, ({ counts, values := values.toArray } : Code)) :: all) = List.lookup number all := by
      have : (number == head) = false := by simp; omega
      simp only [List.lookup_cons, this]
    simp only [same, ite_false]
    refine ⟨⟨fine, by rw [other]; exact known, fun c found => right c (by rw [← other]; exact found)⟩, trivial, room, trivial⟩

/-- All tables of a segment, from the one at `at` on -/
theorem codes_from {f : File} {data : Nat → Nat} {any : Any} {number bits index : Nat} {typical : Int} (reads : Reads f data) (small : f.size < 2 ^ 31)
    (follows : Follows any number bits index) :
    ∀ (most : Nat) (s : TablesFollowed.State) (all : Codes) {new : Codes}, s.saidDht.at ≤ f.size → f.size - s.saidDht.at ≤ most → HasCodes number bits index all s.saidDht →
      readCodes f s.saidDht.at all most = .ok new →
      HasCodes number bits index new (codeTables any data f.size typical most s).saidDht ∧ (codeTables any data f.size typical most s).saidDht.at = f.size ∧
        (codeTables any data f.size typical most s).saidDqt = s.saidDqt := by
  intro most
  induction most with
  | zero =>
    intro s all new fits enough has read
    simp only [readCodes, Except.ok.injEq] at read
    subst read
    exact ⟨has, by simp only [codeTables]; omega, rfl⟩
  | succ most ih =>
    intro s all new fits enough has read
    unfold readCodes at read
    by_cases ended : s.saidDht.at = f.size
    · simp only [ended, ite_true, pure, Except.pure, Except.ok.injEq] at read
      subst read
      have stop : ¬s.saidDht.at < f.size := by omega
      simp only [codeTables, stop, ite_false]
      exact ⟨has, ended, trivial⟩
    · have there : s.saidDht.at < f.size := by omega
      simp only [ended, ite_false, byte_ok, rule_ok, there, true_and, Bool.and_eq_true, decide_eq_true_eq] at read
      obtain ⟨numbered, read⟩ := read
      rw [bind_ok] at read
      obtain ⟨counts, each, read⟩ := read
      rw [bind_ok] at read
      obtain ⟨values, each', read⟩ := read
      rw [rule_ok] at read
      obtain ⟨few, read⟩ := read
      rw [rule_ok] at read
      obtain ⟨-, read⟩ := read
      obtain ⟨length, each⟩ := list_each each
      obtain ⟨length', each'⟩ := list_each each'
      simp only [List.length_range] at length each length' each'
      obtain ⟨now, next, room, same⟩ := codes_right (typical := typical) reads small follows has there numbered length (fun j h => by simpa using each j h (by omega))
        length' (fun j h => by simpa using each' j h (by omega)) (by simpa using few)
      have later := ih (jpegSaysCodes any s data f.size typical) _ (by omega) (by omega) now (by rw [next]; exact read)
      simp only [codeTables, there, ite_true]
      exact ⟨later.1, later.2.1, later.2.2.trans same⟩

/-- A segment with codes. Of two tables with the same number, the later one counts. -/
theorem code_segment_right {f : File} {data : Nat → Nat} {any : Any} {number bits index : Nat} (reads : Reads f data) (small : f.size < 2 ^ 31)
    (follows : Follows any number bits index) {s : TablesFollowed.State} {all new : Codes} (has : HasCodes number bits index all s.saidDht)
    (read : readCodes f 0 all f.size = .ok new) :
    HasCodes number bits index new (codeTables any data f.size 0 f.size (jpegSaysSegmentCodes any s)).saidDht := by
  exact (codes_from (typical := 0) reads small follows f.size (jpegSaysSegmentCodes any s) all (new := new) (by simp [jpegSaysSegmentCodes]) (by simp [jpegSaysSegmentCodes])
    ⟨has.fine, has.known, has.right⟩ read).1

/- ---- The typical codes ---- -/

/-- The bytes of the program, as a segment -/
def typicalBytes : File := ⟨jpegTypical.map UInt8.ofNat⟩

/-- Does this table stand at place i? -/
def stands (i number : Nat) (c : Code) : Bool :=
  (typicalBytes.get! i).toNat = number && c.counts.length = 16 && c.values.size = c.counts.sum && c.counts.sum ≤ 256 && i + 17 + c.counts.sum ≤ typicalBytes.size &&
    (List.range 16).all (fun j => (typicalBytes.get! (i + 1 + j)).toNat = c.counts[j]!) &&
    (List.range c.counts.sum).all fun j => (typicalBytes.get! (i + 17 + j)).toNat = c.values[j]!

/-- The four tables of the definition, in the order of the bytes -/
theorem typical_stand : stands 0 0x00 (typical[0]).2 ∧ stands 29 0x10 (typical[2]).2 ∧ stands 208 0x01 (typical[1]).2 ∧ stands 237 0x11 (typical[3]).2 := by
  decide +kernel

theorem byte_at {f : File} {i x : Nat} (inside : i < f.size) (is : (f.get! i).toNat = x) : byte f i = .ok x := by
  subst is
  simp [byte, inside, get_at inside]

theorem typical_size : typicalBytes.size = 416 := by decide +kernel

theorem typical_reads : Reads typicalBytes fun i => jpegTypical[i]! :=
  fun i inside => (by decide +kernel : ∀ i, i < 416 → jpegTypical[i]! = (typicalBytes.get! i).toNat) i (by rwa [typical_size] at inside)

/-- One of them -/
theorem typical_one {any : Any} {number bits index i head : Nat} {c : Code} {all : Codes} {s : TablesFollowed.State} (follows : Follows any number bits index)
    (stand : stands i head c) (numbered : Numbered head) (has : HasCodes number bits index all s.saidDht) (here : s.saidDht.at = i) :
    HasCodes number bits index ((head, c) :: all) (jpegSaysCodes any s (fun i => jpegTypical[i]!) 416 1).saidDht ∧
      (jpegSaysCodes any s (fun i => jpegTypical[i]!) 416 1).saidDht.at = i + 17 + c.counts.sum := by
  simp only [stands, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at stand
  obtain ⟨⟨⟨⟨⟨⟨first, length⟩, length'⟩, few⟩, room⟩, counts⟩, values⟩ := stand
  subst here
  subst first
  have size := typical_size
  have right := codes_right (values := c.values.toList) (typical := 1) typical_reads (by omega) follows has (by omega) numbered length
    (fun j h => byte_at (by omega) (by rw [counts j h]; simp [length, h])) (by simpa using length')
    (fun j h => byte_at (by omega) (by rw [values j h]; simp [length', h])) few
  rw [size] at right
  exact ⟨right.1, right.2.1⟩

/-- In front of the first scan, the reader takes those that the file doesn't have, like the definition (`State.code`). -/
theorem typical_right {any : Any} {number bits index : Nat} {all : Codes} {s : TablesFollowed.State} (follows : Follows any number bits index)
    (has : HasCodes number bits index all s.saidDht) :
    HasCodes number bits index (all ++ typical) (jpegSaysTypical any s fun i => jpegTypical[i]!).saidDht := by
  unfold jpegSaysTypical
  by_cases there : (all.lookup number).isSome
  · have known := has.known.mpr there
    have same : (all ++ typical).lookup number = all.lookup number := by
      obtain ⟨c, found⟩ := Option.isSome_iff_exists.mp there
      simp [List.lookup_append, found]
    have : (s.saidDht.known != 0) = true := by simpa using known
    simp only [this, ite_true]
    exact ⟨has.fine, by rw [same]; exact has.known, by rw [same]; exact has.right⟩
  · have none : all.lookup number = none := Option.not_isSome_iff_eq_none.mp there
    have unknown : s.saidDht.known = 0 := by
      have := mt has.known.mp there
      omega
    have : (s.saidDht.known != 0) = false := by simp [unknown]
    simp only [this, Bool.false_eq_true, ite_false]
    obtain ⟨s0, s1, s2, s3⟩ := typical_stand
    have empty : HasCodes number bits index [] ({ s with saidDht.at := 0 } : TablesFollowed.State).saidDht := by
      refine ⟨has.fine, ?_, ?_⟩ <;> simp [unknown]
    have a := typical_one follows s0 (by unfold Numbered; omega) empty rfl
    have b := typical_one follows s1 (by unfold Numbered; omega) a.1 a.2
    have c := typical_one follows s2 (by unfold Numbered; omega) b.1 b.2
    have d := typical_one follows s3 (by unfold Numbered; omega) c.1 c.2
    have same : (all ++ typical).lookup number = [(0x11, (typical[3]).2), (0x01, (typical[1]).2), (0x10, (typical[2]).2), (0x00, (typical[0]).2)].lookup number := by
      rw [List.lookup_append, none, Option.none_or]
      by_cases h0 : number = 0x00
      · subst h0; rfl
      by_cases h1 : number = 0x01
      · subst h1; rfl
      by_cases h2 : number = 0x10
      · subst h2; rfl
      by_cases h3 : number = 0x11
      · subst h3; rfl
      simp only [typical, List.lookup_cons, List.lookup_nil, beq_eq_false_iff_ne.mpr h0, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2, beq_eq_false_iff_ne.mpr h3]
    exact ⟨d.1.fine, by rw [same]; exact d.1.known, by rw [same]; exact d.1.right⟩

/- ---- Refused tables ---- -/

/-- The rule of the definition for the codes from n + 1 bits on -/
theorem codes_fit {c : Code} (length : c.counts.length = 16) (good : (codes 1 0 c.counts).all fun (bits, code) => code + 1 < 2 ^ bits) :
    ∀ n, n < 16 → Places.first c (n + 1) + Places.count c (n + 1) < 2 ^ (n + 1) ∧
      (codes (n + 2) (Places.first c (n + 2)) (c.counts.drop (n + 1))).all fun (bits, code) => code + 1 < 2 ^ bits := by
  have step : ∀ n, n < 16 → Places.first c (n + 1) < 2 ^ (n + 1) →
      ((codes (n + 1) (Places.first c (n + 1)) (c.counts.drop n)).all fun (bits, code) => code + 1 < 2 ^ bits) →
      Places.first c (n + 1) + Places.count c (n + 1) < 2 ^ (n + 1) ∧
        (codes (n + 2) (Places.first c (n + 2)) (c.counts.drop (n + 1))).all fun (bits, code) => code + 1 < 2 ^ bits := by
    intro n less small all
    have is : Places.count c (n + 1) = c.counts[n] := by simp [Places.count, List.getD_eq_getElem?_getD, length, less]
    rw [List.drop_eq_getElem_cons (by omega), codes, List.all_append, Bool.and_eq_true] at all
    obtain ⟨these, rest⟩ := all
    refine ⟨?_, ?_⟩
    · rw [is]
      rcases Nat.eq_zero_or_pos c.counts[n] with none | some
      · omega
      · simp only [List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply, decide_eq_true_eq] at these
        have := these (c.counts[n] - 1) (by omega)
        omega
    · rw [show Places.first c (n + 2) = 2 * (Places.first c (n + 1) + c.counts[n]) by rw [← is]; rfl]
      exact rest
  intro n
  induction n with
  | zero => intro less; exact step 0 less (by simp [Places.first, Places.count]) (by simpa [Places.first, Places.count] using good)
  | succ n ih =>
    intro less
    obtain ⟨before, rest⟩ := ih (by omega)
    refine step (n + 1) less ?_ rest
    rw [show Places.first c (n + 2) = 2 * (Places.first c (n + 1) + Places.count c (n + 1)) from rfl, Nat.pow_succ]
    omega

/-- The reader only refuses a table if VALID_COUNTS in native/proofs/memory/jpeg-codes.h isn't true (`codes_ready`). That can't happen in a
    valid file: these are its conditions, with `first` for any_first. -/
theorem valid_counts {c : Code} (length : c.counts.length = 16) (few : c.counts.sum ≤ 256)
    (good : (codes 1 0 c.counts).all fun (bits, code) => code + 1 < 2 ^ bits) :
    Places.first c 1 = 0 ∧ (∀ n, 1 ≤ n → n ≤ 16 → Places.first c n + Places.count c n < 2 ^ n) ∧
      (∀ n, 2 ≤ n → n ≤ 16 → Places.first c n = 2 * (Places.first c (n - 1) + Places.count c (n - 1))) ∧
      ((List.range 16).map fun n => Places.count c (n + 1)).sum ≤ 256 := by
  refine ⟨by simp [Places.first, Places.count], fun n one most => ?_, fun n two most => ?_, ?_⟩
  · have := (codes_fit length good (n - 1) (by omega)).1
    rwa [show n - 1 + 1 = n by omega] at this
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rfl
  · have : ((List.range 16).map fun n => Places.count c (n + 1)) = c.counts := by
      apply List.ext_getElem (by simp [length])
      intro i h h'
      simp [Places.count, List.getD_eq_getElem?_getD, h']
    rw [this]
    exact few

end Kotsubu.Spec.Jpeg.TablesSame
