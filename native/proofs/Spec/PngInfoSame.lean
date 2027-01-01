import Spec.PngInfo
import Spec.PngInfoFollowed
import Spec.PngOffered

/-! # The numbers that png-reader.c has for a picture are those of the definition

The proofs of png-reader.c show that its numbers are always those of PngKnown in
native/proofs/memory/png-info.h, for any color of the table and any sample of a transparent pixel. That
program takes one chunk after the other. Here follows that each step of it is one of `Info`, so
that `InfoStatement` is about the reader in C. -/

namespace Kotsubu.Spec.Png.Places

open InfoFollowed ReadFacts

/-- A color of the table is a number in C, with alpha in the highest bits. -/
def argb (c : Color) : Nat := 16777216 * c.a.toNat + 65536 * c.r.toNat + 256 * c.g.toNat + c.b.toNat

/-- The color and the sample that a proof in C looks at -/
def colorOf (any : Any) : Nat := (any.pngColor % 2 ^ 32).toNat % 256
def sampleOf (any : Any) : Nat := (any.pngSample % 2 ^ 32).toNat % 3

/-- The numbers in C say what `Info` does. The profile is a place in the file. -/
structure Knows (any : Any) (f : File) (now : PngKnown) (i : Info) : Prop where
  sides : now.w = i.w ∧ now.h = i.h
  kind : now.depth = i.depth ∧ now.type = i.type ∧ i.depth ∈ depthsOf i.type
  ways : now.interlaced = i.interlaced.toNat ∧ now.alpha = i.alpha.toNat
  entries : now.entries = i.entries
  color : i.entries ≠ 0 → colorOf any < 2 ^ i.depth → now.color = argb (i.table (colorOf any))
  /-- Only few levels of gray have a table without a palette. -/
  few : i.type ≠ 3 → i.entries ≠ 0 → i.entries = 2 ^ i.depth ∧ i.depth < 8
  keyed : now.keyed = i.key.isSome.toNat
  sample : ∀ key, i.key = some key → ∀ v, key[sampleOf any]? = some v → now.sample = v
  gamma : now.gamma = i.gamma
  marks : now.known = i.known.toNat ∧ now.moving = i.moving.toNat ∧ now.framed = i.framed.toNat
  profile : now.profileSize = (i.profile.getD .empty).size ∧ now.profileSize < 2 ^ 32 ∧
    f.extract now.profile (now.profile + now.profileSize) = i.profile.getD .empty

/- ---- Numbers ---- -/

theorem bytes_number {a b c d : Nat} (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    (((((((16777216 * a) % 2 ^ 32 + (65536 * b) % 2 ^ 32) % 2 ^ 32) + (256 * c) % 2 ^ 32) % 2 ^ 32) + d) % 2 ^ 32) =
      2 ^ 24 * a + 2 ^ 16 * b + 2 ^ 8 * c + d := by omega

/-- The data of a chunk, as the program in C sees it -/
def Has (d : Nat → Nat) (data : File) : Prop := ∀ k, k < data.size → d k = (data.get! k).toNat

theorem Has.number {d : Nat → Nat} {data : File} (has : Has d data) {i : Nat} (inside : i + 3 < data.size) :
    (((((((16777216 * d i) % 2 ^ 32 + (65536 * d (i + 1)) % 2 ^ 32) % 2 ^ 32) + (256 * d (i + 2)) % 2 ^ 32) % 2 ^ 32) + d (i + 3)) % 2 ^ 32) = big32 data i := by
  rw [has i (by omega), has (i + 1) (by omega), has (i + 2) (by omega), has (i + 3) inside]
  exact bytes_number (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _) (UInt8.toNat_lt _)

theorem half (n : Nat) : ((Int.tmod (n : Int) 2) % 2 ^ 32).toNat = n % 2 := by
  have : Int.tmod (n : Int) 2 = ((n % 2 : Nat) : Int) := rfl
  rw [this]; omega

theorem depth_fits (t d : Nat) : ((!(((((((t : Int) == 0) || ((t : Int) == 2)) || ((t : Int) == 3)) || ((t : Int) == 4)) || ((t : Int) == 6)))) ||
    (!((((d : Int) == 8) || (((d : Int) == 16) && ((t : Int) != 3))) || ((((t : Int) == 0) || ((t : Int) == 3)) && ((((d : Int) == 1) || ((d : Int) == 2)) || ((d : Int) == 4)))))) =
      !(depthsOf t).contains d := by
  match t with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 =>
    rw [Bool.eq_iff_iff]; simp [depthsOf] <;> try omega
  | n + 7 =>
    rw [Bool.eq_iff_iff]; simp [depthsOf] <;> try omega

theorem colors_power (any : Any) (s : State) {t d : Nat} (fits : d ∈ depthsOf t) (small : d ≤ 8) : pngInfoColors any s d = 2 ^ d := by
  have : d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16 := by
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [depthsOf] at fits <;> omega
    | n + 7 => simp [depthsOf] at fits
  rcases this with rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

theorem argb_split (c : Color) : argb c % 16777216 = argb { c with a := 0 } ∧ ∀ a : UInt8, argb { c with a } = argb c % 16777216 + 16777216 * a.toNat := by
  have r := c.r.toNat_lt; have g := c.g.toNat_lt; have b := c.b.toNat_lt
  refine ⟨?_, fun a => ?_⟩
  · simp only [argb, UInt8.toNat_zero]; omega
  · simp only [argb]; omega

/- ---- The header ---- -/

theorem begin_same (any : Any) (s : State) (f : File) {data : File} {d : Nat → Nat} (has : Has d data) :
    match Info.begin data with
    | .ok i => pngInfoRefusesHeader any s d data.size = 0 ∧ Knows any f (pngInfoBegin any s d) i ∧ (pngInfoBegin any s d).at = 33 ∧ data.size = 13
    | .error status => pngInfoRefusesHeader any s d data.size = status := by
  by_cases size : data.size = 13
  case neg =>
    have reader : Info.begin data = .error 422 := by unfold Info.begin; rw [ite_eq_left size]; rfl
    rw [reader]
    simp [pngInfoRefusesHeader, size]
  have wide := has.number (i := 0) (by omega)
  have high := has.number (i := 4) (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at wide high
  have eight := has 8 (by omega)
  have nine := has 9 (by omega)
  have twelve := has 12 (by omega)
  have answer : pngInfoRefusesHeader any s d data.size =
      if ¬(data.get! 8).toNat ∈ depthsOf (data.get! 9).toNat then 422
      else if big32 data 0 > 16384 ∨ big32 data 4 > 16384 then 413 else if big32 data 0 = 0 ∨ big32 data 4 = 0 then 422 else 0 := by
    unfold pngInfoRefusesHeader
    rw [Bool.or_assoc, depth_fits, size, wide, high, eight, nine]
    simp
  rw [answer]
  unfold Info.begin
  rw [ite_eq_right (by simpa using size)]
  by_cases fits : (data.get! 8).toNat ∈ depthsOf (data.get! 9).toNat
  case neg => simp [fits]; rfl
  by_cases large : big32 data 0 > 16384 ∨ big32 data 4 > 16384
  · simp only [List.contains_eq_mem, fits, large]; simp; rfl
  by_cases none' : big32 data 0 = 0 ∨ big32 data 4 = 0
  · simp only [List.contains_eq_mem, fits, large, none']; simp; rfl
  simp only [List.contains_eq_mem, fits, large, none']
  simp only [decide_true, not_true_eq_false, ite_false]
  refine ⟨by simp, ?_, rfl, size⟩
  unfold pngInfoBegin
  rw [wide, high, eight, nine, twelve]
  generalize (data.get! 9).toNat = t at fits
  generalize (data.get! 8).toNat = b at fits
  have few : (if ((t == 0) && (decide (b < 8))) = true then pngInfoColors any s b else 0) = if t = 0 ∧ b < 8 then 2 ^ b else 0 := by
    by_cases both : t = 0 ∧ b < 8
    · rw [ite_eq_left both, ite_eq_left (by simp [both]), colors_power any s fits (by omega)]
    · rw [ite_eq_right both, ite_eq_right (by simpa using both)]
  exact {
    sides := ⟨rfl, rfl⟩
    kind := ⟨rfl, rfl, fits⟩
    ways := by
      refine ⟨?_, ?_⟩
      · rw [half]
        rcases Nat.mod_two_eq_zero_or_one (data.get! 12).toNat with even | odd
        · simp [even]
        · simp [odd]
      · by_cases both : t = 4 ∨ t = 6 <;> simp [both]
    entries := few
    color := by
      intro table inside
      simp only at table inside ⊢
      rw [few]
      have both : t = 0 ∧ b < 8 := by
        apply Classical.byContradiction; intro no; rw [ite_eq_right no] at table; exact table rfl
      rw [ite_eq_left both, ite_eq_left both]
      change (if decide (colorOf any < 2 ^ b) = true then (4278190080 + 65793 * (colorOf any * (if (b == 1) = true then 255 else if (b == 2) = true then 85 else 17) % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 else 0) = _
      rw [ite_eq_left (by simpa using inside)]
      generalize colorOf any = c at inside
      obtain ⟨rfl, small⟩ := both
      have : b = 1 ∨ b = 2 ∨ b = 4 := by simp [depthsOf] at fits; omega
      rcases this with rfl | rfl | rfl <;> revert c <;> simp only [argb] <;> decide
    few := by
      intro _ table
      simp only at table ⊢
      by_cases both : t = 0 ∧ b < 8
      · rw [ite_eq_left both]; exact ⟨rfl, both.2⟩
      · rw [ite_eq_right both] at table; exact absurd rfl table
    keyed := rfl
    sample := fun key no => by cases no
    gamma := rfl
    marks := ⟨rfl, rfl, rfl⟩
    profile := ⟨rfl, by simp, by simp⟩ }

/- ---- The other chunks ---- -/

/-- The name of a chunk is a number in C. -/
structure Named (c : Chunk) (name : Nat) : Prop where
  plte : c.type = "PLTE" ↔ name = 1347179589
  trns : c.type = "tRNS" ↔ name = 1951551059
  iccp : c.type = "iCCP" ↔ name = 1766015824
  srgb : c.type = "sRGB" ↔ name = 1934772034
  gama : c.type = "gAMA" ↔ name = 1732332865
  actl : c.type = "acTL" ↔ name = 1633899596
  fctl : c.type = "fcTL" ↔ name = 1717785676

theorem flag (b : Bool) : (b.toNat ≠ 0) = (b = true) := by cases b <;> simp

theorem hides_same (any : Any) (s : State) {f : File} {now : PngKnown} {i : Info} (knows : Knows any f now i) (n : Nat) :
    pngInfoHides any s now n = if i.alpha = true ∨ (if i.type = 3 then n = 0 else n ≠ if i.type = 2 then 6 else 2) then 0 else 1 := by
  unfold pngInfoHides
  rw [knows.ways.2, knows.kind.2.1]
  cases i.alpha <;> by_cases three : i.type = 3 <;> by_cases two : i.type = 2 <;>
    by_cases zero : n = 0 <;> by_cases six : n = 6 <;> by_cases pair : n = 2 <;> simp [three, two, zero, six, pair] <;> (try simp_all) <;>
    (try rw [show (n != 0) = true by simpa using zero]; rfl)

theorem palette_same {any : Any} {s : State} {f : File} {now : PngKnown} {i : Info} (knows : Knows any f now i) {data : File} {d : Nat → Nat}
    (has : Has d data) (three : i.type = 3) :
    pngInfoCount any s now data.size = min (data.size / 3) (2 ^ i.depth) ∧
    pngInfoPalette any s now d data.size = argb (if colorOf any < min (data.size / 3) (2 ^ i.depth) then
      ⟨data.get! (3 * colorOf any), data.get! (3 * colorOf any + 1), data.get! (3 * colorOf any + 2), 255⟩ else ⟨0, 0, 0, 255⟩) := by
  have fits := knows.kind.2.2
  have small : i.depth ≤ 8 := by rw [three] at fits; simp [depthsOf] at fits; omega
  have count : pngInfoCount any s now data.size = min (data.size / 3) (2 ^ i.depth) := by
    unfold pngInfoCount
    rw [knows.kind.1, colors_power any s fits small]
    simp only [decide_eq_true_eq]
    split <;> omega
  refine ⟨count, ?_⟩
  unfold pngInfoPalette
  rw [count]
  change (if decide (colorOf any < min (data.size / 3) (2 ^ i.depth)) = true then _ else _) = _
  have byte : colorOf any < 256 := Nat.mod_lt _ (by decide)
  by_cases inside : colorOf any < min (data.size / 3) (2 ^ i.depth)
  · rw [ite_eq_left (by simpa using inside), ite_eq_left inside]
    change (((4278190080 + 65536 * d (3 * colorOf any % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 + 256 * d ((3 * colorOf any % 2 ^ 32 + 1) % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 +
      d ((3 * colorOf any % 2 ^ 32 + 2) % 2 ^ 32)) % 2 ^ 32 = _
    rw [show 3 * colorOf any % 2 ^ 32 = 3 * colorOf any by omega, show (3 * colorOf any + 1) % 2 ^ 32 = 3 * colorOf any + 1 by omega,
      show (3 * colorOf any + 2) % 2 ^ 32 = 3 * colorOf any + 2 by omega, has _ (by omega), has _ (by omega), has _ (by omega)]
    have a := (data.get! (3 * colorOf any)).toNat_lt
    have b := (data.get! (3 * colorOf any + 1)).toNat_lt
    have c := (data.get! (3 * colorOf any + 2)).toNat_lt
    simp only [argb, show (255 : UInt8).toNat = 255 from rfl]
    omega
  · rw [ite_eq_right (by simpa using inside), ite_eq_right inside]; rfl

/-- The answer in C is that of `Info`: a status, or 0 and the numbers behind the chunk, which begin at this place. -/
def Answers (any : Any) (f : File) (status : Int) (now : PngKnown) (next : Nat) : Step Info → Prop
  | .ok i => status = 0 ∧ Knows any f now i ∧ now.at = next
  | .error e => status = e

theorem answers_ok {any : Any} {f : File} {status : Int} {now : PngKnown} {next : Nat} {i : Info} (good : status = 0) (knows : Knows any f now i)
    (goes : now.at = next) : Answers any f status now next (pure i) := ⟨good, knows, goes⟩

/-- The numbers behind a chunk that isn't a header -/
theorem chunk_same (any : Any) (s : State) {f : File} {now : PngKnown} {i : Info} (knows : Knows any f now i) {c : Chunk} {name : Nat} {d : Nat → Nat}
    (has : Has d c.data) (named : Named c name) (place : f.extract (now.at + 8) (now.at + 8 + c.data.size) = c.data) (small : now.at + 12 + c.data.size < 2 ^ 32) :
    Answers any f (pngInfoRefuses any s name d c.data.size) (pngInfoChunk any s now name d c.data.size) (now.at + 12 + c.data.size) (i.chunk c) := by
  obtain ⟨type, data⟩ := c
  simp only at has place small ⊢
  have goes : (pngInfoChunk any s now name d data.size).at = now.at + 12 + data.size := by simp only [pngInfoChunk]; omega
  have fine (other : name ≠ 1633899596) : pngInfoRefuses any s name d data.size = 0 := by simp [pngInfoRefuses, other]
  unfold Info.chunk
  split
  · next is =>
    have name' := named.plte.mp is; subst name'
    refine answers_ok (fine (by decide)) ?_ goes
    unfold Info.colors
    by_cases three : i.type = 3
    · rw [ite_eq_right (by simp [three])]
      obtain ⟨count, color⟩ := palette_same (any := any) (s := s) knows has three
      have step : pngInfoChunk any s now 1347179589 d data.size = { now with
          «at» := (pngInfoChunk any s now 1347179589 d data.size).at, entries := pngInfoCount any s now data.size, color := pngInfoPalette any s now d data.size } := by
        simp [pngInfoChunk, knows.kind.2.1, three]
      rw [step, count, color]
      exact { knows with entries := rfl, color := fun _ _ => rfl, few := fun no => absurd three no }
    · rw [ite_eq_left three]
      have step : pngInfoChunk any s now 1347179589 d data.size = { now with «at» := (pngInfoChunk any s now 1347179589 d data.size).at } := by
        simp [pngInfoChunk, knows.kind.2.1, three]
      rw [step]; exact { knows with }
  · next is =>
    have name' := named.trns.mp is; subst name'
    refine answers_ok (fine (by decide)) ?_ goes
    have hides := hides_same any s knows data.size
    unfold Info.hidden
    by_cases no : i.alpha = true ∨ (if i.type = 3 then data.size = 0 else data.size ≠ if i.type = 2 then 6 else 2)
    · rw [ite_eq_left no] at hides ⊢
      have step : pngInfoChunk any s now 1951551059 d data.size = { now with «at» := (pngInfoChunk any s now 1951551059 d data.size).at } := by
        simp [pngInfoChunk, hides]
      rw [step]; exact { knows with }
    · rw [ite_eq_right no] at hides ⊢
      have byte : colorOf any < 256 := Nat.mod_lt _ (by decide)
      by_cases three : i.type = 3
      · rw [ite_eq_left three]
        have step : pngInfoChunk any s now 1951551059 d data.size = { now with
            «at» := (pngInfoChunk any s now 1951551059 d data.size).at, alpha := 1, color := pngInfoHidden any s now d data.size } := by
          simp [pngInfoChunk, hides, knows.kind.2.1, three]
        rw [step]
        refine { knows with ways := ⟨knows.ways.1, rfl⟩, color := fun table inside => ?_, few := fun no => absurd three no }
        have old := knows.color table inside
        simp only [pngInfoHidden, knows.kind.2.1, three, knows.entries, old]
        change (if decide (colorOf any < data.size) && decide (colorOf any < i.entries) then (argb (i.table (colorOf any)) % 16777216 + 16777216 * d (colorOf any) % 2 ^ 32) % 2 ^ 32
          else argb (i.table (colorOf any))) = argb (if colorOf any < data.size ∧ colorOf any < i.entries then { i.table (colorOf any) with a := data.get! (colorOf any) } else i.table (colorOf any))
        by_cases both : colorOf any < data.size ∧ colorOf any < i.entries
        · rw [ite_eq_left (by simpa using both), ite_eq_left both, has _ both.1, (argb_split (i.table (colorOf any))).2 (data.get! (colorOf any))]
          have := (data.get! (colorOf any)).toNat_lt
          omega
        · rw [ite_eq_right (by simpa using both), ite_eq_right both]
      · rw [ite_eq_right three]
        rw [ite_eq_right three] at no
        have size : data.size = if i.type = 2 then 6 else 2 := by
          apply Classical.byContradiction; intro other; exact no (.inr other)
        have second : d 1 = (data.get! 1).toNat := has 1 (by rw [size]; split <;> decide)
        by_cases table : i.entries ≠ 0
        · rw [ite_eq_left table]
          obtain ⟨count, few⟩ := knows.few three table
          have step : pngInfoChunk any s now 1951551059 d data.size = { now with
              «at» := (pngInfoChunk any s now 1951551059 d data.size).at, alpha := 1, color := pngInfoHidden any s now d data.size } := by
            simp [pngInfoChunk, hides, knows.kind.2.1, three, knows.entries, table]
          rw [step]
          refine { knows with ways := ⟨knows.ways.1, rfl⟩, color := fun _ inside => ?_, few := fun _ _ => ⟨count, few⟩ }
          have old := knows.color table inside
          have level : pngInfoLevel any s now.depth (d 1) = (data.get! 1).toNat % i.entries := by
            rw [knows.kind.1, second, count]
            have fits := knows.kind.2.2
            have : i.depth = 1 ∨ i.depth = 2 ∨ i.depth = 4 := by
              have := few
              generalize i.type = t at fits
              match t with
              | 0 | 1 | 2 | 3 | 4 | 5 | 6 => simp [depthsOf] at fits <;> omega
              | n + 7 => simp [depthsOf] at fits
            rcases this with e | e | e <;> rw [e] <;> rfl
          simp only [pngInfoHidden, level, old]
          have three' : (now.type == 3) = false := by rw [knows.kind.2.1]; simpa using three
          rw [three']
          change (if (now.entries != 0 && colorOf any == (data.get! 1).toNat % i.entries) = true then argb (i.table (colorOf any)) % 16777216 else argb (i.table (colorOf any))) =
            argb (if colorOf any = (data.get! 1).toNat % i.entries then { i.table (colorOf any) with a := 0 } else i.table (colorOf any))
          rw [knows.entries]
          by_cases this' : colorOf any = (data.get! 1).toNat % i.entries
          · rw [ite_eq_left (by simp [table, ← this']), ite_eq_left this', (argb_split _).1]
          · rw [ite_eq_right (by simp [this']), ite_eq_right this']
        · rw [ite_eq_right table]
          have step : pngInfoChunk any s now 1951551059 d data.size = { now with
              «at» := (pngInfoChunk any s now 1951551059 d data.size).at, alpha := 1, color := pngInfoHidden any s now d data.size, keyed := 1, sample := pngInfoKey any s now d data.size } := by
            simp [pngInfoChunk, hides, knows.kind.2.1, three, knows.entries, table]
          rw [step]
          refine { knows with ways := ⟨knows.ways.1, rfl⟩, color := fun yes => absurd yes table, keyed := rfl, sample := fun key made v found => ?_ }
          have third : sampleOf any < 3 := Nat.mod_lt _ (by decide)
          simp only [Option.some.injEq] at made
          subst made
          rw [List.getElem?_map, Option.map_eq_some_iff] at found
          obtain ⟨k, there, value⟩ := found
          obtain ⟨inside, is⟩ := List.getElem?_eq_some_iff.mp there
          rw [List.getElem_range] at is
          rw [List.length_range] at inside
          subst is value
          unfold pngInfoKey
          rw [knows.kind.1]
          change (if decide (sampleOf any < data.size / 2) = true then ((if (i.depth == 16) = true then 256 * d (2 * sampleOf any % 2 ^ 32) % 2 ^ 32 else 0) +
            d ((2 * sampleOf any % 2 ^ 32 + 1) % 2 ^ 32)) % 2 ^ 32 else 0) = _
          rw [ite_eq_left (by simpa using inside), show 2 * sampleOf any % 2 ^ 32 = 2 * sampleOf any by omega,
            show (2 * sampleOf any + 1) % 2 ^ 32 = 2 * sampleOf any + 1 by omega, has _ (by omega), has _ (by omega)]
          have a := (data.get! (2 * sampleOf any)).toNat_lt
          have b := (data.get! (2 * sampleOf any + 1)).toNat_lt
          by_cases wide : i.depth = 16
          · simp only [wide]; simp; omega
          · rw [ite_eq_right (by simpa using wide), ite_eq_right wide]; omega
  · next is =>
    have name' := named.iccp.mp is; subst name'
    refine answers_ok (fine (by decide)) ?_ goes
    by_cases had : (i.profile.getD .empty).size ≠ 0
    · rw [ite_eq_left had]
      have step : pngInfoChunk any s now 1766015824 d data.size = { now with «at» := (pngInfoChunk any s now 1766015824 d data.size).at } := by
        have : now.profileSize ≠ 0 := by rw [knows.profile.1]; exact had
        simp [pngInfoChunk, this]
      rw [step]; exact { knows with }
    · rw [ite_eq_right had]
      have step : pngInfoChunk any s now 1766015824 d data.size = { now with
          «at» := (pngInfoChunk any s now 1766015824 d data.size).at, profile := (now.at + 8) % 2 ^ 32, profileSize := data.size } := by
        have : now.profileSize = 0 := by rw [knows.profile.1]; simpa using had
        simp [pngInfoChunk, this]
      rw [step]
      refine { knows with profile := ⟨rfl, by change data.size < 2 ^ 32; omega, ?_⟩ }
      rw [show (now.at + 8) % 2 ^ 32 = now.at + 8 by omega]
      exact place
  · next is =>
    have name' := named.srgb.mp is; subst name'
    refine answers_ok (fine (by decide)) ?_ goes
    have step : pngInfoChunk any s now 1934772034 d data.size = { now with
        «at» := (pngInfoChunk any s now 1934772034 d data.size).at, known := if data.size = 1 ∧ d 0 ≤ 3 then 1 else now.known } := by
      simp [pngInfoChunk]
      congr 1
      exact propext ⟨fun h => ⟨h.1, by omega⟩, fun h => ⟨h.1, by omega⟩⟩
    rw [step]
    refine { knows with marks := ⟨?_, knows.marks.2⟩ }
    simp only [knows.marks.1]
    by_cases one : data.size = 1
    · rw [has 0 (by omega)]
      have same : (data.get! 0 ≤ 3) = ((data.get! 0).toNat ≤ 3) := rfl
      by_cases three : (data.get! 0).toNat ≤ 3
      · rw [ite_eq_left ⟨one, three⟩]; simp [one, same, three]
      · rw [ite_eq_right (fun both => three both.2)]; simp [one, same, three]
    · rw [ite_eq_right (fun both => one both.1)]; simp [one]
  · next is =>
    have name' := named.gama.mp is; subst name'
    refine answers_ok (fine (by decide)) ?_ goes
    by_cases four : data.size = 4
    · rw [ite_eq_left four]
      have number := has.number (i := 0) (by omega)
      have step : pngInfoChunk any s now 1732332865 d data.size = { now with
          «at» := (pngInfoChunk any s now 1732332865 d data.size).at, gamma := pngInfoGamma any s (big32 data 0) } := by
        rw [← number]; simp [pngInfoChunk, four]
      rw [step]
      refine { knows with gamma := ?_ }
      simp only [pngInfoGamma, usefulGamma]
      by_cases use : 1000 ≤ big32 data 0 ∧ big32 data 0 < 43182 ∨ 47847 < big32 data 0 ∧ big32 data 0 ≤ 10000000
      · rw [ite_eq_left use, ite_eq_left (by simpa using use)]
      · rw [ite_eq_right use, ite_eq_right (by simpa using use)]
    · rw [ite_eq_right four]
      have step : pngInfoChunk any s now 1732332865 d data.size = { now with «at» := (pngInfoChunk any s now 1732332865 d data.size).at } := by
        simp [pngInfoChunk, four]
      rw [step]; exact { knows with }
  · next is =>
    have name' := named.actl.mp is; subst name'
    have answer : pngInfoRefuses any s 1633899596 d data.size = if data.size ≠ 8 ∨ big32 data 0 ≠ 1 then 416 else 0 := by
      by_cases eight : data.size = 8
      · have number := has.number (i := 0) (by omega)
        simp only [Nat.zero_add] at number
        unfold pngInfoRefuses
        rw [number]
        simp [eight]
      · simp [pngInfoRefuses, eight]
    rw [answer]
    by_cases bad : data.size ≠ 8 ∨ big32 data 0 ≠ 1
    · rw [ite_eq_left bad, ite_eq_left bad]; rfl
    · rw [ite_eq_right bad, ite_eq_right bad]
      refine answers_ok rfl ?_ goes
      have step : pngInfoChunk any s now 1633899596 d data.size = { now with «at» := (pngInfoChunk any s now 1633899596 d data.size).at, moving := 1 } := by
        simp [pngInfoChunk]
      rw [step]; exact { knows with marks := ⟨knows.marks.1, rfl, knows.marks.2.2⟩ }
  · next is =>
    have name' := named.fctl.mp is; subst name'
    refine answers_ok (fine (by decide)) ?_ goes
    have step : pngInfoChunk any s now 1717785676 d data.size = { now with «at» := (pngInfoChunk any s now 1717785676 d data.size).at, framed := 1 } := by
      simp [pngInfoChunk]
    rw [step]; exact { knows with marks := ⟨knows.marks.1, knows.marks.2.1, rfl⟩ }
  · next a b c d' e f' g =>
    simp only at a b c d' e f' g
    have a := mt named.plte.mpr a; have b := mt named.trns.mpr b; have c := mt named.iccp.mpr c; have d' := mt named.srgb.mpr d'
    have e := mt named.gama.mpr e; have f' := mt named.actl.mpr f'; have g := mt named.fctl.mpr g
    refine answers_ok (fine f') ?_ goes
    have step : pngInfoChunk any s now name d data.size = { now with «at» := (pngInfoChunk any s now name d data.size).at } := by
      simp [pngInfoChunk, a, b, c, d', e, f', g]
    rw [step]; exact { knows with }

/-- What the reader says when the image data begins -/
theorem ends_same (any : Any) (s : State) {f : File} {now : PngKnown} {i : Info} (knows : Knows any f now i) :
    pngInfoEnds any s now = if i.type = 3 ∧ i.entries = 0 then 422 else if i.moving = true ∧ ¬i.framed = true then 416 else 0 := by
  unfold pngInfoEnds
  rw [knows.kind.2.1, knows.entries, knows.marks.2.1, knows.marks.2.2]
  cases i.moving <;> cases i.framed <;> by_cases three : i.type = 3 <;> by_cases none' : i.entries = 0 <;> simp [three, none']

/- ---- The walk over the file ---- -/

/-- The bytes from this place on, and the name of the chunk there, as the program in C sees them -/
def bytesAt (f : File) (i : Nat) : Nat → Nat := fun k => (f.get! (i + k)).toNat
def nameAt (f : File) (i : Nat) : Nat := big32 f (i + 4)

/-- What read_info() does with the chunks. The proofs of png-reader.c show that it takes no other steps. -/
inductive Learns (any : Any) (s : State) (f : File) : PngKnown → Prop where
  | first (named : typeAt f 8 "IHDR" = true) (there : 8 + 12 + lengthAt f 8 ≤ f.size)
      (good : pngInfoRefusesHeader any s (bytesAt f 16) (lengthAt f 8) = 0) : Learns any s f (pngInfoBegin any s (bytesAt f 16))
  | next {now} (before : Learns any s f now) (header : typeAt f now.at "IHDR" = false) (image : typeAt f now.at "IDAT" = false)
      (there : now.at + 12 + lengthAt f now.at ≤ f.size)
      (good : pngInfoRefuses any s (nameAt f now.at) (bytesAt f (now.at + 8)) (lengthAt f now.at) = 0) :
    Learns any s f (pngInfoChunk any s now (nameAt f now.at) (bytesAt f (now.at + 8)) (lengthAt f now.at))

theorem has_bytes {f : File} {i n : Nat} (inside : i + n ≤ f.size) : Has (bytesAt f i) (f.extract i (i + n)) := by
  intro k hk
  rw [extract_all inside] at hk
  unfold bytesAt
  rw [get_at (by omega), get_at (by rw [extract_all inside]; exact hk), ByteArray.getElem_extract]

theorem letters_number {f : File} {i : Nat} {type : String} {a b c d : Nat} (letters : ascii type = [a, b, c, d]) (inside : i + 8 ≤ f.size)
    (ha : a < 256) (hb : b < 256) (hc : c < 256) (hd : d < 256) :
    typeAt f i type = true ↔ nameAt f i = 2 ^ 24 * a + 2 ^ 16 * b + 2 ^ 8 * c + d := by
  have w := (f.get! (i + 4)).toNat_lt; have x := (f.get! (i + 4 + 1)).toNat_lt
  have y := (f.get! (i + 4 + 2)).toNat_lt; have z := (f.get! (i + 4 + 3)).toNat_lt
  simp only [typeAt, hasAt, letters, nameAt, big32, List.length_cons, List.length_nil, List.zipIdx_cons, List.zipIdx_nil, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.zero_add, Nat.reduceAdd, Nat.add_zero]
  constructor
  · rintro ⟨_, h1, h2, h3, h4⟩; rw [h1, h2, h3, h4]
  · intro h; refine ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem named_of {f : File} {i : Nat} {c : Chunk} (one : chunk f i = .ok c) : Named c (nameAt f i) := by
  obtain ⟨_, fits, type⟩ := chunk_of one
  have inside : i + 8 ≤ f.size := by omega
  constructor
  · rw [type "PLTE" rfl]; exact letters_number (a := 80) (b := 76) (c := 84) (d := 69) rfl inside (by decide) (by decide) (by decide) (by decide)
  · rw [type "tRNS" rfl]; exact letters_number (a := 116) (b := 82) (c := 78) (d := 83) rfl inside (by decide) (by decide) (by decide) (by decide)
  · rw [type "iCCP" rfl]; exact letters_number (a := 105) (b := 67) (c := 67) (d := 80) rfl inside (by decide) (by decide) (by decide) (by decide)
  · rw [type "sRGB" rfl]; exact letters_number (a := 115) (b := 82) (c := 71) (d := 66) rfl inside (by decide) (by decide) (by decide) (by decide)
  · rw [type "gAMA" rfl]; exact letters_number (a := 103) (b := 65) (c := 77) (d := 65) rfl inside (by decide) (by decide) (by decide) (by decide)
  · rw [type "acTL" rfl]; exact letters_number (a := 97) (b := 99) (c := 84) (d := 76) rfl inside (by decide) (by decide) (by decide) (by decide)
  · rw [type "fcTL" rfl]; exact letters_number (a := 102) (b := 99) (c := 84) (d := 76) rfl inside (by decide) (by decide) (by decide) (by decide)

/-- Where the reader is among the chunks, and what it knows there -/
structure Learned (any : Any) (f : File) (cs : List Chunk) (now : PngKnown) (i : Info) : Prop where
  knows : Knows any f now i
  here : ∃ steps rest done, chunks f steps now.at = .ok rest ∧ readInfo cs = i.follow rest ∧ cs = done ++ rest ∧ ∀ c ∈ done, c.type ≠ "IDAT"
  inside : now.at ≤ f.size

/-- A header that is refused always has a status. -/
theorem begin_refuses {data : File} {status : Nat} (wrong : Info.begin data = .error status) : status ≠ 0 := by
  unfold Info.begin at wrong
  by_cases a : data.size = 13
  · rw [ite_eq_right (by simpa using a)] at wrong
    by_cases b : (depthsOf (data.get! 9).toNat).contains (data.get! 8).toNat
    · simp only [b, not_true_eq_false, ite_false] at wrong
      by_cases c : big32 data 0 > 16384 ∨ big32 data 4 > 16384
      · simp only [c, ite_true] at wrong; cases wrong; decide
      · by_cases d : big32 data 0 = 0 ∨ big32 data 4 = 0
        · simp only [c, d, ite_true, ite_false] at wrong; cases wrong; decide
        · simp only [c, d, ite_false] at wrong; cases wrong
    · simp only [b, not_false_eq_true, ite_true] at wrong; cases wrong; decide
  · rw [ite_eq_left a] at wrong; cases wrong; decide

theorem learned {any : Any} {s : State} {f : File} {cs : List Chunk} {now : PngKnown} (small : f.size < 2 ^ 32)
    (all : chunks f f.size 8 = .ok cs) (exists' : ∃ c ∈ cs, c.type = "IDAT") (learns : Learns any s f now) : ∃ i, Learned any f cs now i := by
  induction learns with
  | first named there good =>
    obtain ⟨c, steps, one, more⟩ := head_of all
    obtain ⟨data, fits, type⟩ := chunk_of one
    have size : c.data.size = lengthAt f 8 := by rw [data]; exact extract_all (by omega)
    have header := (type "IHDR" rfl).mpr named
    rcases more with ⟨last, _⟩ | ⟨_, rest, rfl, more⟩
    · rw [header] at last; exact absurd last (by decide)
    have same := begin_same any s f (data := c.data) (d := bytesAt f 16) (by rw [data]; exact has_bytes (by omega))
    rw [size] at same
    cases answer : Info.begin c.data with
    | error status =>
      rw [answer] at same
      have wrong := begin_refuses answer
      simp only at same; omega
    | ok i =>
      rw [answer] at same
      obtain ⟨_, knows, goes, thirteen⟩ := same
      refine ⟨i, knows, ⟨steps, rest, [c], ?_, ?_, rfl, fun d hd => ?_⟩, by omega⟩
      · rw [goes]; rw [size, thirteen] at more; exact more
      · simp only [readInfo, header, ite_true, answer]; rfl
      · rw [List.mem_singleton.mp hd, header]; decide
  | @next now _ header image there good ih =>
    obtain ⟨i, knows, ⟨steps, rest, done, ok, reads, parts, without⟩, _⟩ := ih
    obtain ⟨c, steps', one, more⟩ := head_of ok
    obtain ⟨data, fits, type⟩ := chunk_of one
    have size : c.data.size = lengthAt f now.at := by rw [data]; exact extract_all (by omega)
    have notHeader : c.type ≠ "IHDR" := fun h => by rw [(type "IHDR" rfl).mp h] at header; cases header
    have notImage : c.type ≠ "IDAT" := fun h => by rw [(type "IDAT" rfl).mp h] at image; cases image
    have same := chunk_same any s knows (c := c) (d := bytesAt f (now.at + 8)) (by rw [data]; exact has_bytes (by omega)) (named_of one)
      (by rw [size]; exact data.symm) (by omega)
    rw [size] at same
    cases answer : i.chunk c with
    | error status =>
      rw [answer] at same
      have wrong : status ≠ 0 := by
        rintro rfl
        unfold Info.chunk at answer
        (repeat' split at answer) <;> cases answer
      simp only [Answers] at same; omega
    | ok j =>
      rw [answer] at same
      obtain ⟨_, knows', goes⟩ := same
      have step (rest : List Chunk) : i.follow (c :: rest) = j.follow rest := by
        rw [Info.follow, ite_eq_right notHeader, ite_eq_right notImage, answer]; rfl
      rcases more with ⟨_, rfl⟩ | ⟨_, rest, rfl, more⟩
      · -- The end of the file would come without any image data.
        obtain ⟨d, hd, is⟩ := exists'
        rw [parts, List.mem_append, List.mem_singleton] at hd
        rcases hd with hd | rfl
        · exact absurd is (without d hd)
        · exact absurd is notImage
      · refine ⟨j, knows', ⟨steps', rest, done ++ [c], by rw [goes]; rw [size] at more; exact more, by rw [reads, step], by rw [parts]; simp, fun d hd => ?_⟩, by omega⟩
        rcases List.mem_append.mp hd with hd | hd
        · exact without d hd
        · rw [List.mem_singleton.mp hd]; exact notImage

/-- For a valid file, the reader begins with the image data at the first IDAT chunk, and then everything that it
    knows is what the definition says. The only other answer is 416, for an animation. A larger picture gets 413. -/
theorem learned_shows {any : Any} {s : State} {f : File} {cs : List Chunk} {now : PngKnown} {h : Header} {l : Look} (small : f.size < 2 ^ 32)
    (all : chunks f f.size 8 = .ok cs) (order : ordered cs = .ok ()) (image : ∃ c ∈ cs, c.type = "IDAT")
    (head : header ((find cs "IHDR").getD .empty) = .ok h) (known : look h cs = .ok l) (wide : h.w ≤ 16384) (high : h.h ≤ 16384)
    (learns : Learns any s f now) (here : typeAt f now.at "IDAT" = true) :
    (pngInfoEnds any s now = 0 ∧ ∃ i, readInfo cs = .ok i ∧ Knows any f now i ∧ i.Shows l) ∨
      (pngInfoEnds any s now = 416 ∧ (find (cs.takeWhile (·.type ≠ "IDAT")) "acTL").isSome) := by
  obtain ⟨i, knows, ⟨steps, rest, _, ok, reads, _⟩, _⟩ := learned small all image learns
  obtain ⟨c, _, one, more⟩ := head_of ok
  have is : c.type = "IDAT" := ((chunk_of one).2.2 "IDAT" rfl).mpr here
  obtain ⟨tail, rfl⟩ : ∃ tail, rest = c :: tail := by
    rcases more with ⟨_, rfl⟩ | ⟨_, tail, rfl, _⟩
    · exact ⟨[], rfl⟩
    · exact ⟨tail, rfl⟩
  have right := info_statement cs h l order image head known wide high
  rw [reads, Info.follow, ite_eq_right (by rw [is]; decide), ite_eq_left is] at right
  rw [reads, Info.follow, ite_eq_right (by rw [is]; decide), ite_eq_left is, ends_same any s knows]
  by_cases first : i.type = 3 ∧ i.entries = 0
  · rw [ite_eq_left first] at right; exact absurd right.1 (by decide)
  rw [ite_eq_right first] at right ⊢
  by_cases second : i.moving = true ∧ ¬i.framed = true
  · rw [ite_eq_left second] at right ⊢; exact .inr ⟨rfl, right.2⟩
  · rw [ite_eq_right second] at right ⊢; rw [ite_eq_right first, ite_eq_right second]; exact .inl ⟨rfl, i, rfl, knows, right⟩

/-- info: 'Kotsubu.Spec.Png.Places.learned_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms learned_shows

end Kotsubu.Spec.Png.Places
