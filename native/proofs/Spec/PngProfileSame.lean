import Spec.PngInfoSame
import Spec.StreamCalls

/-! # The color profile that png-reader.c keeps is the one of the definition

png_read_profile() looks at the first bytes of the decompressed profile. If they are the header of
one for these samples, it gets the others and keeps all of them. Its proof shows that both calls of the
decompressor get the whole stream, and that the kept bytes are what they have given. Here follows,
with StreamCalls.lean, that these are the bytes of the definition. -/

namespace Kotsubu.Spec.Png.Places

open InfoFollowed ReadFacts

/-- The first zero of a chunk, or its end, or 80: what the loop in png-reader.c finds -/
structure Zero (data : File) (name : Nat) : Prop where
  most : name ≤ 80 ∧ name ≤ data.size
  before : ∀ k, k < name → (data.get! k).toNat ≠ 0
  there : name = 80 ∨ name = data.size ∨ (data.get! name).toNat = 0

/-- What the definition does with the bytes behind the name -/
def judged (h : Header) (profile : File) : Read (Option File) := do
  if profile.size < 132 then return none
  let size ← big profile 0 4
  let gray := h.type = .gray ∨ h.type = .grayAlpha
  let counts := hasAt profile 36 (ascii "acsp") && hasAt profile 16 (ascii (if gray then "GRAY" else "RGB ")) &&
    132 + 12 * (← big profile 128 4) ≤ size
  if !counts then return none
  rule "a color profile has the size that it says" (size = profile.size)
  return some profile

theorem has_zero (data : File) (i : Nat) : hasAt data i [0] = true ↔ i < data.size ∧ (data.get! i).toNat = 0 := by
  simp [hasAt, List.zipIdx]; omega

/-- The compressed data begins where the program in C says. -/
theorem compressed_same (any : Any) (s : State) (h : Header) {data : File} {d : Nat → Nat} {name : Nat} (has : Has d data) (zero : Zero data name)
    (small : data.size < 2 ^ 31) :
    Png.profile h data = (let place := pngInfoCompressed any s d data.size name
      if place = 0 then pure none else do judged h (← unchecked (data.extract place data.size) 0).1) := by
  have length : ((List.range 80).find? fun i => hasAt data i [0]).getD 0 = if name < 80 ∧ name < data.size then name else 0 := by
    by_cases found : name < 80 ∧ name < data.size
    · rw [ite_eq_left found]
      have is : (List.range 80).find? (fun i => hasAt data i [0]) = some name := by
        rw [List.find?_range_eq_some]
        refine ⟨(has_zero data name).mpr ⟨found.2, ?_⟩, List.mem_range.mpr found.1, fun k hk => ?_⟩
        · rcases zero.there with e | e | e
          · omega
          · omega
          · exact e
        · have := zero.before k hk
          have no : ¬hasAt data k [0] = true := fun yes => this ((has_zero data k).mp yes).2
          simpa using no
      rw [is]; rfl
    · rw [ite_eq_right found]
      have is : (List.range 80).find? (fun i => hasAt data i [0]) = none := by
        rw [List.find?_range_eq_none]
        intro k hk
        have no : ¬hasAt data k [0] = true := fun yes => by
          obtain ⟨inside, value⟩ := (has_zero data k).mp yes
          have := zero.most
          exact zero.before k (by omega) value
        simpa using no
      rw [is]; rfl
  unfold Png.profile
  simp only [length]
  have most := zero.most
  by_cases good : name ≠ 0 ∧ name < 80 ∧ name + 2 < data.size ∧ (data.get! (name + 1)).toNat = 0
  · obtain ⟨a, b, c, e⟩ := good
    have place : pngInfoCompressed any s d data.size name = name + 2 := by
      unfold pngInfoCompressed
      have : d ((name + 1) % 2 ^ 32) = 0 := by rw [show (name + 1) % 2 ^ 32 = name + 1 by omega, has _ (by omega)]; exact e
      simp [this, a, b, show (name + 2) % 4294967296 = name + 2 by omega, c]
    have zero' : data.get! (name + 1) = 0 := UInt8.toNat_inj.mp e
    simp only [place]
    have is : (if name < 80 ∧ name < data.size then name else 0) = name := ite_eq_left ⟨b, by omega⟩
    have no : ¬(name = 0 ∨ data.size ≤ name + 2 ∨ data.get! (name + 1) ≠ 0) := by
      rintro (e | e | e)
      · exact a e
      · omega
      · exact e zero'
    have some' : name + 2 ≠ 0 := by omega
    simp only [is]
    rw [ite_eq_right no, ite_eq_right some']
    unfold judged
    cases unchecked (data.extract (name + 2) data.size) 0 with
    | error e => rfl
    | ok pair => rfl
  · have place : pngInfoCompressed any s d data.size name = 0 := by
      unfold pngInfoCompressed
      rw [ite_eq_right]
      intro all
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at all
      obtain ⟨⟨⟨a, b⟩, c⟩, e⟩ := all
      apply good
      rw [show (name + 2) % 2 ^ 32 = name + 2 by omega] at c
      rw [show (name + 1) % 2 ^ 32 = name + 1 by omega, has _ (by omega)] at e
      exact ⟨a, b, c, by simpa using e⟩
    simp only [place, ite_true]
    have bad : (if name < 80 ∧ name < data.size then name else 0) = 0 ∨ data.size ≤ (if name < 80 ∧ name < data.size then name else 0) + 2 ∨
        data.get! ((if name < 80 ∧ name < data.size then name else 0) + 1) ≠ 0 := by
      by_cases inside : name < 80 ∧ name < data.size
      · simp only [ite_eq_left inside]
        by_cases a : name = 0
        · exact .inl a
        · by_cases c : name + 2 < data.size
          · refine .inr (.inr fun e => good ⟨a, inside.1, c, by rw [e]; rfl⟩)
          · exact .inr (.inl (by omega))
      · simp only [ite_eq_right inside]; exact .inl trivial
    rw [ite_eq_left bad]

/-- The decision about the header is that of the definition, for the first `had` bytes of the profile: at least
    132 of them, or all if there are fewer. -/
theorem header_same (any : Any) (s : State) (h : Header) {profile start : File} {d : Nat → Nat} {p : Option File} (has : Has d start)
    (first : ∃ rest, profile = start ++ rest) (enough : 132 ≤ start.size ∨ start = profile) (small : start.size < 2 ^ 32)
    (ok : judged h profile = .ok p) :
    (pngInfoProfile any s (if h.type = .gray ∨ h.type = .grayAlpha then 0 else 1) d start.size ≠ 0 ↔ p.isSome) ∧
      ∀ whole, p = some whole → whole = profile ∧ big32 start 0 = profile.size := by
  obtain ⟨rest, first⟩ := first
  have same (k : Nat) (hk : k < start.size) : profile.get! k = start.get! k := by
    rw [first, get_at (by rw [ByteArray.size_append]; omega), get_at hk, ByteArray.getElem_append_left hk]
  have longer : start.size ≤ profile.size := by rw [first, ByteArray.size_append]; omega
  unfold judged at ok
  by_cases short : profile.size < 132
  · rw [ite_eq_left short] at ok
    cases pure_ok.mp ok
    have : start.size < 132 := by omega
    refine ⟨by simp [pngInfoProfile, this], fun _ no => by cases no⟩
  rw [ite_eq_right short] at ok
  have long : 132 ≤ start.size := by
    rcases enough with e | e
    · exact e
    · rw [e]; omega
  obtain ⟨size, os, ok⟩ := bind_ok.mp ok
  obtain ⟨parts, op, ok⟩ := bind_ok.mp ok
  have number (i : Nat) (hi : i + 3 < 132) : big32 profile i = big32 start i := by
    simp only [big32]; rw [same i (by omega), same (i + 1) (by omega), same (i + 2) (by omega), same (i + 3) (by omega)]
  have size' := big32_of os
  have parts' := big32_of op
  rw [number 0 (by omega)] at size'
  rw [number 128 (by omega)] at parts'
  subst size' parts'
  have letters (i : Nat) (hi : i + 3 < 132) (type : String) (a b c e : Nat) (is : ascii type = [a, b, c, e]) (ha : a < 256) (hb : b < 256) (hc : c < 256) (he : e < 256) :
      hasAt profile i (ascii type) = decide (big32 start i = 2 ^ 24 * a + 2 ^ 16 * b + 2 ^ 8 * c + e) := by
    rw [← number i hi, Bool.eq_iff_iff, decide_eq_true_eq]
    have w := (profile.get! i).toNat_lt; have x := (profile.get! (i + 1)).toNat_lt
    have y := (profile.get! (i + 2)).toNat_lt; have z := (profile.get! (i + 3)).toNat_lt
    simp only [hasAt, is, big32, List.length_cons, List.length_nil, List.zipIdx_cons, List.zipIdx_nil, List.all_cons, List.all_nil,
      Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Nat.zero_add, Nat.reduceAdd, Nat.add_zero]
    constructor
    · rintro ⟨_, h1, h2, h3, h4⟩; rw [h1, h2, h3, h4]
    · intro h; refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  have mark := letters 36 (by omega) "acsp" 97 99 115 112 rfl (by decide) (by decide) (by decide) (by decide)
  have gray := letters 16 (by omega) "GRAY" 71 82 65 89 rfl (by decide) (by decide) (by decide) (by decide)
  have color := letters 16 (by omega) "RGB " 82 71 66 32 rfl (by decide) (by decide) (by decide) (by decide)
  have n0 := has.number (i := 0) (by omega)
  have n16 := has.number (i := 16) (by omega)
  have n36 := has.number (i := 36) (by omega)
  have n128 := has.number (i := 128) (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at n0 n16 n36 n128
  -- Both sides decide with the same numbers.
  have answer : ∀ kind : Int, (pngInfoProfile any s kind d start.size ≠ 0) ↔
      start.size ≤ big32 start 0 ∧ big32 start 16 = (if kind ≠ 0 then 1380401696 else 1196573017) ∧ big32 start 36 = 1633907568 ∧
        big32 start 128 ≤ (big32 start 0 - 132) / 12 := by
    intro kind
    unfold pngInfoProfile
    rw [n0, n16, n36, n128, ite_eq_right (by simpa using long)]
    by_cases fits : start.size ≤ big32 start 0
    · have low : big32 start 0 < 2 ^ 32 := by
        have := (start.get! 0).toNat_lt; have := (start.get! (0 + 1)).toNat_lt; have := (start.get! (0 + 2)).toNat_lt; have := (start.get! (0 + 3)).toNat_lt
        simp only [big32]; omega
      dsimp only
      rw [show (big32 start 0 + (2 ^ 32 - 132)) % 2 ^ 32 = big32 start 0 - 132 by omega]
      by_cases none' : kind = 0 <;> simp [fits, none', and_assoc]
    · simp [fits]
  have decided : (hasAt profile 36 (ascii "acsp") && hasAt profile 16 (ascii (if h.type = .gray ∨ h.type = .grayAlpha then "GRAY" else "RGB ")) &&
      decide (132 + 12 * big32 start 128 ≤ big32 start 0)) = true ↔
      big32 start 36 = 1633907568 ∧ big32 start 16 = (if h.type = .gray ∨ h.type = .grayAlpha then 1196573017 else 1380401696) ∧ 132 + 12 * big32 start 128 ≤ big32 start 0 := by
    by_cases kind : h.type = .gray ∨ h.type = .grayAlpha
    · simp only [ite_eq_left kind, mark, gray]; simp [and_assoc]
    · simp only [ite_eq_right kind, mark, color]; simp [and_assoc]
  rw [answer]
  by_cases counts : big32 start 36 = 1633907568 ∧ big32 start 16 = (if h.type = .gray ∨ h.type = .grayAlpha then 1196573017 else 1380401696) ∧ 132 + 12 * big32 start 128 ≤ big32 start 0
  · have yes := decided.mpr counts
    simp only [yes, Bool.not_true, Bool.false_eq_true, ite_false] at ok
    obtain ⟨right, ok⟩ := rule_ok.mp ok
    cases pure_ok.mp ok
    have right : big32 start 0 = profile.size := by simpa using right
    refine ⟨⟨fun _ => rfl, fun _ => ⟨by omega, ?_, counts.1, by omega⟩⟩, fun whole is => ⟨(Option.some.inj is).symm, right⟩⟩
    rw [counts.2.1]
    by_cases kind : h.type = .gray ∨ h.type = .grayAlpha <;> simp [kind]
  · have no : ¬_ = true := fun yes => counts (decided.mp yes)
    simp only [Bool.not_eq_true] at no
    simp only [no, Bool.not_false, ite_true] at ok
    cases pure_ok.mp ok
    refine ⟨⟨fun all => absurd ⟨all.2.2.1, ?_, by omega⟩ counts, fun no => by cases no⟩, fun _ no => by cases no⟩
    rw [all.2.1]
    by_cases kind : h.type = .gray ∨ h.type = .grayAlpha <;> simp [kind]

/-- What png-reader.c does with a valid profile, whatever parts the calls of the decompressor give. The bytes are the
    first ones of the profile. The decision about them is right as soon as there are 132 of them or the stream is
    complete. If the profile counts, the first number is its size, so all of it is there when the stream is complete,
    and never more. The stream never seems wrong, and nothing is missing. -/
theorem profile_kept (any : Any) (s : State) (h : Header) {data : File} {d : Nat → Nat} {name : Nat} {p : Option File} (has : Has d data)
    (zero : Zero data name) (small : data.size < 2 ^ 31) (ok : Png.profile h data = .ok p) :
    let place := pngInfoCompressed any s d data.size name
    (place = 0 → p = none) ∧ (place ≠ 0 → ∀ t parts, Streams.Calls (data.extract place data.size) t parts →
      let got : File := ⟨parts.flatten.toArray⟩
      ∃ profile : File, parts.flatten <+: profile.data.toList ∧
        (t.status = .complete ∧ parts.flatten = profile.data.toList ∨ t.status = .running ∧
          ((Streams.step (data.extract place data.size) t).status = .running ∨ (Streams.step (data.extract place data.size) t).status = .complete)) ∧
        ((132 ≤ got.size ∨ t.status = .complete) → got.size < 2 ^ 32 →
          (pngInfoProfile any s (if h.type = .gray ∨ h.type = .grayAlpha then 0 else 1) (bytesAt got 0) got.size ≠ 0 ↔ p.isSome) ∧
          ∀ whole, p = some whole → whole = profile ∧ big32 got 0 = profile.size)) := by
  rw [compressed_same any s h has zero small] at ok
  generalize pngInfoCompressed any s d data.size name = place at ok
  refine ⟨fun none' => ?_, fun named t parts calls => ?_⟩
  · simp only [none', ite_true] at ok; exact (pure_ok.mp ok).symm
  simp only [ite_eq_right named] at ok
  obtain ⟨⟨profile, stop⟩, inflated, ok⟩ := bind_ok.mp ok
  obtain ⟨first, status⟩ := Streams.calls_statement (data.extract place data.size) .empty t parts profile stop (by simpa using inflated) calls
  refine ⟨profile, first, ?_, fun enough little => ?_⟩
  · rcases status with done | ⟨runs, next⟩
    · exact .inl done
    · exact .inr ⟨runs, next rfl⟩
  obtain ⟨rest, all⟩ := first
  have whole : profile = (⟨parts.flatten.toArray⟩ : File) ++ (⟨rest.toArray⟩ : File) := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    simp [← all]
  refine header_same any s h (fun k _ => by simp [bytesAt]) ⟨_, whole⟩ ?_ little ok
  rcases enough with e | e
  · exact .inl e
  · rcases status with ⟨_, same⟩ | ⟨runs, _⟩
    · right; apply ByteArray.ext; apply Array.toList_inj.mp; simpa using same
    · rw [e] at runs; cases runs

/-- info: 'Kotsubu.Spec.Png.Places.profile_kept' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms profile_kept

end Kotsubu.Spec.Png.Places
