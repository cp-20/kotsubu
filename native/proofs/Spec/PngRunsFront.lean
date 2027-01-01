import Spec.PngRunsRows

/-! # The chunks in front of the image data, in a run

For a valid file, the reader goes from chunk to chunk and gets to the first one with image data. Then it knows what
`readInfo` says about all chunks. -/

namespace Kotsubu.Spec.Png.Runs

open Places Followed ReadFacts

/- ---- What stays true about the samples ---- -/

/-- What the reader knows about the samples at any time -/
structure Steady (i : Info) : Prop where
  depth : i.depth ∈ depthsOf i.type
  grays : i.type = 0 → i.depth < 8 → i.entries ≠ 0
  gamma : usefulGamma i.gamma = i.gamma
  sides : 0 < i.w ∧ 0 < i.h ∧ i.w ≤ 16384 ∧ i.h ≤ 16384

theorem useful_twice (n : Nat) : usefulGamma (usefulGamma n) = usefulGamma n := by
  unfold usefulGamma; split <;> simp_all

theorem steady_begin {data : File} {i : Info} (ok : Info.begin data = .ok i) : Steady i := by
  unfold Info.begin at ok
  by_cases a : data.size = 13
  · rw [ite_eq_right (by simpa using a)] at ok
    by_cases b : (depthsOf (data.get! 9).toNat).contains (data.get! 8).toNat
    · simp only [b, not_true_eq_false, ite_false] at ok
      by_cases c : big32 data 0 > 16384 ∨ big32 data 4 > 16384
      · simp only [c, ite_true] at ok; cases ok
      · by_cases d : big32 data 0 = 0 ∨ big32 data 4 = 0
        · simp only [c, d, ite_true, ite_false] at ok; cases ok
        · simp only [c, d, ite_false] at ok
          cases ok
          refine ⟨by simpa using b, fun zero few => ?_, rfl, by dsimp only; omega⟩
          dsimp only at zero few ⊢
          rw [ite_eq_left ⟨zero, few⟩]
          exact Nat.ne_of_gt (Nat.two_pow_pos _)
    · simp only [b, Bool.false_eq_true, not_false_eq_true, ite_true] at ok; cases ok
  · rw [ite_eq_left a] at ok; cases ok

theorem steady_chunk {i j : Info} {c : Chunk} (s : Steady i) (ok : i.chunk c = .ok j) : Steady j := by
  obtain ⟨depth, grays, gamma, sides⟩ := s
  unfold Info.chunk at ok
  split at ok
  · cases ok
    unfold Info.colors; split
    · exact ⟨depth, grays, gamma, sides⟩
    · next three => exact ⟨depth, fun zero => by dsimp only at zero; omega, gamma, sides⟩
  · cases ok
    unfold Info.hidden; (repeat' split) <;> exact ⟨depth, grays, gamma, sides⟩
  · cases ok; split <;> exact ⟨depth, grays, gamma, sides⟩
  · cases ok; exact ⟨depth, grays, gamma, sides⟩
  · cases ok; split
    · exact ⟨depth, grays, useful_twice _, sides⟩
    · exact ⟨depth, grays, gamma, sides⟩
  · split at ok
    · cases ok
    · cases ok; exact ⟨depth, grays, gamma, sides⟩
  · cases ok; exact ⟨depth, grays, gamma, sides⟩
  · cases ok; exact ⟨depth, grays, gamma, sides⟩

/-- At the image data, a palette has colors, too. -/
theorem reads_steady {cs : List Chunk} {i : Info} (ok : readInfo cs = .ok i) : Steady i ∧ (i.type = 3 → i.entries ≠ 0) := by
  have follows : ∀ {cs : List Chunk} {i j : Info}, Steady i → i.follow cs = .ok j → Steady j ∧ (j.type = 3 → j.entries ≠ 0) := by
    intro cs
    induction cs with
    | nil => intro _ _ _ ok; cases ok
    | cons c cs ih =>
      intro i j s ok
      rw [Info.follow] at ok
      split at ok
      · cases ok
      · split at ok
        · split at ok
          · cases ok
          · next colors =>
            split at ok
            · cases ok
            · cases ok; exact ⟨s, fun three zero => colors ⟨three, zero⟩⟩
        · cases next : i.chunk c with
          | error e => rw [next] at ok; cases ok
          | ok k => rw [next] at ok; exact ih (steady_chunk s next) ok
  cases cs with
  | nil => cases ok
  | cons c cs =>
    rw [readInfo] at ok
    split at ok
    · cases begins : Info.begin c.data with
      | error e => rw [begins] at ok; cases ok
      | ok k => rw [begins] at ok; exact follows (steady_begin begins) ok
    · cases ok

/- ---- The place of the reader ---- -/

/-- The reader is behind the chunks `done`, and the others follow. -/
structure Place (f : File) (cs : List Chunk) (at' : Nat) (done rest : List Chunk) : Prop where
  all : cs = done ++ rest
  there : ∃ steps, chunks f steps at' = .ok rest

/-- A chunk, as the reader sees it -/
theorem chunk_is {f : File} {i : Nat} {c : Chunk} (ok : chunk f i = .ok c) :
    c = ⟨String.ofList ((f.extract (i + 4) (i + 8)).toList.map fun b : UInt8 => Char.ofNat b.toNat), f.extract (i + 8) (i + 8 + lengthAt f i)⟩ := by
  unfold chunk at ok
  obtain ⟨n, length, ok⟩ := bind_ok.mp ok
  obtain rfl := number_of length
  obtain ⟨_, ok⟩ := part_ok.mp ok
  obtain ⟨_, ok⟩ := part_ok.mp ok
  obtain ⟨_, ok⟩ := rule_ok.mp ok
  obtain ⟨_, _, ok⟩ := bind_ok.mp ok
  obtain ⟨_, ok⟩ := part_ok.mp ok
  obtain ⟨_, ok⟩ := rule_ok.mp ok
  exact (pure_ok.mp ok).symm

/-- The next chunk, which is complete, and what comes behind it -/
theorem Place.next {f : File} {cs : List Chunk} {at' : Nat} {done rest : List Chunk} (place : Place f cs at' done rest) :
    ∃ c more, rest = c :: more ∧ chunk f at' = .ok c ∧ c.data.size = lengthAt f at' ∧ at' + 12 + lengthAt f at' ≤ f.size ∧
      (c.type = "IEND" ∧ more = [] ∨ c.type ≠ "IEND" ∧ Place f cs (at' + 12 + lengthAt f at') (done ++ [c]) more) := by
  obtain ⟨steps, ok⟩ := place.there
  obtain ⟨c, steps', one, more⟩ := head_of ok
  obtain ⟨size, fits⟩ := size_of one
  rcases more with ⟨last, rfl⟩ | ⟨goes, more, rfl, next⟩
  · exact ⟨c, [], rfl, one, size, fits, .inl ⟨last, rfl⟩⟩
  · exact ⟨c, more, rfl, one, size, fits, .inr ⟨goes, by rw [place.all]; simp, steps', by rw [← size]; exact next⟩⟩

/- ---- The steps ---- -/

/-- The reader is in front of the image data. When it gets there, it knows `last`. -/
structure Fronted (f : File) (cs : List Chunk) (last : Info) (n : Now) : Prop where
  here : ∃ info done rest, n = { stage := .front info, at' := n.at' } ∧ Place f cs n.at' done rest ∧ (∀ c ∈ done, c.type ≠ "IDAT") ∧
    match info with
    | none => readInfo rest = .ok last
    | some i => i.follow rest = .ok last ∧ Steady i

/-- The first image data is there. -/
structure Begins (f : File) (cs : List Chunk) (at' : Nat) (last : Info) : Prop where
  place : ∃ done c more, Place f cs at' done (c :: more) ∧ c.type = "IDAT" ∧ ∀ d ∈ done, d.type ≠ "IDAT"
  steady : Steady last
  colors : last.type = 3 → last.entries ≠ 0

theorem front_step {setup : Setup} {f : File} {cs : List Chunk} {last : Info} {n : Now} {info : Option Info} (small : f.size ≤ 8 * 2 ^ 20)
    (few : last.w * last.h ≤ 12000000) (at_ : n.stage = .front info) (good : Fronted f cs last n) :
    (Fronted f cs last (front setup f n info) ∧ n.at' < (front setup f n info).at' ∧ (front setup f n info).at' ≤ f.size) ∨
      (Begins f cs n.at' last ∧ front setup f n info = { stage := .rows (planOf setup f last).1, at' := n.at', numbers := (planOf setup f last).2 }) := by
  obtain ⟨info', done, rest, is, place, none', known⟩ := good.here
  rw [is] at at_
  cases at_
  obtain ⟨c, more, rfl, one, size, fits, follows⟩ := place.next
  obtain ⟨_, _, names⟩ := chunk_of one
  have image := names "IDAT" rfl
  have head := names "IHDR" rfl
  have same := chunk_is one
  -- The answer of a chunk whose data the reader accepts
  have goes {i : Info} (other : c.type ≠ "IDAT") (follow : i.follow more = .ok last) (steady : Steady i)
      (order : (typeAt f n.at' "IHDR") = info.isNone)
      (ok : (match info with | none => Info.begin c.data | some i => i.chunk c) = .ok i) :
      front setup f n info = { n with stage := .front (some i), at' := n.at' + 12 + lengthAt f n.at' } ∧
        Fronted f cs last (front setup f n info) := by
    have no : ¬typeAt f n.at' "IDAT" = true := fun h => other (image.mpr h)
    have step : front setup f n info = { n with stage := .front (some i), at' := n.at' + 12 + lengthAt f n.at' } := by
      unfold front
      rw [ite_eq_right (by simp only [order, ne_eq, not_true_eq_false, or_false]; omega), ite_eq_right no, ite_eq_right (by omega)]
      rw [same] at ok
      cases info with
      | none => dsimp only at ok ⊢; rw [ok]
      | some i => dsimp only at ok ⊢; rw [ok]
    refine ⟨step, ?_⟩
    rw [step]
    have behind : Place f cs (n.at' + 12 + lengthAt f n.at') (done ++ [c]) more := by
      rcases follows with ⟨_, rfl⟩ | ⟨_, behind⟩
      · cases follow
      · exact behind
    refine ⟨some i, done ++ [c], more, by rw [is], behind, fun d hd => ?_, follow, steady⟩
    rcases List.mem_append.mp hd with old | new
    · exact none' d old
    · rw [List.mem_singleton.mp new]; exact other
  cases info with
  | none =>
    dsimp only at known
    rw [readInfo] at known
    by_cases is' : c.type = "IHDR"
    · rw [ite_eq_left is'] at known
      cases begins : Info.begin c.data with
      | error e => rw [begins] at known; cases known
      | ok i =>
        rw [begins] at known
        obtain ⟨step, fronted⟩ := goes (by rw [is']; decide) known (steady_begin begins) (by rw [head.mp is']; rfl) begins
        exact .inl ⟨fronted, by rw [step]; dsimp only; omega, by rw [step]; exact fits⟩
    · rw [ite_eq_right is'] at known; cases known
  | some i =>
    obtain ⟨known, steady⟩ := known
    rw [Info.follow] at known
    by_cases is' : c.type = "IHDR"
    · rw [ite_eq_left is'] at known; cases known
    rw [ite_eq_right is'] at known
    have order : typeAt f n.at' "IHDR" = false := by simpa using fun h => is' (head.mpr h)
    by_cases data : c.type = "IDAT"
    · rw [ite_eq_left data] at known
      by_cases empty : i.type = 3 ∧ i.entries = 0
      · rw [ite_eq_left empty] at known; cases known
      rw [ite_eq_right empty] at known
      by_cases moves : i.moving = true ∧ ¬i.framed = true
      · rw [ite_eq_left moves] at known; cases known
      rw [ite_eq_right moves] at known
      cases known
      refine .inr ⟨⟨⟨done, c, more, place, data, none'⟩, steady, fun three zero => empty ⟨three, zero⟩⟩, ?_⟩
      unfold front
      rw [ite_eq_right (by simp only [order, Option.isNone_some, ne_eq, not_true_eq_false, or_false]; omega), ite_eq_left (image.mp data)]
      dsimp only
      rw [ite_eq_right empty, ite_eq_right moves, ite_eq_right (by omega), is]
    · rw [ite_eq_right data] at known
      cases next : i.chunk c with
      | error e => rw [next] at known; cases known
      | ok j =>
        rw [next] at known
        obtain ⟨step, fronted⟩ := goes data known (steady_chunk steady next) (by rw [order]; rfl) next
        exact .inl ⟨fronted, by rw [step]; dsimp only; omega, by rw [step]; exact fits⟩

/-- info: 'Kotsubu.Spec.Png.Runs.front_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms front_step

end Kotsubu.Spec.Png.Runs
