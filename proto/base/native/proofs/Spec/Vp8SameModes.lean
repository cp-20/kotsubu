import Spec.Vp8SameSmall
import Spec.Vp8ModeRows

/-! # The program in C that follows the reader of VP8 modes is the one in Lean

The proofs of the C code use a program of their own (native/proofs/memory/vp8-modes.h), and
Vp8ModeFollowed.lean is its translation. CBMC proves that the reader asks for each bool with the
probability that this program wants, and gives it the answer. Here, the program gets the bools of the
same data as `nextModes` in Vp8ModePlaces.lean, and has the same modes and edges at the end. -/

namespace Kotsubu.Spec.Vp8.ModeSame

open ModeFollowed
open Places (nextSmall readSmall modeProbs Squares Coder bool edgeFits nextModes ModeProbs Neighbours nextSegment nextColor)

/-- One bool, or one of the 16 squares, which come between the first modes and that of the colors -/
def answer (any : Any) (data : File) (x : State × Coder) : State × Coder :=
  if x.1.saidModes.question = 8 ∧ x.1.saidModes.brightness = 10 ∧ x.1.saidSquares.count < 16 then
    match ask any x.1 (bool data) id (vp8SmallChance any x.1) 7 0 x.2 with
    | some (v, c) => (vp8SaysSquare any x.1 v, c)
    | none => x
  else
    let (one, c) := bool data (vp8ModeChance any x.1).toNat x.2
    (vp8ModeAnswer any x.1 one.toNat, c)

/-- After any number of answers. The program asks nothing behind the last mode. -/
inductive Gets (any : Any) (data : File) : State × Coder → State × Coder → Prop
  | here {x} : Gets any data x x
  | next {x y} : x.1.saidModes.question ≠ 11 → Gets any data (answer any data x) y → Gets any data x y

/-- The program in C has the same probabilities. -/
structure KnowProbs (p : ModeProbs) (s : State) : Prop where
  map : s.saidProbs.map ≠ 0 ↔ p.segments.isSome
  segment : ∀ a ∈ p.segments, ∀ i, i < 3 → s.saidProbs.segment i = a[i]!
  skips : s.saidProbs.skips ≠ 0 ↔ p.skip.isSome
  skip : ∀ v ∈ p.skip, s.saidProbs.skip = v

/-- Both have the same edges, and the same modes of the first n squares. -/
structure KnowSquares (m : Squares) (n : Nat) (s : State) : Prop where
  count : s.saidSquares.count = n
  up : ∀ i, i < 4 → s.saidSquares.up i = m.up[i]!
  side : ∀ i, i < 4 → s.saidSquares.side i = m.side[i]!
  size : m.small.size = n
  small : ∀ i, i < n → s.saidSquares.small i = m.small[i]!
  upFits : edgeFits m.up
  sideFits : edgeFits m.side

/-- The program in C has read these modes, and only has other modes and edges than before. -/
structure ReadModes (m : Neighbours) (s t : State) : Prop where
  question : t.saidModes.question = 11
  segment : t.saidModes.segment = m.next.segment
  skipped : t.saidModes.skipped = m.next.skipped.toNat
  brightness : t.saidModes.brightness = m.next.brightness
  color : t.saidModes.color = m.next.color
  up : ∀ i, i < 4 → t.saidSquares.up i = m.up[i]!
  side : ∀ i, i < 4 → t.saidSquares.side i = m.side[i]!
  small : m.next.brightness = 10 → ∀ i, i < 16 → t.saidSquares.small i = m.next.small[i]!
  upFits : edgeFits m.up
  sideFits : edgeFits m.side
  probs : t.saidProbs = s.saidProbs
  row : t.saidRow = s.saidRow

def FollowsModes : Prop :=
  ∀ (any : Any) (data : File) (p : ModeProbs) (up side : Array Nat) (s : State) (c : Coder),
    KnowProbs p s → KnowSquares ⟨up, side, #[]⟩ 0 s →
    let (m, last) := nextModes p data up side c
    ∃ t, Gets any data (vp8SaysModes any s, c) (t, last) ∧ ReadModes m s t

variable {any : Any} {data : File}

theorem Gets.trans {x y z : State × Coder} (a : Gets any data x y) (b : Gets any data y z) : Gets any data x z := by
  induction a with
  | here => exact b
  | next on _ ih => exact .next on (ih b)

/-- One bool that belongs to no square -/
theorem Gets.one {s : State} {c d : Coder} {p : Nat} {b : Bool} (h : bool data p c = (b, d)) (chance : vp8ModeChance any s = p)
    (on : s.saidModes.question ≠ 11) (no : ¬(s.saidModes.question = 8 ∧ s.saidModes.brightness = 10 ∧ s.saidSquares.count < 16)) :
    Gets any data (s, c) (vp8ModeAnswer any s b.toNat, d) := by
  refine .next on ?_
  have : answer any data (s, c) = (vp8ModeAnswer any s b.toNat, d) := by
    unfold answer
    rw [ite_eq_right no]
    simp only [chance, Int.toNat_natCast, h]
  rw [this]
  exact .here

theorem in_byte {v : Nat} (h : v < 256) : ((v : Int) % 2 ^ 8).toNat = v := by omega

theorem same_table : ∀ a, a < 10 → ∀ l, l < 10 → vp8ModeProbs[a]![l]! = modeProbs a l := by decide +kernel

theorem fits {xs : Array Nat} (h : edgeFits xs) {i : Nat} (hi : i < 4) : xs[i]! < 10 := by
  have lt : i < xs.size := by rw [h.1]; exact hi
  rw [getElem!_pos xs i lt]
  exact h.2 _ (Array.getElem_mem lt)

/-- The step of `readSmall` -/
def square1 (data : File) (x : Squares × Coder) (i : Nat) : Squares × Coder :=
  let (v, c) := nextSmall (bool data) id ((modeProbs x.1.up[i % 4]! x.1.side[i / 4]!)[·]!) x.2
  (⟨x.1.up.set! (i % 4) v, x.1.side.set! (i / 4) v, x.1.small.push v⟩, c)

theorem square_step {m : Squares} {n : Nat} {s : State} (c : Coder) (know : KnowSquares m n s) (hn : n < 16)
    (q : s.saidModes.question = 8) (b : s.saidModes.brightness = 10) :
    ∃ t, answer any data (s, c) = (t, (square1 data (m, c) n).2) ∧ KnowSquares (square1 data (m, c) n).1 (n + 1) t ∧
      t.saidModes = s.saidModes ∧ t.saidProbs = s.saidProbs ∧ t.saidRow = s.saidRow := by
  have hx : n % 4 < 4 := by omega
  have hy : n / 4 < 4 := by omega
  have ix : (Int.tmod s.saidSquares.count 4).toNat = n % 4 := by
    rw [know.count, Int.tmod_eq_emod_of_nonneg (by omega)]; omega
  have iy : (s.saidSquares.count.tdiv 4).toNat = n / 4 := by
    rw [know.count, Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  have above := fits know.upFits hx
  have left := fits know.sideFits hy
  have chance : vp8SmallChance any s = ((modeProbs m.up[n % 4]! m.side[n / 4]!)[·]!) := by
    funext q
    unfold vp8SmallChance vp8SquareAbove vp8SquareLeft
    rw [ix, iy, know.up _ hx, know.side _ hy, Nat.mod_eq_of_lt (show m.up[n % 4]! < 16 by omega),
      Nat.mod_eq_of_lt (show m.side[n / 4]! < 16 by omega), same_table _ above _ left]
  have valid : (nextSmall (bool data) id ((modeProbs m.up[n % 4]! m.side[n / 4]!)[·]!) c).1 < 10 := by
    have h := Places.Fast.valid_mode (bool data) (fun _ => True) ((modeProbs m.up[n % 4]! m.side[n / 4]!)[·]!) (fun _ _ _ => trivial) c trivial
    revert h
    rcases nextSmall (bool data) id ((modeProbs m.up[n % 4]! m.side[n / 4]!)[·]!) c with ⟨v, d⟩
    exact fun h => h.1
  have asks := ModeSame.square any s (bool data) id ((modeProbs m.up[n % 4]! m.side[n / 4]!)[·]!) c
  unfold answer square1
  rw [ite_eq_left ⟨q, b, by rw [know.count]; omega⟩, chance, asks]
  simp only
  generalize nextSmall (bool data) id ((modeProbs m.up[n % 4]! m.side[n / 4]!)[·]!) c = found at valid ⊢
  obtain ⟨v, d⟩ := found
  simp only at valid ⊢
  have byte : ((v : Int) % 2 ^ 8).toNat = v := in_byte (by omega)
  refine ⟨_, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩
  · simp [vp8SaysSquare, know.count]
  · intro i hi
    simp only [vp8SaysSquare, ix, byte, Places.written _ _ _ (show n % 4 < m.up.size by rw [know.upFits.1]; exact hx), know.up i hi, eq_comm]
  · intro i hi
    simp only [vp8SaysSquare, iy, byte, Places.written _ _ _ (show n / 4 < m.side.size by rw [know.sideFits.1]; exact hy), know.side i hi, eq_comm]
  · simp [know.size]
  · intro i hi
    have at_ : s.saidSquares.count.toNat = n := by rw [know.count]; omega
    simp only [vp8SaysSquare, at_, byte, Places.pushed, know.size]
    by_cases here : i = n
    · simp [here]
    · simp only [here, ite_false]; exact know.small i (by omega)
  · exact Places.Fast.set_edge know.upFits hx valid
  · exact Places.Fast.set_edge know.sideFits hy valid

theorem squares {up side : Array Nat} {s : State} (c : Coder) (know : KnowSquares ⟨up, side, #[]⟩ 0 s)
    (q : s.saidModes.question = 8) (b : s.saidModes.brightness = 10) :
    ∃ t, Gets any data (s, c) (t, (readSmall data up side c).2) ∧ KnowSquares (readSmall data up side c).1 16 t ∧
      t.saidModes = s.saidModes ∧ t.saidProbs = s.saidProbs ∧ t.saidRow = s.saidRow := by
  have steps (n : Nat) (hn : n ≤ 16) : let x := (List.range n).foldl (square1 data) (⟨up, side, #[]⟩, c)
      ∃ t, Gets any data (s, c) (t, x.2) ∧ KnowSquares x.1 n t ∧
        t.saidModes = s.saidModes ∧ t.saidProbs = s.saidProbs ∧ t.saidRow = s.saidRow := by
    induction n with
    | zero => exact ⟨s, .here, know, rfl, rfl, rfl⟩
    | succ n ih =>
      obtain ⟨t, gets, same, h1, h2, h3⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      generalize (List.range n).foldl (square1 data) (⟨up, side, #[]⟩, c) = x at gets same ⊢
      obtain ⟨m, d⟩ := x
      obtain ⟨u, one, next, g1, g2, g3⟩ := square_step (any := any) (data := data) d same (by omega) (by rw [h1]; exact q) (by rw [h1]; exact b)
      refine ⟨u, gets.trans (.next (by simp [h1, q]) ?_), next, g1.trans h1, g2.trans h2, g3.trans h3⟩
      rw [one]; exact .here
  exact steps 16 (Nat.le_refl _)


/-! ## The modes before and behind the squares -/

theorem segment_ok {p : ModeProbs} {s : State} (c : Coder) (know : KnowProbs p s) :
    Gets any data (vp8SaysModes any s, c)
      ({ s with saidModes := ⟨if (s.saidProbs.skips != 0) then 3 else 4, (nextSegment data p.segments c).1, 0, -1, -1⟩ }, (nextSegment data p.segments c).2) := by
  cases hp : p.segments with
  | none =>
    have none : s.saidProbs.map = 0 := by simpa [hp] using know.map
    have e : vp8SaysModes any s = { s with saidModes := ⟨if (s.saidProbs.skips != 0) then 3 else 4, 0, 0, -1, -1⟩ } := by
      simp [vp8SaysModes, none]
    rw [e]; exact .here
  | some a =>
    have some : s.saidProbs.map ≠ 0 := by simpa [hp] using know.map
    have e : vp8SaysModes any s = { s with saidModes := ⟨0, 0, 0, -1, -1⟩ } := by simp [vp8SaysModes, some]
    have g (i : Nat) (hi : i < 3) : s.saidProbs.segment i = a[i]! := know.segment a (by simp [hp]) i hi
    rcases h1 : bool data a[0]! c with ⟨b1, c1⟩
    rcases h2 : bool data (if b1 then a[2]! else a[1]!) c1 with ⟨b2, c2⟩
    have all : nextSegment data (.some a) c = (2 * b1.toNat + b2.toNat, c2) := by simp only [nextSegment, h1, h2]
    rw [e, all]
    refine (Gets.one h1 (by simp [vp8ModeChance, g]) (by simp) (by simp)).trans ?_
    have e1 : vp8ModeAnswer any { s with saidModes := ⟨0, 0, 0, -1, -1⟩ } b1.toNat = { s with saidModes := ⟨if b1 then 2 else 1, 0, 0, -1, -1⟩ } := by
      cases b1 <;> simp [vp8ModeAnswer]
    rw [e1]
    refine (Gets.one h2 (by cases b1 <;> simp [vp8ModeChance, g]) (by cases b1 <;> simp) (by cases b1 <;> simp)).trans ?_
    have e2 : vp8ModeAnswer any { s with saidModes := ⟨if b1 then 2 else 1, 0, 0, -1, -1⟩ } b2.toNat =
        { s with saidModes := ⟨if (s.saidProbs.skips != 0) then 3 else 4, (2 * b1.toNat + b2.toNat : Nat), 0, -1, -1⟩ } := by
      cases b1 <;> cases b2 <;> simp [vp8ModeAnswer, vp8SaysSegmentNumber]
    rw [e2]; exact .here

/-- The part of `nextModes` about skipped macroblocks, and the one about brightness -/
def nextSkip (data : File) (skip : Option Nat) (c : Coder) : Bool × Coder :=
  match skip with
  | none => (false, c)
  | some chance => bool data chance c

def nextBrightness (data : File) (up side : Array Nat) (c : Coder) : Nat × Squares × Coder :=
  let (large, c) := bool data 145 c
  if large then
    let (b, c) := bool data 156 c
    let (bit, c) := bool data (if b then 128 else 163) c
    let v := if b then (if bit then 1 else 3) else (if bit then 2 else 0)
    (v, Squares.mk (.replicate 4 v) (.replicate 4 v) #[], c)
  else
    (10, readSmall data up side c)

theorem in_parts (p : ModeProbs) (data : File) (up side : Array Nat) (c : Coder) :
    nextModes p data up side c =
      let (segment, c) := nextSegment data p.segments c
      let (skipped, c) := nextSkip data p.skip c
      let (brightness, squares, c) := nextBrightness data up side c
      let (color, c) := nextColor data c
      (⟨squares.up, squares.side, ⟨segment, skipped, brightness, color, squares.small⟩⟩, c) := by
  unfold nextModes nextSkip nextBrightness
  rfl

theorem skip_ok {p : ModeProbs} {s : State} (c : Coder) (know : KnowProbs p s) (g : Int) :
    Gets any data ({ s with saidModes := ⟨if (s.saidProbs.skips != 0) then 3 else 4, g, 0, -1, -1⟩ }, c)
      ({ s with saidModes := ⟨4, g, (nextSkip data p.skip c).1.toNat, -1, -1⟩ }, (nextSkip data p.skip c).2) := by
  cases hp : p.skip with
  | none =>
    have none : s.saidProbs.skips = 0 := by simpa [hp] using know.skips
    simp only [none, nextSkip, bne_self_eq_false, Bool.false_eq_true, ite_false]
    exact .here
  | some chance =>
    have some : s.saidProbs.skips ≠ 0 := by simpa [hp] using know.skips
    have e : (s.saidProbs.skips != 0) = true := by simp [some]
    have value := know.skip chance (by simp [hp])
    rcases h : bool data chance c with ⟨b, d⟩
    simp only [e, ite_true, nextSkip, h]
    refine (Gets.one h (by simp [vp8ModeChance, value]) (by simp) (by simp)).trans ?_
    have e1 : vp8ModeAnswer any { s with saidModes := ⟨3, g, 0, -1, -1⟩ } b.toNat = { s with saidModes := ⟨4, g, b.toNat, -1, -1⟩ } := by
      cases b <;> simp [vp8ModeAnswer]
    rw [e1]; exact .here

theorem large_edges (s : State) (v : Nat) (hv : v < 256) (i : Nat) (hi : i < 4) :
    (vp8SaysLargeMode any s v).saidSquares.up i = v ∧ (vp8SaysLargeMode any s v).saidSquares.side i = v := by
  have byte : ((v : Int) % 256).toNat = v := by omega
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals simp [vp8SaysLargeMode, byte]

/-- What both know behind the modes for brightness -/
structure ReadBrightness (v : Nat) (m : Squares) (g k : Int) (s t : State) : Prop where
  modes : t.saidModes = ⟨8, g, k, v, -1⟩
  up : ∀ i, i < 4 → t.saidSquares.up i = m.up[i]!
  side : ∀ i, i < 4 → t.saidSquares.side i = m.side[i]!
  small : v = 10 → t.saidSquares.count = 16 ∧ ∀ i, i < 16 → t.saidSquares.small i = m.small[i]!
  upFits : edgeFits m.up
  sideFits : edgeFits m.side
  probs : t.saidProbs = s.saidProbs
  row : t.saidRow = s.saidRow

theorem same_edge {v : Nat} (hv : v < 10) : edgeFits (.replicate 4 v) ∧ ∀ i, i < 4 → (Array.replicate 4 v)[i]! = v := by
  refine ⟨⟨by simp, fun x h => by simp at h; omega⟩, fun i hi => ?_⟩
  simp [hi]

theorem brightness_ok {up side : Array Nat} {s : State} (c : Coder) (know : KnowSquares ⟨up, side, #[]⟩ 0 s) (g k : Int) :
    let (v, m, last) := nextBrightness data up side c
    ∃ t, Gets any data ({ s with saidModes := ⟨4, g, k, -1, -1⟩ }, c) (t, last) ∧ ReadBrightness v m g k s t := by
  rcases h1 : bool data 145 c with ⟨large, c1⟩
  have first := Gets.one (any := any) (s := { s with saidModes := ⟨4, g, k, -1, -1⟩ }) h1 (by simp [vp8ModeChance]) (by simp) (by simp)
  cases large with
  | false =>
    have e : vp8ModeAnswer any { s with saidModes := ⟨4, g, k, -1, -1⟩ } (false.toNat : Nat) = { s with saidModes := ⟨8, g, k, 10, -1⟩ } := by
      simp [vp8ModeAnswer]
    rw [e] at first
    obtain ⟨t, gets, all, h, probs, row⟩ := squares (any := any) (data := data) (s := { s with saidModes := ⟨8, g, k, 10, -1⟩ }) c1
      ⟨know.count, know.up, know.side, know.size, know.small, know.upFits, know.sideFits⟩ rfl rfl
    simp only [nextBrightness, h1, Bool.false_eq_true, ite_false]
    exact ⟨t, first.trans gets, h, all.up, all.side, fun _ => ⟨all.count, all.small⟩, all.upFits, all.sideFits, probs, row⟩
  | true =>
    have e : vp8ModeAnswer any { s with saidModes := ⟨4, g, k, -1, -1⟩ } (true.toNat : Nat) = { s with saidModes := ⟨5, g, k, -1, -1⟩ } := by
      simp [vp8ModeAnswer]
    rw [e] at first
    rcases h2 : bool data 156 c1 with ⟨b, c2⟩
    have second := Gets.one (any := any) (s := { s with saidModes := ⟨5, g, k, -1, -1⟩ }) h2 (by simp [vp8ModeChance]) (by simp) (by simp)
    have e : vp8ModeAnswer any { s with saidModes := ⟨5, g, k, -1, -1⟩ } b.toNat = { s with saidModes := ⟨if b then 7 else 6, g, k, -1, -1⟩ } := by
      cases b <;> simp [vp8ModeAnswer]
    rw [e] at second
    rcases h3 : bool data (if b then 128 else 163) c2 with ⟨bit, c3⟩
    have third := Gets.one (any := any) (s := { s with saidModes := ⟨if b then 7 else 6, g, k, -1, -1⟩ }) h3
      (by cases b <;> simp [vp8ModeChance]) (by cases b <;> simp) (by cases b <;> simp)
    simp only [nextBrightness, h1, h2, h3, ite_true]
    generalize hv : (if b then (if bit then 1 else 3) else (if bit then 2 else 0) : Nat) = v
    have less : v < 10 := by subst hv; cases b <;> cases bit <;> decide
    have e : vp8ModeAnswer any { s with saidModes := ⟨if b then 7 else 6, g, k, -1, -1⟩ } bit.toNat =
        vp8SaysLargeMode any { s with saidModes := ⟨if b then 7 else 6, g, k, -1, -1⟩ } v := by
      subst hv; cases b <;> cases bit <;> simp [vp8ModeAnswer]
    rw [e] at third
    obtain ⟨fit, all⟩ := same_edge less
    refine ⟨_, (first.trans second).trans third, rfl, ?_, ?_, fun h => by omega, fit, fit, rfl, rfl⟩
    · intro i hi; rw [all i hi]; exact (large_edges _ v (by omega) i hi).1
    · intro i hi; rw [all i hi]; exact (large_edges _ v (by omega) i hi).2

theorem color_ok {v : Nat} {m : Squares} {g k : Int} {s t : State} (c : Coder) (know : ReadBrightness v m g k s t) :
    Gets any data (t, c) ({ t with saidModes := ⟨11, g, k, v, (nextColor data c).1⟩ }, (nextColor data c).2) := by
  have full : ∀ q : Int, ¬(q = 8 ∧ (v : Int) = 10 ∧ t.saidSquares.count < 16) := by
    rintro _ ⟨-, h, less⟩
    have := (know.small (by omega)).1
    omega
  have same : t = { t with saidModes := ⟨8, g, k, v, -1⟩ } := by rw [← know.modes]
  have ask (q : Int) (n : Nat) (hq : q ≠ 11) (chance : vp8ModeChance any { t with saidModes := ⟨q, g, k, v, -1⟩ } = n) {b : Bool} {c d : Coder} (h : bool data n c = (b, d)) :
      Gets any data ({ t with saidModes := ⟨q, g, k, v, -1⟩ }, c) (vp8ModeAnswer any { t with saidModes := ⟨q, g, k, v, -1⟩ } b.toNat, d) :=
    Gets.one h chance hq (full q)
  have on (b : Bool) : vp8ModeAnswer any { t with saidModes := ⟨8, g, k, v, -1⟩ } b.toNat = { t with saidModes := if b then ⟨9, g, k, v, -1⟩ else ⟨11, g, k, v, 0⟩ } := by
    cases b <;> simp [vp8ModeAnswer]
  have on2 (b : Bool) : vp8ModeAnswer any { t with saidModes := ⟨9, g, k, v, -1⟩ } b.toNat = { t with saidModes := if b then ⟨10, g, k, v, -1⟩ else ⟨11, g, k, v, 2⟩ } := by
    cases b <;> simp [vp8ModeAnswer]
  have on3 (b : Bool) : vp8ModeAnswer any { t with saidModes := ⟨10, g, k, v, -1⟩ } b.toNat = { t with saidModes := ⟨11, g, k, v, if b then 1 else 3⟩ } := by
    cases b <;> simp [vp8ModeAnswer]
  rcases h1 : bool data 142 c with ⟨b1, c1⟩
  have first := ask 8 142 (by simp) (by simp [vp8ModeChance]) h1
  rw [on, ← same] at first
  cases b1 with
  | false => simp only [nextColor, h1, Bool.not_false, ite_true]; exact first
  | true =>
    rcases h2 : bool data 114 c1 with ⟨b2, c2⟩
    have second := ask 9 114 (by simp) (by simp [vp8ModeChance]) h2
    rw [on2] at second
    cases b2 with
    | false => simp only [nextColor, h1, h2, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]; exact first.trans second
    | true =>
      rcases h3 : bool data 183 c2 with ⟨b3, c3⟩
      have third := ask 10 183 (by simp) (by simp [vp8ModeChance]) h3
      rw [on3] at third
      have all := (first.trans second).trans third
      simp only [nextColor, h1, h2, h3, Bool.not_true, Bool.false_eq_true, ite_false]
      cases b3 <;> exact all

theorem follows_modes : FollowsModes := by
  intro any data p up side s c probs edges
  rw [in_parts]
  have a := segment_ok (any := any) (data := data) c probs
  rcases h1 : nextSegment data p.segments c with ⟨g, c1⟩
  rw [h1] at a
  have b := skip_ok (any := any) (data := data) c1 probs g
  rcases h2 : nextSkip data p.skip c1 with ⟨k, c2⟩
  rw [h2] at b
  have d := brightness_ok (any := any) (data := data) c2 edges g k.toNat
  rcases h3 : nextBrightness data up side c2 with ⟨v, m, c3⟩
  rw [h3] at d
  obtain ⟨t, gets, know⟩ := d
  have e := color_ok (any := any) (data := data) c3 know
  rcases h4 : nextColor data c3 with ⟨color, c4⟩
  rw [h4] at e
  simp only [h2, h3, h4]
  exact ⟨_, ((a.trans b).trans gets).trans e, rfl, rfl, rfl, rfl, rfl, know.up, know.side,
    fun h => (know.small h).2, know.upFits, know.sideFits, know.probs, know.row⟩

/-- info: 'Kotsubu.Spec.Vp8.ModeSame.follows_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms follows_modes

end Kotsubu.Spec.Vp8.ModeSame
