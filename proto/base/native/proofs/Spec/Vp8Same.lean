import Spec.Vp8Places
import Spec.Vp8Followed

/-! # The program in C that follows the reader of VP8 levels is the one in Lean

The proofs of the C code use a program of their own (native/proofs/memory/vp8.h). It takes one
bool at a time, and only knows one level at any place. Vp8Followed.lean is a translation of it.
Here, it reads the same data as the program of Vp8Places.lean, and gets to the same results.

`Asks` is about the probabilities that the C program accepts, and `Follows` about a whole block. -/

namespace Kotsubu.Spec.Vp8.Same

open Places (Coder bool extra size step after begin small)
open Followed

/-- The probabilities by kind, band, context and number -/
abbrev Chances := Array (Array (Array (Array Nat)))

/-- The probability of the bool that the C program wants next -/
def asked (probs : Chances) (s : Followed.State) : Nat :=
  if s.said.question = 12 then 128
  else if s.said.question = 11 then vp8SaysRest[(11 * s.saidSize.range + s.saidSize.bits).toNat]!
  else probs[s.said.kind.toNat]![vp8SaysBands[s.said.place.toNat]!]![s.said.context.toNat]![s.said.question.toNat]!

/-- `any.probability` is number `any.chance` of all probabilities. -/
def Right (probs : Chances) (any : Followed.Any) : Prop :=
  ∀ kind band context i : Nat, band < 8 → context < 4 → i < 16 →
    any.chance = (kind * 8 + band) * 64 + context * 16 + i → any.probability = probs[kind]![band]![context]![i]!

/-- Read a bool as the C program wants it, and tell the program what it is. -/
def read (any : Followed.Any) (probs : Chances) (data : File) (x : Followed.State × Coder) : Followed.State × Coder :=
  let (b, c) := bool data (asked probs x.1) x.2
  (vp8Says any x.1 b.toNat, c)

/-- After any number of bools. The C program doesn't want another one behind the end of a block. -/
inductive Gets (any : Followed.Any) (probs : Chances) (data : File) (x : Followed.State × Coder) : Followed.State × Coder → Prop
  | here : Gets any probs data x x
  | next {y : Followed.State × Coder} : Gets any probs data x y → y.1.said.status = 0 → Gets any probs data x (read any probs data y)

/-- The place of a level in the reader, whose rows are in pairs -/
def paired (k : Nat) : Nat := k / 8 * 8 + 2 * (k % 4) + k / 4 % 2

/-- Both programs are at the same place of a block. The C program ends at once behind the last level, and the other one needs
    another step for that. -/
structure Agree (any : Followed.Any) (kind : Nat) (t : Places.State) (s : Followed.State) : Prop where
  kind : s.said.kind = kind
  place : s.said.place = t.place
  status : s.said.status = match t.status with
    | .running => if t.place = 16 then (if t.afterZero then 2 else 1) else 0
    | .complete => 1
    | .wrong => 2
  running : t.status = .running → t.place < 16 → s.said.context = t.context ∧ s.said.question = t.afterZero.toNat
  level : ∀ k, k < 16 → any.place = paired k → s.said.found = t.levels k
  unread : ∀ i, t.place ≤ i → i < 16 → t.levels zigzag[i]! = 0

theorem Gets.trans {any : Followed.Any} {probs : Chances} {data : File} {x y z : Followed.State × Coder} (a : Gets any probs data x y) (b : Gets any probs data y z) :
    Gets any probs data x z := by
  induction b with
  | here => exact a
  | next _ on ih => exact ih.next on

theorem Gets.one {any : Followed.Any} {probs : Chances} {data : File} {s : Followed.State} {c : Coder} {p : Nat} {b : Bool} {d : Coder} (h : bool data p c = (b, d))
    (ask : asked probs s = p) (on : s.said.status = 0) : Gets any probs data (s, c) (vp8Says any s b.toNat, d) := by
  have := Gets.next (.here (any := any) (probs := probs) (data := data) (x := (s, c))) on
  simpa [read, ask, h] using this

/-- There is only one end. -/
theorem Gets.unique {any : Followed.Any} {probs : Chances} {data : File} {x y z : Followed.State × Coder} (a : Gets any probs data x y) (b : Gets any probs data x z)
    (ha : y.1.said.status ≠ 0) (hb : z.1.said.status ≠ 0) : y = z := by
  -- Of two states behind the same one, one comes behind the other.
  have line : Gets any probs data y z ∨ Gets any probs data z y := by
    clear ha hb
    induction a with
    | here => exact .inl b
    | @next w g on ih =>
      rcases ih with h | h
      · have first : ∀ {v}, Gets any probs data w v → v = w ∨ Gets any probs data (read any probs data w) v := by
          intro v h
          induction h with
          | here => exact .inl rfl
          | next _ on ih =>
            rcases ih with rfl | h
            · exact .inr .here
            · exact .inr (h.next on)
        rcases first h with rfl | h
        · exact .inr (.next .here on)
        · exact .inl h
      · exact .inr (h.next on)
  have ends : ∀ {v w}, Gets any probs data v w → v.1.said.status ≠ 0 → w = v := by
    intro v w h stop
    induction h with
    | here => rfl
    | next _ on ih => rw [ih] at on; exact absurd on stop
  rcases line with h | h
  · exact (ends h ha).symm
  · exact ends h hb

/-- The C program accepts exactly the probabilities that `asked` has, if it accepts them for any number of a probability. -/
theorem asks (probs : Chances) (s : Followed.State) (p : Nat) (k b x q : Nat) (hk : s.said.kind = k) (hp : vp8SaysBands[s.said.place.toNat]! = b) (hb : b < 8)
    (hx : s.said.context = x) (hx2 : x < 4) (hq : s.said.question = q) (hq2 : q < 16) :
    (∀ any, Right probs any → vp8SaysChance any s p ≠ 0) ↔ p = asked probs s := by
  by_cases sign : q = 12
  · subst sign
    simp only [vp8SaysChance, asked, hq]
    refine ⟨fun h => ?_, fun h any _ => by simp [h]⟩
    have := h ⟨0, probs[0]![0]![0]![0]!, 0, 0, 0⟩ (by intro k b x i _ _ _ e; simp only at e ⊢; obtain ⟨rfl, rfl, rfl, rfl⟩ : k = 0 ∧ b = 0 ∧ x = 0 ∧ i = 0 := by omega
                                                      rfl)
    simp only [beq_self_eq_true, ite_true, ne_eq] at this
    by_cases e : (p : Int) = 128
    · simp; omega
    · simp [e] at this
  by_cases rest : q = 11
  · subst rest
    simp only [vp8SaysChance, asked, hq]
    refine ⟨fun h => ?_, fun h any _ => by simp [h]⟩
    have := h ⟨0, probs[0]![0]![0]![0]!, 0, 0, 0⟩ (by intro k b x i _ _ _ e; simp only at e ⊢; obtain ⟨rfl, rfl, rfl, rfl⟩ : k = 0 ∧ b = 0 ∧ x = 0 ∧ i = 0 := by omega
                                                      rfl)
    simp at this
    exact_mod_cast this
  have n1 : ¬(q : Int) = 12 := by omega
  have n2 : ¬(q : Int) = 11 := by omega
  simp only [vp8SaysChance, asked, hk, hp, hx, hq, beq_iff_eq, n1, n2, ite_false, Int.toNat_natCast]
  constructor
  · intro h
    have := h ⟨(k * 8 + b : Nat) * 64 + x * 16 + q, probs[k]![b]![x]![q]!, 0, 0, 0⟩ (by
      intro k2 b3 x3 i hb3 hx3 hi e
      simp only at e ⊢
      obtain ⟨rfl, rfl, rfl, rfl⟩ : k2 = k ∧ b3 = b ∧ x3 = x ∧ i = q := by omega
      rfl)
    simp at this
    omega
  · intro h any right
    by_cases e : (k * 8 + b : Int) * 64 + x * 16 + q = any.chance
    · have := right k b x q hb hx2 hq2 (by omega)
      simp [this, h]
    · simp [e]

/-- The bits of a level behind the first ones -/
def restOf (range : Nat) : List Nat := [[159], [165, 145], [173, 148, 140], [176, 155, 140, 135], [180, 157, 141, 134, 130], [254, 254, 243, 230, 196, 177, 153, 140, 133, 130, 129]][range]!

theorem rest_table : ∀ range, range < 6 → vp8SaysBits[range]! = (restOf range).length ∧ ∀ i, i < (restOf range).length → vp8SaysRest[11 * range + i]! = (restOf range)[i]! := by decide

theorem rest_ok {any : Followed.Any} {probs : Chances} {data : File} (range : Nat) (hr : range < 6) (k : Nat) :
    ∀ (i v : Nat) (s : Followed.State) (c : Coder), i + k = (restOf range).length → 0 < k → s.said.status = 0 → s.said.question = 11 → s.saidSize.range = range → s.saidSize.bits = i → s.saidSize.number = v →
      ∃ t, Gets any probs data (s, c) (t, (extra data ((restOf range).drop i) v c).2) ∧ t.said = { s.said with question := 12 } ∧
        t.saidSize.least = s.saidSize.least + (extra data ((restOf range).drop i) v c).1 := by
  obtain ⟨bits, table⟩ := rest_table range hr
  induction k with
  | zero => intros; omega
  | succ k ih =>
    intro i v s c total _ on q r b n
    have less : i < (restOf range).length := by omega
    have ask : asked probs s = (restOf range)[i]! := by
      rw [← table i less]
      simp only [asked, q, r, b]
      norm_cast
    rcases h : bool data (restOf range)[i]! c with ⟨x, d⟩
    have list : (restOf range).drop i = (restOf range)[i]! :: (restOf range).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons less]; simp [less]
    have one := Gets.one (any := any) (probs := probs) h ask on
    rw [list]
    simp only [extra, h]
    by_cases last : k = 0
    · have full : i + 1 = (restOf range).length := by omega
      refine ⟨_, by rw [full, List.drop_length]; exact one, ?_, ?_⟩
      · simp [vp8Says, q, r, b, bits, ← full, vp8SaysSize]
      · rw [full, List.drop_length]
        simp [vp8Says, q, r, b, n, bits, ← full, vp8SaysSize, extra]
    · have more : i + 1 ≠ (restOf range).length := by omega
      have state : vp8Says any s x.toNat = { s with saidSize.number := 2 * s.saidSize.number + x.toNat, saidSize.bits := s.saidSize.bits + 1 } := by
        simp [vp8Says, q, r, b, bits]; omega
      obtain ⟨t, g, t1, t2⟩ := ih (i + 1) (2 * v + x.toNat) (vp8Says any s x.toNat) d (by omega) (by omega) (by rw [state]; exact on) (by rw [state]; exact q) (by rw [state]; exact r)
        (by rw [state]; simp [b]) (by rw [state]; simp [n])
      refine ⟨t, one.trans g, by rw [t1, state], by rw [t2, state]⟩

set_option maxHeartbeats 600000 in
theorem size_ok {any : Followed.Any} {probs : Chances} {data : File} (s : Followed.State) (c : Coder) (on : s.said.status = 0) (q : s.said.question = 2) :
    let p := probs[s.said.kind.toNat]![vp8SaysBands[s.said.place.toNat]!]![s.said.context.toNat]!
    ∃ t, Gets any probs data (s, c) (t, (size data p c).2) ∧ t.said = { s.said with question := 12 } ∧ t.saidSize.least = (size data p c).1 ∧ 1 ≤ (size data p c).1 := by
  intro p
  have ask (t : Followed.State) (n : Nat) (hn : n ≤ 10) (h : t.said = { s.said with question := n }) : asked probs t = p[n]! := by
    simp only [asked, h, p, Int.toNat_natCast]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  clear_value p
  -- What the program does with the bools 2 to 10
  have two (t : Followed.State) (h : t.said = { s.said with question := (2 : Nat) }) (b : Bool) : vp8Says any t b.toNat = if b then { t with said.question := 3 } else vp8SaysSize any t 1 := by
    cases b <;> simp [vp8Says, h]
  have three (t : Followed.State) (h : t.said = { s.said with question := (3 : Nat) }) (b : Bool) : vp8Says any t b.toNat = { t with said.question := if b then 6 else 4 } := by
    cases b <;> simp [vp8Says, h]
  have four (t : Followed.State) (h : t.said = { s.said with question := (4 : Nat) }) (b : Bool) : vp8Says any t b.toNat = if b then { t with said.question := 5 } else vp8SaysSize any t 2 := by
    cases b <;> simp [vp8Says, h]
  have five (t : Followed.State) (h : t.said = { s.said with question := (5 : Nat) }) (b : Bool) : vp8Says any t b.toNat = vp8SaysSize any t (3 + b.toNat) := by
    cases b <;> simp [vp8Says, h]
  have six (t : Followed.State) (h : t.said = { s.said with question := (6 : Nat) }) (b : Bool) : vp8Says any t b.toNat = { t with said.question := if b then 8 else 7 } := by
    cases b <;> simp [vp8Says, h]
  have seven (t : Followed.State) (h : t.said = { s.said with question := (7 : Nat) }) (b : Bool) : vp8Says any t b.toNat = vp8SaysRange any t b.toNat := by
    cases b <;> simp [vp8Says, h]
  have eight (t : Followed.State) (h : t.said = { s.said with question := (8 : Nat) }) (b : Bool) : vp8Says any t b.toNat = { t with said.question := if b then 10 else 9 } := by
    cases b <;> simp [vp8Says, h]
  have nine (t : Followed.State) (h : t.said = { s.said with question := (9 : Nat) }) (b : Bool) : vp8Says any t b.toNat = vp8SaysRange any t (2 + b.toNat) := by
    cases b <;> simp [vp8Says, h]
  have ten (t : Followed.State) (h : t.said = { s.said with question := (10 : Nat) }) (b : Bool) : vp8Says any t b.toNat = vp8SaysRange any t (4 + b.toNat) := by
    cases b <;> simp [vp8Says, h]
  -- The rest of a level above 4
  have more (t : Followed.State) (range base : Nat) (hr : range < 6) (least : vp8SaysLeast[range]! = base) (list : List Nat) (hl : restOf range = list) (h : ∃ q, t.said = { s.said with question := q }) (d : Coder) :
      ∃ u, Gets any probs data (vp8SaysRange any t range, d) (u, (extra data list 0 d).2) ∧ u.said = { s.said with question := 12 } ∧
        u.saidSize.least = ((base + (extra data list 0 d).1 : Nat) : Int) := by
    subst hl
    obtain ⟨q, h⟩ := h
    have some : ∀ range, range < 6 → 0 < (restOf range).length := by decide
    obtain ⟨u, g, u1, u2⟩ := rest_ok (any := any) (probs := probs) (data := data) range hr (restOf range).length 0 0 (vp8SaysRange any t range) d (by omega) (some range hr)
      (by simp [vp8SaysRange, h, on]) (by simp [vp8SaysRange]) (by simp [vp8SaysRange]) (by simp [vp8SaysRange]) (by simp [vp8SaysRange])
    refine ⟨u, by simpa using g, ?_, ?_⟩
    · rw [u1]; simp [vp8SaysRange, h]
    · rw [u2]; simp [vp8SaysRange, least]
  have start : s.said = { s.said with question := (2 : Nat) } := by rw [show ((2 : Nat) : Int) = s.said.question from q.symm]
  unfold size
  rcases h2 : bool data p[2]! c with ⟨b2, c2⟩
  have g2 := Gets.one (any := any) h2 (ask s 2 (by omega) start) on
  rw [two s start] at g2
  cases b2
  · exact ⟨_, by simpa [h2] using g2, by simp [vp8SaysSize], by simp [vp8SaysSize], by simp⟩
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at g2 ⊢
  rcases h3 : bool data p[3]! c2 with ⟨b3, c3⟩
  have g3 := Gets.one (any := any) h3 (ask { s with said.question := 3 } 3 (by omega) rfl) on
  rw [three _ rfl] at g3
  have g3 := g2.trans g3
  cases b3
  · simp only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at g3 ⊢
    rcases h4 : bool data p[4]! c3 with ⟨b4, c4⟩
    have g4 := Gets.one (any := any) h4 (ask { s with said.question := 4 } 4 (by omega) rfl) on
    rw [four _ rfl] at g4
    have g4 := g3.trans g4
    cases b4
    · exact ⟨_, by simpa [h4] using g4, by simp [vp8SaysSize], by simp [vp8SaysSize], by simp⟩
    simp only [ite_true] at g4 ⊢
    rcases h5 : bool data p[5]! c4 with ⟨b5, c5⟩
    have g5 := Gets.one (any := any) h5 (ask { s with said.question := 5 } 5 (by omega) rfl) on
    rw [five _ rfl] at g5
    exact ⟨_, by simpa [h5, extra] using g4.trans g5, by simp [vp8SaysSize], by simp [vp8SaysSize, h5, extra], by omega⟩
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at g3 ⊢
  rcases h6 : bool data p[6]! c3 with ⟨b6, c6⟩
  have g6 := Gets.one (any := any) h6 (ask { s with said.question := 6 } 6 (by omega) rfl) on
  rw [six _ rfl] at g6
  have g6 := g3.trans g6
  cases b6
  · simp only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at g6 ⊢
    rcases h7 : bool data p[7]! c6 with ⟨b7, c7⟩
    have g7 := Gets.one (any := any) h7 (ask { s with said.question := 7 } 7 (by omega) rfl) on
    rw [seven _ rfl] at g7
    have g7 := g6.trans g7
    cases b7
    · obtain ⟨u, g, u1, u2⟩ := more { s with said.question := 7 } 0 5 (by omega) (by decide) [159] rfl ⟨7, rfl⟩ c7
      try simp only [Bool.false_eq_true, ite_true, ite_false]
      exact ⟨u, g7.trans g, u1, u2, by omega⟩
    · obtain ⟨u, g, u1, u2⟩ := more { s with said.question := 7 } 1 7 (by omega) (by decide) [165, 145] rfl ⟨7, rfl⟩ c7
      try simp only [Bool.false_eq_true, ite_true, ite_false]
      exact ⟨u, g7.trans g, u1, u2, by omega⟩
  simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at g6 ⊢
  rcases h8 : bool data p[8]! c6 with ⟨b8, c8⟩
  have g8 := Gets.one (any := any) h8 (ask { s with said.question := 8 } 8 (by omega) rfl) on
  rw [eight _ rfl] at g8
  have g8 := g6.trans g8
  cases b8
  · simp only [Bool.false_eq_true, ite_false] at g8 ⊢
    rcases h9 : bool data p[9]! c8 with ⟨b9, c9⟩
    have g9 := Gets.one (any := any) h9 (ask { s with said.question := 9 } 9 (by omega) rfl) on
    rw [nine _ rfl] at g9
    have g9 := g8.trans g9
    cases b9
    · obtain ⟨u, g, u1, u2⟩ := more { s with said.question := 9 } 2 11 (by omega) (by decide) [173, 148, 140] rfl ⟨9, rfl⟩ c9
      try simp only [Bool.false_eq_true, ite_true, ite_false]
      exact ⟨u, g9.trans g, u1, u2, by omega⟩
    · obtain ⟨u, g, u1, u2⟩ := more { s with said.question := 9 } 3 19 (by omega) (by decide) [176, 155, 140, 135] rfl ⟨9, rfl⟩ c9
      try simp only [Bool.false_eq_true, ite_true, ite_false]
      exact ⟨u, g9.trans g, u1, u2, by omega⟩
  · simp only [ite_true] at g8 ⊢
    rcases h9 : bool data p[10]! c8 with ⟨b9, c9⟩
    have g9 := Gets.one (any := any) h9 (ask { s with said.question := 10 } 10 (by omega) rfl) on
    rw [ten _ rfl] at g9
    have g9 := g8.trans g9
    cases b9
    · obtain ⟨u, g, u1, u2⟩ := more { s with said.question := 10 } 4 35 (by omega) (by decide) [180, 157, 141, 134, 130] rfl ⟨10, rfl⟩ c9
      try simp only [Bool.false_eq_true, ite_true, ite_false]
      exact ⟨u, g9.trans g, u1, u2, by omega⟩
    · obtain ⟨u, g, u1, u2⟩ := more { s with said.question := 10 } 5 67 (by omega) (by decide) [254, 254, 243, 230, 196, 177, 153, 140, 133, 130, 129] rfl ⟨10, rfl⟩ c9
      try simp only [Bool.false_eq_true, ite_true, ite_false]
      exact ⟨u, g9.trans g, u1, u2, by omega⟩

/-- The places of the levels in the reader, and the bands, are the same in both programs. -/
theorem tables_same : ∀ place : Nat, place < 16 → vp8SaysBands[place]! = coeffBands[place]! ∧
    (((vp8SaysZigzag[place]! : Nat) : Int).tdiv 8) * 8 + 2 * (((vp8SaysZigzag[place]! : Nat) : Int).tmod 4) + ((((vp8SaysZigzag[place]! : Nat) : Int).tdiv 4).tmod 2) = ((paired zigzag[place]! : Nat) : Int) ∧
    zigzag[place]! < 16 := by decide

theorem paired_inj : ∀ i, i < 16 → ∀ j, j < 16 → paired i = paired j → i = j := by decide

/-- A level ends, and both programs go on to the next place. `n` is its absolute value up to 2. -/
theorem level_ok {any : Followed.Any} {kind : Nat} {t : Places.State} {s : Followed.State} (a : Agree any kind t s) (less : t.place < 16) (level : Int) (n : Nat) (c : Coder)
    (u : Followed.State) (on : t.status = .running) (same : ∃ q, u.said = { s.said with question := q }) (zero : n = 0 → level = 0) :
    Agree any kind { t with status := .running, coder := c, place := t.place + 1, context := n, afterZero := n = 0, levels := if n = 0 then t.levels else Places.set t.levels zigzag[t.place]! level }
      (vp8SaysLevel any u level n) := by
  obtain ⟨q, same⟩ := same
  obtain ⟨_, place, small_z⟩ := tables_same t.place less
  have at_place : u.said.place = t.place := by rw [same]; exact a.place
  have old : u.said.found = s.said.found := by rw [same]
  have kind_u : u.said.kind = kind := by rw [same]; exact a.kind
  have value : (vp8SaysLevel any u level n).said =
      { u.said with
        found := if ((paired zigzag[t.place]! : Nat) : Int) = any.place then level else u.said.found
        place := t.place + 1, context := n, afterZero := (decide (n = 0)).toNat, question := (decide (n = 0)).toNat
        status := if t.place + 1 = 16 then (if n = 0 then 2 else 1) else u.said.status } := by
    unfold vp8SaysLevel
    simp only [at_place, Int.toNat_natCast, place]
    have at_end : ((t.place : Int) + 1 = 16) ↔ t.place + 1 = 16 := by omega
    by_cases here : ((paired zigzag[t.place]! : Nat) : Int) = any.place <;> by_cases last : t.place + 1 = 16 <;> by_cases none : n = 0 <;>
      simp [here, last, none, at_place, at_end]
  refine ⟨by rw [value]; exact kind_u, by rw [value]; push_cast; rfl, ?_, ?_, ?_, ?_⟩
  · rw [value]
    by_cases last : t.place + 1 = 16
    · by_cases none : n = 0 <;> simp [last, none]
    · have : u.said.status = 0 := by rw [same]; simp only [a.status, on]; rw [ite_eq_right (by omega)]
      simp [last, this]
  · intro _ _
    rw [value]
    by_cases none : n = 0 <;> simp [none]
  · intro k hk e
    rw [value]
    simp only [e, old]
    by_cases here : k = zigzag[t.place]!
    · subst here
      by_cases none : n = 0
      · simp [none, zero none, a.unread t.place (Nat.le_refl _) less]
      · simp [none, Places.set]
    · have other : ¬((paired zigzag[t.place]! : Nat) : Int) = ((paired k : Nat) : Int) := by
        intro eq
        exact here (paired_inj _ hk _ small_z (by omega))
      by_cases none : n = 0 <;> simp [none, Places.set, here, other, a.level k hk e]
  · intro i low high
    have rest := a.unread i (by simp only at low; omega) high
    by_cases none : n = 0
    · simp [none, rest]
    · have : zigzag[i]! ≠ zigzag[t.place]! := fun eq => by
        have := Places.zigzag_inj i high t.place less eq
        simp only at low
        omega
      simp [none, Places.set, this, rest]

/-- One step of the program in Lean is a number of bools in the C program. -/
theorem step_same {any : Followed.Any} {probs : Chances} {data : File} {kind : Nat} {t : Places.State} {s : Followed.State} (a : Agree any kind t s) (on : t.status = .running)
    (less : t.place < 16) : ∃ u, Gets any probs data (s, t.coder) (u, (step probs[kind]! data t).coder) ∧ Agree any kind (step probs[kind]! data t) u := by
  obtain ⟨context, question⟩ := a.running on less
  have running : s.said.status = 0 := by rw [a.status]; simp [on, Nat.ne_of_lt less]
  have ask (u : Followed.State) (q : Nat) (hq : q ≤ 10) (h : u.said = { s.said with question := q }) :
      asked probs u = probs[kind]![coeffBands[t.place]!]![t.context]![q]! := by
    simp only [asked, h, a.kind, a.place, context, Int.toNat_natCast, (tables_same t.place less).1]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  unfold step
  rw [ite_eq_right (by simp [on]), ite_eq_right (by omega)]
  simp only
  generalize hp : probs[kind]![coeffBands[t.place]!]![t.context]! = p at ask ⊢
  -- Is there another level?
  have first : ∃ (goesOn : Bool) (c : Coder) (u : Followed.State), (if t.afterZero then (true, t.coder) else bool data p[0]! t.coder) = (goesOn, c) ∧
      Gets any probs data (s, t.coder) (u, c) ∧ if goesOn then u.said = { s.said with question := (1 : Nat) } else u.said = { s.said with status := 1 } := by
    cases zero : t.afterZero
    · rcases h : bool data p[0]! t.coder with ⟨b, c⟩
      have q : s.said.question = (0 : Nat) := by rw [question, zero]; rfl
      have start : s.said = { s.said with question := (0 : Nat) } := by rw [← q]
      refine ⟨b, c, _, by simp, Gets.one h (ask s 0 (by omega) start) running, ?_⟩
      cases b <;> simp [vp8Says, q]
    · have q : s.said.question = (1 : Nat) := by rw [question, zero]; rfl
      exact ⟨true, t.coder, s, by simp, .here, by simp only [ite_true]; rw [← q]⟩
  obtain ⟨goesOn, c, u, e, g, state⟩ := first
  rw [e]
  cases goesOn
  · simp only [Bool.false_eq_true, ite_false] at state
    refine ⟨u, g, by rw [state]; exact a.kind, by rw [state]; exact a.place, by rw [state]; rfl, by simp, ?_, a.unread⟩
    intro k hk e2
    rw [state]; exact a.level k hk e2
  simp only [ite_true] at state
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rcases h1 : bool data p[1]! c with ⟨b, c1⟩
  have g1 := g.trans (Gets.one h1 (ask u 1 (by omega) state) (by rw [state]; exact running))
  cases b
  · -- A level of 0
    have q : vp8Says any u (Bool.toNat false) = vp8SaysLevel any u 0 (0 : Nat) := by simp [vp8Says, state]
    rw [q] at g1
    refine ⟨_, g1, ?_⟩
    have := level_ok a less 0 0 c1 u on ⟨_, state⟩ (fun _ => rfl)
    simpa [on] using this
  have q : vp8Says any u (Bool.toNat true) = { u with said.question := 2 } := by simp [vp8Says, state]
  rw [q] at g1
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  obtain ⟨v, g2, v1, v2, some⟩ := size_ok (any := any) (probs := probs) (data := data) { u with said.question := 2 } c1 (by simp only [state]; exact running) rfl
  have same : probs[({ u with said.question := 2 } : Followed.State).said.kind.toNat]![vp8SaysBands[({ u with said.question := 2 } : Followed.State).said.place.toNat]!]![({ u with said.question := 2 } : Followed.State).said.context.toNat]! = p := by
    rw [← hp]
    simp only [state, a.kind, a.place, context, Int.toNat_natCast, (tables_same t.place less).1]
  rw [same] at g2 v2 some
  rcases h2 : size data p c1 with ⟨n, c2⟩
  rw [h2] at g2 v2 some
  simp only at g2 v2 some ⊢
  rcases h3 : bool data 128 c2 with ⟨negative, c3⟩
  have sign : v.said.question = 12 := by rw [v1]
  have g3 := (g1.trans g2).trans (Gets.one h3 (by simp [asked, sign]) (by rw [v1]; simp only [state]; exact running))
  have q : vp8Says any v negative.toNat = vp8SaysLevel any v (if negative then -(n : Int) else n) (min n 2 : Nat) := by
    have large : (if (n : Int) > 1 then (2 : Int) else 1) = ((min n 2 : Nat) : Int) := by split <;> omega
    cases negative <;> simp [vp8Says, sign, v2] <;> simpa using congrArg _ large
  rw [q] at g3
  refine ⟨_, g3, ?_⟩
  have nonzero : ¬min n 2 = 0 := by omega
  have := level_ok a less (if negative then -(n : Int) else n) (min n 2) c3 v on ⟨_, by rw [v1, state]⟩ (fun z => absurd z nonzero)
  simpa [on, nonzero] using this

/-- The program in Lean after n steps -/
theorem after_place (probs : Array (Array (Array Nat))) (data : File) (c : Coder) (first context : Nat) (hf : first ≤ 1) (n : Nat) :
    let t := Places.after probs data (begin c first context) n
    t.place ≤ 16 ∧ (t.status = .running → t.place = first + n) := by
  induction n with
  | zero => simp only [Places.after, begin]; omega
  | succ n ih =>
    obtain ⟨most, place⟩ := ih
    simp only [Places.after]
    generalize Places.after probs data (begin c first context) n = t at most place ⊢
    unfold step
    by_cases on : t.status = .running
    · have at_ := place on
      rw [ite_eq_right (by simp [on])]
      by_cases last : t.place = 16
      · rw [ite_eq_left last]
        cases t.afterZero <;> simp [last]
      · rw [ite_eq_right last]
        simp only
        generalize (if t.afterZero = true then (true, t.coder) else bool data probs[coeffBands[t.place]!]![t.context]![0]! t.coder) = x
        obtain ⟨goesOn, c1⟩ := x
        cases goesOn
        · simpa using most
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          generalize bool data probs[coeffBands[t.place]!]![t.context]![1]! c1 = y
          obtain ⟨isLevel, c2⟩ := y
          cases isLevel
          · simp only [Bool.not_false, ite_true]; omega
          · simp only [Bool.not_true, Bool.false_eq_true, ite_false]; omega
    · rw [ite_eq_left on]
      exact ⟨most, fun h => absurd h on⟩

/-- The C program follows a block: with the right bools it ends like the program in Lean, at the same place, with the same level
    at the place that it looks at, and the decoder is in the same state. -/
def Follows : Prop :=
  ∀ (any : Followed.Any) (probs : Chances) (data : File) (s : Followed.State) (c : Coder) (kind first context : Nat), first ≤ 1 →
    let t := Places.after probs[kind]! data (begin c first context) 17
    ∃ u, Gets any probs data (vp8SaysBegin any s kind first context, c) (u, t.coder) ∧ t.status ≠ .running ∧
      u.said.status = (if t.status = .complete then 1 else 2) ∧ u.said.place = t.place ∧ u.said.kind = kind ∧
      ∀ k, k < 16 → any.place = paired k → u.said.found = t.levels k

theorem follows : Follows := by
  intro any probs data s c kind first context hf
  have all (n : Nat) : ∃ u, Gets any probs data (vp8SaysBegin any s kind first context, c) (u, (Places.after probs[kind]! data (begin c first context) n).coder) ∧
      Agree any kind (Places.after probs[kind]! data (begin c first context) n) u := by
    induction n with
    | zero =>
      refine ⟨_, .here, by simp [vp8SaysBegin], by simp [vp8SaysBegin, Places.after, begin], ?_, ?_, ?_, ?_⟩
      · simp [vp8SaysBegin, Places.after, begin]; omega
      · simp [vp8SaysBegin, Places.after, begin]
      · simp [vp8SaysBegin, Places.after, begin]
      · simp [Places.after, begin]
    | succ n ih =>
      obtain ⟨u, g, a⟩ := ih
      have most := (after_place probs[kind]! data c first context hf n).1
      simp only [Places.after]
      generalize Places.after probs[kind]! data (begin c first context) n = t at g a most ⊢
      by_cases on : t.status = .running
      · by_cases last : t.place = 16
        · refine ⟨u, ?_, ?_⟩
          · unfold step; simpa [on, last] using g
          · unfold step
            simp only [on, last, ne_eq, not_true, ite_false, ite_true]
            refine ⟨a.kind, a.place.trans (by simp [last]), ?_, ?_, a.level, fun i low high => by simp only [last] at low; omega⟩
            · rw [a.status, on]; cases t.afterZero <;> simp [last]
            · cases t.afterZero <;> simp
        · obtain ⟨v, g2, a2⟩ := step_same (probs := probs) (data := data) a on (by omega)
          exact ⟨v, g.trans g2, a2⟩
      · refine ⟨u, ?_, ?_⟩
        · unfold step; simpa [on] using g
        · unfold step; simpa [on] using a
  obtain ⟨u, g, a⟩ := all 17
  obtain ⟨most, place⟩ := after_place probs[kind]! data c first context hf 17
  refine ⟨u, g, ?_, ?_, a.place, a.kind, a.level⟩
  · intro on
    have := place on
    omega
  · rw [a.status]
    cases h : (Places.after probs[kind]! data (begin c first context) 17).status
    · have := place h; omega
    · simp
    · simp

/-- info: 'Kotsubu.Spec.Vp8.Same.asks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms asks

/-- info: 'Kotsubu.Spec.Vp8.Same.follows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms follows

end Kotsubu.Spec.Vp8.Same
