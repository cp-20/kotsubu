import Spec.Vp8l
import Spec.Vp8lFollowed

/-! # The program in C that follows the reader of the lengths of a code is the one in Lean

The proofs of vp8l-codes.c use a program of their own (native/proofs/memory/vp8l-lengths.h). It takes one number at a
time, and only knows the length of any one symbol, how many symbols have any one length, and how many have a codeword.
Vp8lFollowed.lean is a translation of it. Here, it reads the same data as `readLengths`, and gets to the same results.

This is about every file that `readLengths` accepts. -/

namespace Kotsubu.Spec.Vp8l.Same

open Followed

/-- What the C program does until no number follows. `behind i` are the bits from place i on. -/
def run (any : Followed.Any) (code : Code) (behind : Nat → Nat) (f : File) : (steps : Nat) → Followed.State → Read Followed.State
  | 0, s => return s
  | steps + 1, s =>
    if s.said.left = 0 ∨ s.said.most = 0 then return s
    else do
      let (symbol, i) ← code.read f s.said.«at»
      run any code behind f steps (saysNumber any s symbol (i - s.said.«at») (behind i))

/-- These are the bits of the file, as far as it has them. -/
def Right (behind : Nat → Nat) (f : File) : Prop := ∀ i n v, n ≤ 7 → lowBits f i n = .ok v → behind i % 2 ^ n = v

theorem bind_ok {α β : Type} {x : Bits α} {g : α → Bits β} {f : File} {i : Nat} {r : β × Nat} (h : (x >>= g) f i = .ok r) :
    ∃ a j, x f i = .ok (a, j) ∧ g a f j = .ok r := by
  change (x f i).bind (fun p => g p.1 f p.2) = .ok r at h
  cases e : x f i with
  | error e' => rw [e] at h; cases h
  | ok p => rw [e] at h; exact ⟨p.1, p.2, rfl, h⟩

theorem rule_ok {β : Type} {name : String} {holds : Bool} {g : Unit → Bits β} {f : File} {i : Nat} {r : β × Nat}
    (h : ((liftM (rule name holds) : Bits Unit) >>= g) f i = .ok r) : holds = true ∧ g () f i = .ok r := by
  cases holds with
  | false => cases h
  | true => exact ⟨rfl, h⟩

theorem readBits_ok {n : Nat} {f : File} {i a j : Nat} (h : readBits n f i = .ok (a, j)) : lowBits f i n = .ok a ∧ j = i + n := by
  change (lowBits f i n).bind (fun v => .ok (v, i + n)) = _ at h
  cases e : lowBits f i n with
  | error e' => rw [e] at h; cases h
  | ok v => rw [e] at h; cases h; exact ⟨rfl, rfl⟩

theorem read_forward (f : File) : ∀ (code : Code) {i a j : Nat}, code.read f i = .ok (a, j) → i ≤ j := by
  intro code
  induction code with
  | symbol s => intro i a j h; cases h; exact Nat.le_refl _
  | next zero one h0 h1 =>
    intro i a j h
    obtain ⟨b, k, hb, h⟩ := bind_ok h
    have := (readBits_ok hb).2
    split at h
    · have := h0 h; omega
    · have := h1 h; omega

theorem small (n : Nat) (h : n < 2 ^ 31) : Int.bmod ((n : Nat) : Int) (2 ^ 32) = n := by
  rw [Int.bmod_def]; omega

/-- The second half of says_number(), for the numbers from the first one -/
def moved (any : Followed.Any) (s : Followed.State) (size : Nat) (count length : Int) (more : Nat) : Followed.State :=
  let s := { s with said.«at» := ((s.said.«at» + ((size + more) % 2 ^ 32)) % 2 ^ 32) }
  let s := { s with said.most := s.said.most - 1 }
  if (decide (count > s.said.left)) then { s with said.wrong := 1 }
  else
    let s := saysLength any s count length
    if (length != 0) then { s with said.last := length } else s

/-- One step, for what a number of the file stands for -/
theorem step_ok (any : Followed.Any) (s : Followed.State) (symbol size behind count last length more left : Nat) (hs : symbol < 19) (hl : s.said.last = last) (hl2 : last < 16)
    (hleft : s.said.left = left) (_ : left ≠ 0) (hm : s.said.most ≠ 0) (hc : count ≤ left) (hat : s.said.«at» + size + more < 2 ^ 32)
    (is : symbol = 16 ∧ more = 2 ∧ count = 3 + behind % 4 ∧ length = last ∨ symbol = 17 ∧ more = 3 ∧ count = 3 + behind % 8 ∧ length = 0 ∨
      symbol = 18 ∧ more = 7 ∧ count = 11 + behind % 128 ∧ length = 0 ∨ symbol < 16 ∧ more = 0 ∧ count = 1 ∧ length = symbol) :
    let t := saysNumber any s symbol size behind
    t.said.«at» = s.said.«at» + size + more ∧ t.said.most = s.said.most - 1 ∧ t.said.wrong = s.said.wrong ∧ t.said.left = (left - count : Nat) ∧
      t.said.next = s.said.next + count ∧ t.said.last = (if length = 0 then last else length : Nat) ∧
      t.said.symbols = s.said.symbols + (if length = 0 then 0 else count : Nat) ∧
      t.said.number = s.said.number + (if (length : Int) = any.n then count else 0 : Nat) ∧
      t.said.length = if s.said.next ≤ any.s ∧ any.s < s.said.next + count then (length : Int) else s.said.length := by
  have a4 : behind &&& 3 = behind % 4 := Nat.and_two_pow_sub_one_eq_mod behind 2
  have a8 : behind &&& 7 = behind % 8 := Nat.and_two_pow_sub_one_eq_mod behind 3
  have a128 : behind &&& 127 = behind % 128 := Nat.and_two_pow_sub_one_eq_mod behind 7
  have h0 : ((s.said.left == 0) || (s.said.most == 0)) = false := by simp; omega
  have rest :
      let t := moved any s size count length more
      t.said.«at» = s.said.«at» + size + more ∧ t.said.most = s.said.most - 1 ∧ t.said.wrong = s.said.wrong ∧ t.said.left = (left - count : Nat) ∧
      t.said.next = s.said.next + count ∧ t.said.last = (if length = 0 then last else length : Nat) ∧
      t.said.symbols = s.said.symbols + (if length = 0 then 0 else count : Nat) ∧
      t.said.number = s.said.number + (if (length : Int) = any.n then count else 0 : Nat) ∧
      t.said.length = if s.said.next ≤ any.s ∧ any.s < s.said.next + count then (length : Int) else s.said.length := by
    have fits : ¬((count : Int) > s.said.left) := by omega
    have there : (s.said.«at» + (size + more) % 2 ^ 32) % 2 ^ 32 = s.said.«at» + size + more := by omega
    have hp : ((decide (any.s ≥ s.said.next)) && (decide (any.s < s.said.next + count))) = decide (s.said.next ≤ any.s ∧ any.s < s.said.next + count) := by
      simp [Bool.decide_and]
    have hz : ((length : Int) != 0) = decide (length ≠ 0) := by
      by_cases e : length = 0 <;> simp [e]
    simp only [moved, saysLength, there, fits, hp, hz, decide_false, Bool.false_eq_true, ite_false]
    clear is a4 a8 a128
    by_cases hp : s.said.next ≤ any.s ∧ any.s < s.said.next + count <;> by_cases hz : length = 0 <;> by_cases hn' : (length : Int) = any.n <;>
      simp only [hp, hz, hn', ne_eq, not_true, not_false_eq_true, and_self, decide_true, decide_false, Bool.false_eq_true, ite_true, ite_false, beq_iff_eq, true_and, and_true, hl, hleft] <;>
      (repeat' apply And.intro) <;> first | rfl | omega | simp only [Int.natCast_zero, Nat.zero_add, Int.add_zero, Int.natCast_ofNat] | skip <;> (split <;> simp_all <;> omega)
  have same : saysNumber any s symbol size behind = moved any s size count length more := by
    clear rest
    simp only [saysNumber, h0, Bool.false_eq_true, ite_false, a4, a8, a128]
    have no (n : Nat) (h : symbol ≠ n) : (symbol == n) = false := by simp [h]
    rcases is with ⟨h, rfl, h1, h2⟩ | ⟨h, rfl, h1, h2⟩ | ⟨h, rfl, h1, h2⟩ | ⟨h, rfl, h1, h2⟩
    · have b1 : Int.bmod (((3 + behind % 4) % 2 ^ 32 : Nat) : Int) (2 ^ 32) = count := by rw [small _ (by omega)]; omega
      have b2 : Int.bmod (((s.said.last % 2 ^ 32).toNat : Nat) : Int) (2 ^ 32) = length := by rw [small _ (by omega)]; omega
      have yes : (symbol == 16) = true := by simp [h]
      simp only [yes, ite_true, b1, b2]
      rfl
    · have b1 : Int.bmod (((3 + behind % 8) % 2 ^ 32 : Nat) : Int) (2 ^ 32) = count := by rw [small _ (by omega)]; omega
      have yes : (symbol == 17) = true := by simp [h]
      simp only [no 16 (by omega), yes, Bool.true_or, Bool.false_eq_true, ite_false, ite_true, b1, h2]
      rfl
    · have b1 : Int.bmod (((11 + behind % 128) % 2 ^ 32 : Nat) : Int) (2 ^ 32) = count := by rw [small _ (by omega)]; omega
      have yes : (symbol == 18) = true := by simp [h]
      simp only [no 16 (by omega), no 17 (by omega), yes, Bool.or_true, Bool.false_eq_true, ite_false, ite_true, b1, h2]
      rfl
    · have b : Int.bmod ((symbol : Nat) : Int) (2 ^ 32) = symbol := small _ (by omega)
      have n16 := Nat.ne_of_lt h
      have n17 := Nat.ne_of_lt (Nat.lt_trans h (by decide : 16 < 17))
      have n18 := Nat.ne_of_lt (Nat.lt_trans h (by decide : 16 < 18))
      simp only [no 16 n16, no 17 n17, no 18 n18, Bool.false_eq_true, Bool.or_self, ite_false, b, h1, h2]
      rfl
  simp only [same]
  exact rest

/-- What the document does for one number -/
theorem next_ok {code : Code} {most left last i j : Nat} {f : File} {lengths : List Nat} (h : readLengths code (most + 1) (left + 1) last f i = .ok (lengths, j)) :
    ∃ x i1 count length more rest, code.read f i = .ok (x, i1) ∧
      (x = 16 ∧ more = 2 ∧ (∃ v, lowBits f i1 2 = .ok v ∧ count = 3 + v) ∧ length = last ∨ x = 17 ∧ more = 3 ∧ (∃ v, lowBits f i1 3 = .ok v ∧ count = 3 + v) ∧ length = 0 ∨
        x = 18 ∧ more = 7 ∧ (∃ v, lowBits f i1 7 = .ok v ∧ count = 11 + v) ∧ length = 0 ∨ (x ≠ 16 ∧ x ≠ 17 ∧ x ≠ 18) ∧ more = 0 ∧ count = 1 ∧ length = x) ∧
      count ≤ left + 1 ∧ readLengths code most (left + 1 - count) (if length = 0 then last else length) f (i1 + more) = .ok (rest, j) ∧ lengths = .replicate count length ++ rest := by
  rw [readLengths] at h
  · obtain ⟨x, i1, hx, h⟩ := bind_ok h
    have rest_ok : ∀ {count length i2 : Nat} {r : List Nat × Nat},
        ((liftM (rule "repeated lengths end inside of the alphabet" (count ≤ left + 1)) : Bits Unit) >>= fun _ =>
          readLengths code most (left + 1 - count) (if length = 0 then last else length) >>= fun rest => pure (.replicate count length ++ rest)) f i2 = .ok r →
        ∃ rest, count ≤ left + 1 ∧ readLengths code most (left + 1 - count) (if length = 0 then last else length) f i2 = .ok (rest, r.2) ∧ r.1 = .replicate count length ++ rest := by
      intro count length i2 r h
      obtain ⟨hc, h⟩ := rule_ok h
      obtain ⟨rest, k, h1, h2⟩ := bind_ok h
      cases h2
      exact ⟨rest, by simpa using hc, h1, rfl⟩
    by_cases h16 : x = 16
    · subst h16
      obtain ⟨v, i2, hv, h⟩ := bind_ok h
      obtain ⟨hv', rfl⟩ := readBits_ok hv
      obtain ⟨rest, hc, h1, h2⟩ := rest_ok (count := 3 + v) (length := last) h
      exact ⟨16, i1, 3 + v, last, 2, rest, hx, .inl ⟨rfl, rfl, ⟨v, hv', rfl⟩, rfl⟩, hc, h1, h2⟩
    by_cases h17 : x = 17
    · subst h17
      obtain ⟨v, i2, hv, h⟩ := bind_ok h
      obtain ⟨hv', rfl⟩ := readBits_ok hv
      obtain ⟨rest, hc, h1, h2⟩ := rest_ok (count := 3 + v) (length := 0) h
      exact ⟨17, i1, 3 + v, 0, 3, rest, hx, .inr (.inl ⟨rfl, rfl, ⟨v, hv', rfl⟩, rfl⟩), hc, h1, h2⟩
    by_cases h18 : x = 18
    · subst h18
      obtain ⟨v, i2, hv, h⟩ := bind_ok h
      obtain ⟨hv', rfl⟩ := readBits_ok hv
      obtain ⟨rest, hc, h1, h2⟩ := rest_ok (count := 11 + v) (length := 0) h
      exact ⟨18, i1, 11 + v, 0, 7, rest, hx, .inr (.inr (.inl ⟨rfl, rfl, ⟨v, hv', rfl⟩, rfl⟩)), hc, h1, h2⟩
    · split at h
      · contradiction
      · contradiction
      · contradiction
      · obtain ⟨rest, hc, h1, h2⟩ := rest_ok (count := 1) (length := x) h
        exact ⟨x, i1, 1, x, 0, rest, hx, .inr (.inr (.inr ⟨⟨h16, h17, h18⟩, rfl, rfl, rfl⟩)), hc, h1, h2⟩
  all_goals simp

theorem run_step {any : Followed.Any} {code : Code} {behind : Nat → Nat} {f : File} {steps x i : Nat} {s : Followed.State} (go : ¬(s.said.left = 0 ∨ s.said.most = 0))
    (hx : code.read f s.said.«at» = .ok (x, i)) : run any code behind f (steps + 1) s = run any code behind f steps (saysNumber any s x (i - s.said.«at») (behind i)) := by
  rw [run, ite_eq_right go, hx]
  simp only [bind, Except.bind]

theorem forward {code : Code} {f : File} : ∀ {most left last i j : Nat} {lengths : List Nat}, readLengths code most left last f i = .ok (lengths, j) → i ≤ j := by
  intro most
  induction most with
  | zero => intro left last i j lengths h; unfold readLengths at h; cases h; exact Nat.le_refl _
  | succ most ih =>
    intro left last i j lengths h
    cases left with
    | zero => unfold readLengths at h; cases h; exact Nat.le_refl _
    | succ left =>
      obtain ⟨x, i1, count, length, more, rest, hx, _, _, h1, _⟩ := next_ok h
      have := ih h1
      have := read_forward f code hx
      omega

/-- **The C program gets to the same results as the document.** If the file has these lengths, then all numbers of the
    program are right behind the last one: the place in the file, the length of any symbol, how many symbols have any
    length but 0, and how many have a codeword. Symbols that no number stands for keep the length 0 that they had. -/
theorem follows (any : Followed.Any) (code : Code) (behind : Nat → Nat) (f : File) (right : Right behind f) (known : ∀ {i a j}, code.read f i = .ok (a, j) → a < 19) (hz : any.n ≠ 0) :
    ∀ (most left last i : Nat) (lengths : List Nat) (j : Nat) (s : Followed.State), readLengths code most left last f i = .ok (lengths, j) → j < 2 ^ 32 → last < 16 →
      s.said.«at» = i → s.said.most = most → s.said.left = left → s.said.last = last →
      (∀ k : Nat, any.s = s.said.next + k → s.said.length = 0) →
      ∃ t, run any code behind f most s = .ok t ∧ lengths.length = left ∧ t.said.wrong = s.said.wrong ∧ (t.said.left = 0 ∨ t.said.most = 0) ∧
        t.said.«at» = j ∧
        t.said.symbols = s.said.symbols + (lengths.countP (fun l : Nat => decide (l ≠ 0)) : Nat) ∧
        t.said.number = s.said.number + (lengths.countP (fun l : Nat => decide ((l : Int) = any.n)) : Nat) ∧
        (∀ k : Nat, any.s = s.said.next + k → k < left → t.said.length = (lengths[k]! : Nat)) ∧
        ((any.s < s.said.next ∨ s.said.next + left ≤ any.s) → t.said.length = s.said.length) := by
  intro most
  induction most with
  | zero =>
    intro left last i lengths j s h hj hl hat hmost hleft hlast h0
    have : (lengths, j) = (.replicate left 0, i) := by unfold readLengths at h; cases h; rfl
    cases this
    refine ⟨s, rfl, by simp, rfl, .inr (by simpa using hmost), hat, by simp [List.countP_replicate], ?_, ?_, fun _ => rfl⟩
    · have : ¬((0 : Int) = any.n) := fun e => hz e.symm
      simp [List.countP_replicate, this]
    · intro k hk hk2
      rw [h0 k hk]
      simp [hk2]
  | succ most ih =>
    intro left last i lengths j s h hj hl hat hmost hleft hlast h0
    cases left with
    | zero =>
      have : (lengths, j) = ([], i) := by unfold readLengths at h; cases h; rfl
      cases this
      exact ⟨s, by simp [run, hleft]; rfl, rfl, rfl, .inl (by simpa using hleft), hat, by simp, by simp, by intro k _ hk; omega, fun _ => rfl⟩
    | succ left =>
      obtain ⟨x, i1, count, length, more, rest, hx, is, hc, h1, rfl⟩ := next_ok h
      have a1 := read_forward f code hx
      have a2 := forward h1
      have hx19 := known hx
      have step := step_ok any s x (i1 - i) (behind i1) count last length more (left + 1) hx19 hlast hl (by simpa using hleft) (by omega) (by omega) hc (by omega) (by
        rcases is with ⟨h, m, ⟨v, hv, c⟩, l⟩ | ⟨h, m, ⟨v, hv, c⟩, l⟩ | ⟨h, m, ⟨v, hv, c⟩, l⟩ | ⟨⟨n1, n2, n3⟩, m, c, l⟩
        · have := right i1 2 v (by omega) hv; omega
        · have := right i1 3 v (by omega) hv; omega
        · have := right i1 7 v (by omega) hv; omega
        · omega)
      have hlength : length < 16 := by
        rcases is with ⟨_, _, _, l⟩ | ⟨_, _, _, l⟩ | ⟨_, _, _, l⟩ | ⟨⟨n1, n2, n3⟩, _, _, l⟩ <;> omega
      generalize ht : saysNumber any s x (i1 - i) (behind i1) = t at step
      obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9⟩ := step
      obtain ⟨u, u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ := ih (left + 1 - count) (if length = 0 then last else length) (i1 + more) rest j t h1 hj (by split <;> omega)
        (by omega) (by omega) t4 t6 (by
          intro k hk
          have := h0 (count + k) (by omega)
          rw [t9, ite_eq_right (by omega), this])
      refine ⟨u, ?_, by simp [u2]; omega, by rw [u3, t3], u4, u5, ?_, ?_, ?_, ?_⟩
      · have go : ¬(s.said.left = 0 ∨ s.said.most = 0) := by omega
        rw [run_step go (by rw [hat]; exact hx), hat, ht, u1]
      · rw [u6, t7, List.countP_append, List.countP_replicate]
        by_cases e : length = 0 <;> simp [e] <;> omega
      · rw [u7, t8, List.countP_append, List.countP_replicate]
        by_cases e : (length : Int) = any.n <;> simp [e] <;> omega
      · intro k hk hk2
        by_cases e : k < count
        · rw [u9 (by omega), t9, ite_eq_left (by omega)]
          simp [List.getElem?_append, e]
        · rw [u8 (k - count) (by omega) (by omega)]
          simp [List.getElem?_append, e]
      · intro out
        rw [u9 (by omega), t9, ite_eq_right (by omega)]

end Kotsubu.Spec.Vp8l.Same
