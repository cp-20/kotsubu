import Spec.WriterNear

/-! # write_tokens() writes the bits of each token

`WriteTokens.run` is the C function write_tokens() in native/vp8l.c. A token has a symbol, and the number and the value of the bits behind
its codeword. The function adds both at once. After it, the codeword of each token is at its place, and its other bits are behind it. -/

namespace Kotsubu.Spec.Writer.Followed

/-- The symbol of a token, how many bits are behind its codeword, and their value -/
def symbolOf (token : Nat) : Nat := token &&& 511
def moreOf (token : Nat) : Nat := (token >>> 9) &&& 15
def valueOf (token : Nat) : Nat := token >>> 13

/-- How many bits a token has in the file, and these bits as a number -/
def tokenBits (codes : Nat → Nat) (token : Nat) : Nat := codes (symbolOf token) >>> 16 + moreOf token
def tokenWord (codes : Nat → Nat) (token : Nat) : Nat := (codes (symbolOf token) &&& 65535) ||| (valueOf token <<< (codes (symbolOf token) >>> 16))

/-- The codeword of this token has up to 15 bits, and no number has more bits than it should. -/
structure CleanToken (codes : Nat → Nat) (token : Nat) : Prop where
  short : codes (symbolOf token) >>> 16 ≤ 15
  word : codes (symbolOf token) &&& 65535 < 2 ^ (codes (symbolOf token) >>> 16)
  value : valueOf token < 2 ^ moreOf token

theorem more_few (token : Nat) : moreOf token ≤ 15 := Nat.and_le_right

theorem CleanToken.few {codes : Nat → Nat} {token : Nat} (h : CleanToken codes token) : tokenBits codes token ≤ 30 := by
  have := more_few token
  have := h.short
  unfold tokenBits
  omega

theorem CleanToken.small {codes : Nat → Nat} {token : Nat} (h : CleanToken codes token) : tokenWord codes token < 2 ^ tokenBits codes token := by
  refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le h.word (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))) ?_
  rw [Nat.shiftLeft_eq, tokenBits, Nat.pow_add, Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_left h.value (Nat.two_pow_pos _)

/-- A number of two parts is one part behind the other. -/
theorem Holds.two {v : Nat → Bool} {p a b x y : Nat} (h : Holds v p (a + b) (x ||| y <<< a)) (small : x < 2 ^ a) : Holds v p a x ∧ Holds v (p + a) b y := by
  constructor
  · intro j hj
    rw [h j (by omega), Nat.testBit_or, Nat.testBit_shiftLeft]
    simp only [show ¬ j ≥ a by omega, decide_false, Bool.false_and, Bool.or_false]
  · intro j hj
    have none : x.testBit (a + j) = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    rw [Nat.add_assoc, h (a + j) (by omega), Nat.testBit_or, Nat.testBit_shiftLeft, none]
    simp only [show a + j ≥ a by omega, decide_true, Bool.true_and, Bool.false_or, Nat.add_sub_cancel_left]

/-- After the first m bits, which are those of `old`, the output has k numbers: number i has c i bits, and it is x i. -/
def Numbers (start : Pointer) (m : Nat) (old : Nat → Bool) (c x : Nat → Nat) (k : Nat) (memory : Memory) (b : Bits) (v : Nat → Bool) : Prop :=
  Wrote start memory b (m + sumTo c k) v ∧ (∀ i < m, v i = old i) ∧ ∀ i < k, Holds v (m + sumTo c i) (c i) (x i)

theorem Numbers.none {start : Pointer} {m : Nat} {old : Nat → Bool} {memory : Memory} {b : Bits} (h : Wrote start memory b m old) (c x : Nat → Nat) : Numbers start m old c x 0 memory b old :=
  ⟨h, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

/-- The bits that wait in the word are also in the memory already. -/
def Stored (memory : Memory) (b : Bits) : Prop := memory b.out.block b.out.place = b.bits % 256

theorem spill_stored (memory : Memory) {b : Bits} (room : b.used < 64) : Stored (spill memory b).1 (spill memory b).2 := by
  have high : b.used &&& 56 = 8 * (b.used / 8) := (by decide : ∀ u < 64, u &&& 56 = 8 * (u / 8)) b.used room
  show (b.out.store memory 8 b.bits) b.out.block (b.out.place + ((b.used / 8 : Nat) : Int)) = (b.bits >>> (b.used &&& 56)) % 256
  have inside : b.out.place ≤ b.out.place + ((b.used / 8 : Nat) : Int) ∧ b.out.place + ((b.used / 8 : Nat) : Int) < b.out.place + ((8 : Nat) : Int) := ⟨by omega, by omega⟩
  have at' : (b.out.place + ((b.used / 8 : Nat) : Int) - b.out.place).toNat = b.used / 8 := by omega
  simp only [Pointer.store, inside, and_self, true_and, if_true, at', high]

/-- **put() and spill() add the next number.** -/
theorem Numbers.more {start : Pointer} {m k : Nat} {old v : Nat → Bool} {c x : Nat → Nat} {memory : Memory} {b : Bits} (h : Numbers start m old c x k memory b v)
    (small : x k < 2 ^ c k) (low : b.used ≤ 7) (few : c k ≤ 30) :
    Numbers start m old c x (k + 1) (spill memory (put b (x k) (c k))).1 (spill memory (put b (x k) (c k))).2 (behind (m + sumTo c k) v (x k)) ∧ (spill memory (put b (x k) (c k))).2.used ≤ 7 ∧
      Stored (spill memory (put b (x k) (c k))).1 (spill memory (put b (x k) (c k))).2 := by
  obtain ⟨wrote, first, all⟩ := h
  have used : (put b (x k) (c k)).used = b.used + c k := by
    show (b.used + c k) % 2 ^ 32 = _
    exact Nat.mod_eq_of_lt (by omega)
  have all' := (wrote.put small (by omega)).spill (by omega)
  rw [Nat.add_assoc] at all'
  refine ⟨⟨all', fun i hi => ?_, fun i hi => ?_⟩, Nat.and_le_right, spill_stored _ (by omega)⟩
  · simp only [behind, show i < m + sumTo c k by omega, if_true]; exact first i hi
  · by_cases e : i = k
    · subst e; exact Holds.new _ _ _ _
    · have up := sumTo_small (f := c) (show i + 1 ≤ k by omega)
      simp only [sumTo] at up
      exact (all i (by omega)).keep (by omega) _

namespace WriteTokens

/-- The variables before the loop -/
def begun (a : State) : State := { a with out := a.b.out, bits := a.b.bits, used := a.b.used, i := 0 }

theorem run_is (fuel : Nat) (a : State) : run fuel a =
    { loop fuel more1 (step1 fuel) (begun a) with b := { out := (loop fuel more1 (step1 fuel) (begun a)).out, bits := (loop fuel more1 (step1 fuel) (begun a)).bits, used := (loop fuel more1 (step1 fuel) (begun a)).used } } := rfl

/-- One pass is put() with both numbers at once, and spill(). -/
theorem step1_is (fuel : Nat) (s : State) (clean : CleanToken s.codes (s.tokens s.i)) :
    ((step1 fuel s).memory, ({ out := (step1 fuel s).out, bits := (step1 fuel s).bits, used := (step1 fuel s).used } : Bits)) =
      spill s.memory (put { out := s.out, bits := s.bits, used := s.used } (tokenWord s.codes (s.tokens s.i)) (tokenBits s.codes (s.tokens s.i))) := by
  have more := more_few (s.tokens s.i)
  have short := clean.short
  have e1 : (valueOf (s.tokens s.i) <<< (s.codes (symbolOf (s.tokens s.i)) >>> 16)) % 2 ^ 32 = valueOf (s.tokens s.i) <<< (s.codes (symbolOf (s.tokens s.i)) >>> 16) := by
    refine Nat.mod_eq_of_lt ?_
    rw [Nat.shiftLeft_eq]
    refine Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right clean.value (Nat.two_pow_pos _)) ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have e2 : (s.codes (symbolOf (s.tokens s.i)) >>> 16 + moreOf (s.tokens s.i)) % 2 ^ 32 = s.codes (symbolOf (s.tokens s.i)) >>> 16 + moreOf (s.tokens s.i) := Nat.mod_eq_of_lt (by omega)
  unfold symbolOf at e1 e2
  unfold valueOf at e1
  unfold moreOf at e2
  simp only [step1, tokenAt, codeAt, Nat.add_zero, e1, e2, spill, put, tokenWord, tokenBits, symbolOf, moreOf, valueOf]

/-- **write_tokens() writes the bits of all tokens, one behind the other.** -/
theorem written {a : State} {start : Pointer} {m n fuel : Nat} {old : Nat → Bool} (number : a.n = n) (before : Wrote start a.memory a.b m old) (low : a.b.used ≤ 7)
    (clean : ∀ i < n, CleanToken a.codes (a.tokens i)) (few : n < 2 ^ 32) (enough : n ≤ fuel) :
    ∃ v, Numbers start m old (fun i => tokenBits a.codes (a.tokens i)) (fun i => tokenWord a.codes (a.tokens i)) n (run fuel a).memory (run fuel a).b v ∧ (run fuel a).b.used ≤ 7 ∧
      (0 < n → Stored (run fuel a).memory (run fuel a).b) := by
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => s.tokens = a.tokens ∧ s.codes = a.codes ∧ s.n = n ∧ s.i ≤ n ∧ s.used ≤ 7 ∧ (s.i = 0 ∨ Stored s.memory { out := s.out, bits := s.bits, used := s.used }) ∧
      ∃ v, Numbers start m old (fun i => tokenBits a.codes (a.tokens i)) (fun i => tokenWord a.codes (a.tokens i)) s.i s.memory { out := s.out, bits := s.bits, used := s.used } v)
    (fun s => n - s.i) (by
    rintro s ⟨tokens, codes, count, less, used, -, v, now⟩ go
    simp only [more1, decide_eq_true_eq, count] at go
    have good := clean s.i go
    have is := step1_is fuel s (by rw [codes, tokens]; exact good)
    rw [codes, tokens] at is
    have next := now.more good.small used good.few
    rw [← is] at next
    have i : (step1 fuel s).i = s.i + 1 := by show (s.i + 1) % 2 ^ 32 = _; exact Nat.mod_eq_of_lt (by omega)
    rw [← i] at next
    exact ⟨⟨tokens, codes, count, by omega, next.2.1, Or.inr next.2.2, _, next.1⟩, by omega⟩)
    fuel (begun a) ⟨rfl, rfl, number, Nat.zero_le _, low, Or.inl rfl, old, Numbers.none before _ _⟩ (Nat.le_trans (Nat.sub_le _ _) enough)
  rw [run_is]
  generalize loop fuel more1 (step1 fuel) (begun a) = s at all ⊢
  obtain ⟨⟨tokens, codes, count, less, used, stored, v, now⟩, stop⟩ := all
  simp only [more1, decide_eq_false_iff_not, count] at stop
  have last : s.i = n := by omega
  rw [last] at now
  exact ⟨v, now, used, fun some => stored.resolve_left (by omega)⟩

end WriteTokens

open Vp8l (Code)

/-- What parse_pixels() puts into a token: the index of a new pixel, or the length of a copy and whether it comes from the left -/
structure TokenSays (token length : Nat) (left : Bool) : Prop where
  new : length = 0 → symbolOf token < 256 ∧ moreOf token = 0 ∧ valueOf token = 0
  copy : 1 ≤ length → symbolOf token = 256 + prefixOf (length - 1) ∧ moreOf token = followBits (length - 1) + 1 ∧ valueOf token = restBits (length - 1) ||| left.toNat <<< followBits (length - 1)

/-- The codeword for this token leads a reader to symbol s. -/
def LeadsToken (codes : Nat → Nat) (code : Code) (token s : Nat) : Prop := ∀ (f : File) (i : Nat),
  (∀ j < codes (symbolOf token) >>> 16, lowBit f (i + j) = .ok ((codes (symbolOf token) &&& 65535).testBit j).toNat) → code.read f i = .ok (s, i + codes (symbolOf token) >>> 16)

/-- **A reader understands the bits of a token.** -/
theorem token_read {f : File} {code : Code} {codes tokens length index : Nat → Nat} {left : Nat → Bool} {start : Pointer} {memory : Memory} {b : Bits} {i q m n t : Nat} {old v : Nat → Bool}
    (numbers : Numbers start m old (fun i => tokenBits codes (tokens i)) (fun i => tokenWord codes (tokens i)) n memory b v)
    (file : InFile f i q (m + sumTo (fun i => tokenBits codes (tokens i)) n) v) (behind : q ≤ m) (one : t < n) (clean : CleanToken codes (tokens t)) (says : TokenSays (tokens t) (length t) (left t))
    (leads : LeadsToken codes code (tokens t) (if length t = 0 then index t else 256 + prefixOf (length t - 1))) (small : length t = 0 → index t < 256) :
    TokenAt f code length left index (fun t => i + (m + sumTo (fun i => tokenBits codes (tokens i)) t - q)) t := by
  have low : restBits (length t - 1) < 2 ^ followBits (length t - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨h1, h2⟩ := (numbers.2.2 t one).two clean.word
  have inside : m + sumTo (fun i => tokenBits codes (tokens i)) (t + 1) ≤ m + sumTo (fun i => tokenBits codes (tokens i)) n := Nat.add_le_add_left (sumTo_small (by omega)) m
  have next : sumTo (fun i => tokenBits codes (tokens i)) (t + 1) = sumTo (fun i => tokenBits codes (tokens i)) t + tokenBits codes (tokens t) := rfl
  have size : tokenBits codes (tokens t) = codes (symbolOf (tokens t)) >>> 16 + moreOf (tokens t) := rfl
  obtain ⟨p, is⟩ : ∃ p, sumTo (fun i => tokenBits codes (tokens i)) t = p := ⟨_, rfl⟩
  rw [is] at h1 h2 next
  have first := leads f (i + (m + p - q)) (file.bits h1 (by omega) (by omega))
  constructor
  · intro new
    rw [if_pos new] at first
    refine ⟨small new, ?_⟩
    show code.read f (i + (m + sumTo (fun i => tokenBits codes (tokens i)) t - q)) = .ok (index t, i + (m + sumTo (fun i => tokenBits codes (tokens i)) (t + 1) - q))
    rw [is, first, next, size, (says.new new).2.1]
    congr 2; omega
  · intro long
    obtain ⟨-, s2, s3⟩ := says.copy long
    rw [if_neg (by omega)] at first
    rw [s2, s3] at h2
    obtain ⟨h3, h4⟩ := h2.two low
    have r2 := file.number h3 (by omega) (by omega) low
    have r3 := file.number h4 (by omega) (by omega) (by cases left t <;> decide)
    rw [← is] at first
    refine ⟨_, first, ?_, ?_, ?_⟩
    · rw [← r2]; congr 1; omega
    · rw [← r3]; congr 1; omega
    · show i + (m + sumTo (fun i => tokenBits codes (tokens i)) (t + 1) - q) = _
      rw [next, size, s2]; omega

end Kotsubu.Spec.Writer.Followed
