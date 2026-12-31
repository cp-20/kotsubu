import Spec.WriterNearHead

/-! # A frame with a table of colors has its picture

write_token_head() writes the head of the file, append_tokens() moves its bytes, and write_all() calls write_tokens() for some tokens after
the others. `near_lossless` says that a reader gets the given picture then. These things have to be true for it, and are about other functions:
- Each pixel has an index, and the table has its color at the place that `ranks` gives for this index (find_color(), sort_colors()).
- The tokens stand for the indices, and `uses` counts them (parse_pixels()).
- The moved bytes stay the same. -/

namespace Kotsubu.Spec.Writer.Followed

open Vp8l (Code Group widthBits)

/-- More numbers behind the others -/
theorem Numbers.join {start : Pointer} {m k l : Nat} {old v w : Nat → Bool} {c x : Nat → Nat} {memory memory' : Memory} {b b' : Bits} (h : Numbers start m old c x k memory b v)
    (g : Numbers start (m + sumTo c k) v (fun j => c (k + j)) (fun j => x (k + j)) l memory' b' w) : Numbers start m old c x (k + l) memory' b' w := by
  obtain ⟨-, h2, h3⟩ := h
  obtain ⟨g1, g2, g3⟩ := g
  refine ⟨by rw [sumTo_behind, ← Nat.add_assoc]; exact g1, fun i hi => by rw [g2 i (by omega)]; exact h2 i hi, fun i hi => ?_⟩
  by_cases low : i < k
  · have up := sumTo_small (f := c) (show i + 1 ≤ k by omega)
    simp only [sumTo] at up
    exact fun j hj => by rw [g2 _ (by omega)]; exact h3 i low j hj
  · have : Holds w (m + sumTo c k + sumTo (fun j => c (k + j)) (i - k)) (c (k + (i - k))) (x (k + (i - k))) := g3 (i - k) (by omega)
    rw [Nat.add_assoc, ← sumTo_behind, show k + (i - k) = i by omega] at this
    exact this

/-- write_all() calls write_tokens() for the first j tokens, for at least one each time. -/
inductive Batches (tokens codes : Nat → Nat) (fuel : Nat) (memory : Memory) (b : Bits) : Nat → Memory → Bits → Prop
  | none : Batches tokens codes fuel memory b 0 memory b
  | more {j : Nat} {memory' : Memory} {b' : Bits} (before : Batches tokens codes fuel memory b j memory' b') (a : WriteTokens.State) (memory_is : a.memory = memory') (word : a.b = b')
      (next : a.tokens = fun k => tokens (j + k)) (codes_are : a.codes = codes) (some : 1 ≤ a.n) (few : a.n < 2 ^ 32 ∧ a.n ≤ fuel) :
      Batches tokens codes fuel memory b (j + a.n) (WriteTokens.run fuel a).memory (WriteTokens.run fuel a).b

theorem Batches.written {tokens codes : Nat → Nat} {fuel j : Nat} {memory memory' : Memory} {b b' : Bits} {start : Pointer} {m : Nat} {old : Nat → Bool} (h : Batches tokens codes fuel memory b j memory' b')
    (before : Wrote start memory b m old) (low : b.used ≤ 7) (clean : ∀ i < j, CleanToken codes (tokens i)) :
    ∃ v, Numbers start m old (fun i => tokenBits codes (tokens i)) (fun i => tokenWord codes (tokens i)) j memory' b' v ∧ b'.used ≤ 7 ∧ (0 < j → Stored memory' b') := by
  induction h with
  | none => exact ⟨old, Numbers.none before _ _, low, fun no => absurd no (Nat.lt_irrefl 0)⟩
  | @more j memory' b' all a memory_is word next codes_are some few ih =>
    obtain ⟨v, now, used, -⟩ := ih (fun i hi => clean i (by omega))
    obtain ⟨v', more, used', stored⟩ := WriteTokens.written (a := a) (n := a.n) (fuel := fuel) (old := v) rfl (by rw [memory_is, word]; exact now.1) (by rw [word]; exact used)
      (fun i hi => by rw [codes_are, next]; exact clean (j + i) (by omega)) few.1 few.2
    rw [codes_are, next] at more
    exact ⟨v', now.join more, used', fun _ => stored (by omega)⟩

/-- How many bytes there are, with the last one that isn't complete -/
def sizeFrom (start : Pointer) (b : Bits) : Nat := (b.out.place - start.place).toNat + (decide (b.used > 0)).toNat

/-- Each bit of the file: those that were written, and zeros behind them -/
theorem stored_bits {start : Pointer} {memory : Memory} {b : Bits} {stop : Nat} {v : Nat → Bool} (h : Wrote start memory b stop v) (used : b.used ≤ 7) (stored : Stored memory b) :
    (stop + 7) / 8 = sizeFrom start b ∧ ∀ i < 8 * sizeFrom start b, lowBit (fileOf (fun i => memory start.block (start.place + (i : Int))) (sizeFrom start b)) i = .ok (decide (i < stop) && v i).toNat := by
  obtain ⟨k, block, place, number, done, waits⟩ := h
  have size : sizeFrom start b = k + (b.used + 7) / 8 := by
    unfold sizeFrom
    rw [show (b.out.place - start.place).toNat = k by omega]
    by_cases z : b.used > 0
    · rw [decide_eq_true z]; show k + 1 = _; omega
    · rw [decide_eq_false z]; show k + 0 = _; omega
  refine ⟨by omega, fun i hi => ?_⟩
  rw [fileOf_bit hi]
  (try simp only)
  by_cases low : i < 8 * k
  · rw [show decide (i < stop) = true from decide_eq_true (by omega), Bool.true_and]
    exact congrArg (fun b : Bool => Except.ok b.toNat) (done i low)
  · have here : i / 8 = k := by omega
    have byte : memory start.block (start.place + (k : Int)) = b.bits % 256 := by rw [← place, ← block]; exact stored
    rw [here, byte, show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, waits, show 8 * k + i % 8 = i by omega, show decide (i % 8 < 8) = true from decide_eq_true (by omega), Bool.true_and,
      show decide (i % 8 < b.used) = decide (i < stop) from decide_eq_decide.mpr (by omega)]

/-- The first pixel of a token -/
def firstOf (length : Nat → Nat) (t : Nat) : Nat := sumTo (fun t => max 1 (length t)) t

section
variable {length value : Nat → Nat} {left : Nat → Bool} {w : Nat}

theorem Near.first {t p : Nat} (near : Near length left value w t p) : p = firstOf length t := by
  induction near with
  | start => rfl
  | @one t p before new ih => show p + 1 = firstOf length t + max 1 (length t); omega
  | @copy t p before long inside same ih => show p + length t = firstOf length t + max 1 (length t); omega

theorem Near.short {n p : Nat} (near : Near length left value w n p) : ∀ t < n, length t ≤ 4096 := by
  induction near with
  | start => exact fun t ht => absurd ht (Nat.not_lt_zero t)
  | @one n p before new ih =>
    intro t ht
    by_cases e : t = n
    · subst e; omega
    · exact ih t (by omega)
  | @copy n p before long inside same ih =>
    intro t ht
    by_cases e : t = n
    · subst e; exact long.2
    · exact ih t (by omega)

/-- The same copies are right with other names for the indices. -/
theorem Near.rename {n p : Nat} (near : Near length left value w n p) (name : Nat → Nat) : Near length left (fun k => name (value k)) w n p := by
  induction near with
  | start => exact .start
  | one before new ih => exact .one ih new
  | copy before long inside same ih => exact .copy ih long inside fun k hk => congrArg name (same k hk)
end

/-- The number of a symbol in the file -/
def newNumber (ranks : Nat → Nat) (b symbol : Nat) : Nat := (SortedSymbol.run 8 { (default : SortedSymbol.State) with symbol, ranks, bits := b }).result

theorem newNumber_is {ranks : Nat → Nat} {b : Nat} (which : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (small : ∀ i < 2 ^ b, ranks i < 2 ^ b) (symbol : Nat) : NewNumber ranks b symbol (newNumber ranks b symbol) :=
  SortedSymbol.gives (a := { (default : SortedSymbol.State) with symbol, ranks, bits := b }) rfl which small (Nat.le_refl 8)

/-- No number has more bits than it should. -/
theorem TokenSays.value {token length : Nat} {left : Bool} (h : TokenSays token length left) : valueOf token < 2 ^ moreOf token := by
  by_cases new : length = 0
  · obtain ⟨-, m, v⟩ := h.new new
    rw [m, v]; decide
  · obtain ⟨-, m, v⟩ := h.copy (by omega)
    rw [m, v]
    refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) ?_
    rw [Nat.shiftLeft_eq, Nat.pow_succ, Nat.mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (by cases left <;> decide) (Nat.two_pow_pos _)

/-- **A file with a table of colors, whose copies only come from the row above or from the left, has the given picture.** -/
theorem near_lossless {a : WriteTokenHead.State} {start start' out : Pointer} {w h n b count stride fuel : Nat} {v : Nat → Bool} {memory' last : Memory} {final : Bits} {tokens length value pixels : Nat → Nat} {left : Nat → Bool}
    (enough : 2000 ≤ fuel)
    -- The head and the codes
    (width : a.w = w) (height : a.h = h) (number : a.count = n) (sizes : 1 ≤ w ∧ w ≤ 8192 ∧ 1 ≤ h ∧ h ≤ 8192) (few : 1 ≤ n ∧ n ≤ 256) (words : ∀ i, a.colors i < 2 ^ 32)
    (bits : a.bits = b) (which : b = 1 ∨ b = 2 ∨ b = 4 ∨ b = 8) (small : ∀ i < 2 ^ b, a.ranks i < 2 ^ b) (weight : sumTo a.uses 280 < 2 ^ 32 - 1) (before : Wrote start a.memory a.b 0 v) (used : a.b.used = 0)
    -- The tokens, at another place
    (block : out.block = start'.block) (place : out.place - start'.place = (WriteTokenHead.run fuel a).b.out.place - start.place)
    (same : ∀ i : Nat, (i : Int) < (WriteTokenHead.run fuel a).b.out.place - start.place → memory' start'.block (start'.place + (i : Int)) = (WriteTokenHead.run fuel a).memory start.block (start.place + (i : Int)))
    (batches : Batches tokens (WriteTokenHead.run fuel a).codes fuel memory' { (WriteTokenHead.run fuel a).b with out := out } count last final) (some : 0 < count)
    (counted : ∀ t < count, a.uses (symbolOf (tokens t)) ≠ 0)
    -- What the tokens and the colors mean
    (near : Near length left value (Vp8l.divRoundUp w (2 ^ widthBits n)) count (Vp8l.divRoundUp w (2 ^ widthBits n) * h)) (wide : 1 ≤ Vp8l.divRoundUp w (2 ^ widthBits n)) (says : ∀ t < count, TokenSays (tokens t) (length t) (left t))
    (names : ∀ t < count, length t = 0 → symbolOf (tokens t) = value (firstOf length t)) (bytes : ∀ k, value k < 256) (hint : a.opaque ≠ 0 ↔ ∀ r < h, ∀ x < w, pixels (r * stride + x) >>> 24 = 255)
    (colors : ∀ y < h, ∀ x < w, indexAt n w (fun k => newNumber a.ranks b (value k)) x y < n ∧ a.colors (indexAt n w (fun k => newNumber a.ranks b (value k)) x y) = pixels (y * stride + x)) (words' : ∀ j, pixels j < 2 ^ 32) :
    Holding (pictureOf pixels stride w h) (fileOf (fun i => last start'.block (start'.place + (i : Int))) (sizeFrom start' final)) := by
  obtain ⟨v1, q, stop1, g, there⟩ := WriteTokenHead.written (fuel := fuel) width height number sizes few bits which small weight before used enough
  generalize WriteTokenHead.run fuel a = u at place same batches there
  have moved := there.wrote.elsewhere (memory' := memory') block place same
  -- What is known about each token
  have symbols : ∀ t < count, symbolOf (tokens t) < 280 := fun t ht => by
    by_cases new : length t = 0
    · have := ((says t ht).new new).1; omega
    · rw [((says t ht).copy (by omega)).1]
      have := near.short t ht
      have := prefix_length (y := length t - 1) (by omega)
      omega
  have leads := fun t ht => there.leads _ (symbols t ht) (counted t ht) _ (newNumber_is which small _)
  have clean : ∀ t < count, CleanToken u.codes (tokens t) := fun t ht => ⟨(leads t ht).1, (leads t ht).2.1, (says t ht).value⟩
  obtain ⟨v2, all, used', stored⟩ := batches.written moved there.used clean
  obtain ⟨stop, values⟩ := stored_bits all.1 used' (stored some)
  have size := fileOf_size (fun i => last start'.block (start'.place + (i : Int))) (sizeFrom start' final)
  generalize fileOf (fun i => last start'.block (start'.place + (i : Int))) (sizeFrom start' final) = f at values size ⊢
  rw [← size] at values stop
  have after := there.inside
  have total : stop1 ≤ stop1 + sumTo (fun t => tokenBits u.codes (tokens t)) count := Nat.le_add_right _ _
  have file : InFile f 0 0 (stop1 + sumTo (fun t => tokenBits u.codes (tokens t)) count) v2 := fun j _ hj => by
    rw [show 0 + (j - 0) = j by omega, values j (by omega), decide_eq_true hj, Bool.true_and]
  have old : ∀ i < q + 3, v2 i = v1 i := fun i hi => all.2.1 i (by omega)
  have codes := there.reads f (q + 3) (fun j h1 h2 => by
    have := file j (Nat.zero_le _) (by omega)
    rw [show q + 3 + (j - (q + 3)) = 0 + (j - 0) by omega, this, all.2.1 j h2])
  rw [show q + 3 + (stop1 - (q + 3)) = stop1 by omega] at codes
  -- A reader follows the tokens
  have read : ∀ t < count, TokenAt f g.green length left (fun t => newNumber a.ranks b (symbolOf (tokens t))) (fun t => 0 + (stop1 + sumTo (fun t => tokenBits u.codes (tokens t)) t - 0)) t := fun t ht =>
    token_read all file (Nat.zero_le _) ht (clean t ht) (says t ht) (fun f p bits => by
      have := (leads t ht).2.2 f p bits
      by_cases new : length t = 0
      · rw [if_pos new]; exact this
      · have is := ((says t ht).copy (by omega)).1
        rw [if_neg new, ← is]
        rw [(newNumber_is which small (symbolOf (tokens t))).2 (by omega)] at this
        exact this) (fun new => by
      obtain ⟨x, -, is⟩ := (newNumber_is which small (symbolOf (tokens t))).1 ((says t ht).new new).1
      show newNumber a.ranks b (symbolOf (tokens t)) < 256
      omega)
  have image := (near.rename (newNumber a.ranks b)).image read (fun t p ht now new => by
    show newNumber a.ranks b (symbolOf (tokens t)) = newNumber a.ranks b (value p)
    rw [names t ht new, ← now.first]) there.empty there.near wide
  simp only [Nat.zero_add, Nat.sub_zero] at image
  rw [show sumTo (fun t => tokenBits u.codes (tokens t)) 0 = 0 from rfl, Nat.add_zero] at image
  have low : (!(a.opaque != 0)).toNat ≤ 1 := by cases (!(a.opaque != 0)) <;> decide
  have hint' : (!(a.opaque != 0)).toNat = 0 ↔ ∀ r < h, ∀ x < w, pixels (r * stride + x) >>> 24 = 255 := by
    rw [← hint]
    by_cases z : a.opaque = 0
    · simp [z]
    · simp [z]
  obtain ⟨back, rules, bit⟩ := table_reads (value := fun k => newNumber a.ranks b (value k)) (pixels := pixels) (stride := stride) file (there.head.agree old) sizes few low (fun i _ => words i) (by omega) codes.1 codes.2 image (fun k _ => by
    obtain ⟨x, -, is⟩ := (newNumber_is which small (value k)).1 (bytes k)
    show newNumber a.ranks b (value k) < 256
    omega) colors
  have zeros : ∀ i, stop1 + sumTo (fun t => tokenBits u.codes (tokens t)) count ≤ i → i < 8 * f.size → lowBit f i = .ok 0 := fun i h1 h2 => by
    rw [values i h2, decide_eq_false (by omega), Bool.false_and]; rfl
  refine ⟨?_, ?_, _, back, stop.symm, zeros⟩
  · simp only [readVp8l, back, bind, Except.bind, pure, Except.pure]
  · have shown := alpha_shown words' hint' low
    have rest := zero_bits (f := f) (i := stop1 + sumTo (fun t => tokenBits u.codes (tokens t)) count) (n := 8 * f.size - (stop1 + sumTo (fun t => tokenBits u.codes (tokens t)) count)) fun j hj => zeros _ (by omega) (by omega)
    simp only [Webp.strictVp8l, back, bind, Except.bind, pure, Except.pure, show (pictureOf pixels stride w h).h = h from rfl, show (pictureOf pixels stride w h).w = w from rfl, rules, bit, shown, rule, decide_true, if_true, stop, rest]

end Kotsubu.Spec.Writer.Followed
