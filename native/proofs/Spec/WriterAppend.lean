import Spec.WriterRecover

/-! # Joining words and committing the complete bytes

The arguments and results here are the fields checked by the promises in
the four writers. Each word is right aligned. For a writer whose pending
bits sit at the top of the register we take exactly those high bits. For
JPEG the bytes given here in stream order are stored backwards in memory.
The unused bytes of a wide store are outside the committed prefix. -/

namespace Kotsubu.Spec.Writer

def Word.Clean (w : Word) : Prop := w.value < 2 ^ w.size

/-- JOIN_LOW or JOIN_HIGH in memory/append.h. -/
def Word.join (f : Format) (x y : Word) : Word :=
  ⟨x.size + y.size, if f = .jpeg then x.value <<< y.size ||| y.value
                    else x.value ||| y.value <<< x.size⟩

/-- The next n bits from i in stream order, right aligned. -/
def Word.part (f : Format) (w : Word) (i n : Nat) : Word :=
  let offset := if f = .jpeg then w.size - i - n else i
  ⟨n, (w.value >>> offset) % 2 ^ n⟩

/-- COMPLETE or COMPLETE_BACKWARDS. -/
def Word.complete (f : Format) (w : Word) : List UInt8 :=
  (List.range (w.size / 8)).map fun j => (w.part f (8 * j) 8).value.toUInt8

/-- REMAIN in a low-first stream. In JPEG the residual bits are the low
    bits of the concatenation. -/
def Word.residue (f : Format) (w : Word) : Word :=
  w.part f (8 * (w.size / 8)) (w.size % 8)

def octets (f : Format) (bytes : List UInt8) : List Bool :=
  bytes.flatMap fun b => (Word.mk 8 b.toNat).bits f

/-- Bits known to belong to the output, and bits for the next call. -/
structure Buffer where
  bytes : List UInt8 := []
  held : Word := ⟨0, 0⟩
  deriving Repr, DecidableEq

def Buffer.bits (f : Format) (s : Buffer) : List Bool :=
  octets f s.bytes ++ s.held.bits f

def Buffer.put (f : Format) (s : Buffer) (w : Word) : Buffer :=
  {s with held := s.held.join f w}

def Buffer.spill (f : Format) (s : Buffer) : Buffer :=
  ⟨s.bytes ++ s.held.complete f, s.held.residue f⟩

def Buffer.push (f : Format) (s : Buffer) (w : Word) : Buffer :=
  (s.put f w).spill f

private def segment (f : Format) (w : Word) (i n : Nat) : List Bool :=
  (List.range n).map fun j =>
    w.value.testBit (if f = .jpeg then w.size - 1 - (i + j) else i + j)

private theorem segment_add (f : Format) (w : Word) (i n m : Nat) :
    segment f w i (n + m) = segment f w i n ++ segment f w (i + n) m := by
  simp only [segment, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun _ _ => by simp [Nat.add_assoc]

private theorem segment_all (f : Format) (w : Word) :
    segment f w 0 w.size = w.bits f := by simp [segment, Word.bits]

theorem Word.part_clean (f : Format) (w : Word) (i n : Nat) :
    (w.part f i n).Clean :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem part_bits {w : Word} {i n : Nat} (f : Format) (h : i + n ≤ w.size) :
    (w.part f i n).bits f = segment f w i n := by
  simp only [segment, Word.bits, Word.part]
  apply List.map_congr_left
  intro j hj
  have := List.mem_range.mp hj
  have b : (if f = .jpeg then n - 1 - j else j) < n := by split <;> omega
  simp only [Nat.testBit_mod_two_pow, b, decide_true, Bool.true_and, Nat.testBit_shiftRight]
  congr 1
  split <;> omega

/-- A field may be split inside a token. The first part can
    depend on its prefix and the rest on the decoding context. -/
theorem Word.parts (f : Format) (w : Word) {n m : Nat} (size : n + m = w.size) :
    (w.part f 0 n).bits f ++ (w.part f n m).bits f = w.bits f := by
  have same := segment_add f w 0 n m
  rw [Nat.zero_add, size, segment_all] at same
  rw [part_bits f (by omega), part_bits f (by omega), same]

private theorem complete_prefix (f : Format) (w : Word) (k : Nat) (h : 8 * k ≤ w.size) :
    octets f ((List.range k).map fun j => (w.part f (8 * j) 8).value.toUInt8) =
      segment f w 0 (8 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.map_append, Nat.mul_succ, segment_add, Nat.zero_add]
    have bound := w.part_clean f (8 * k) 8
    change (w.part f (8 * k) 8).value < 2 ^ 8 at bound
    unfold octets at ih ⊢
    simp only [List.flatMap_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, ih (by omega), Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt bound]
    exact congrArg (_ ++ ·) (part_bits f (show 8 * k + 8 ≤ w.size by omega))

theorem Word.split_bits (f : Format) (w : Word) :
    octets f (w.complete f) ++ (w.residue f).bits f = w.bits f := by
  unfold complete residue
  have h := segment_add f w 0 (8 * (w.size / 8)) (w.size % 8)
  rw [Nat.zero_add, Nat.div_add_mod, segment_all] at h
  rw [complete_prefix f w _ (by omega), part_bits f (by omega), h]

theorem Buffer.spill_bits (f : Format) (s : Buffer) :
    (s.spill f).bits f = s.bits f := by
  simp only [spill, bits, octets, List.flatMap_append, List.append_assoc]
  exact congrArg (_ ++ ·) (s.held.split_bits f)

private theorem low_join {n x : Nat} (fit : x < 2 ^ n) (m y : Nat) :
    low (n + m) (x ||| y <<< n) = low n x ++ low m y := by
  simp only [low, Word.bits, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    simp [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.not_le.mpr this]
  · apply List.map_congr_left
    intro i _
    have b : x < 2 ^ (n + i) := Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega))
    have z : x.testBit (n + i) = false := by
      simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt b]
    simp [Nat.testBit_or, Nat.testBit_shiftLeft, z]

private theorem high_reverse (n x : Nat) : high n x = (low n x).reverse := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [high_succ, low_succ, List.reverse_cons, ih]

theorem Word.join_bits {x y : Word} (f : Format) (a : x.Clean) (b : y.Clean) :
    (x.join f y).bits f = x.bits f ++ y.bits f := by
  obtain ⟨n, v⟩ := x
  obtain ⟨m, u⟩ := y
  by_cases h : f = .jpeg
  · subst f
    change high (n + m) (v <<< m ||| u) = high n v ++ high m u
    rw [Nat.or_comm, Nat.add_comm n, high_reverse, low_join b, List.reverse_append,
      high_reverse, high_reverse]
  · simp only [join, ite_eq_right h, bits_low h]
    exact low_join a _ _

theorem Buffer.push_bits {s : Buffer} {w : Word} (f : Format) (a : s.held.Clean) (b : w.Clean) :
    (s.push f w).bits f = s.bits f ++ w.bits f := by
  rw [push, spill_bits]
  simp only [bits, put, Word.join_bits f a b, List.append_assoc]

theorem Buffer.push_clean (s : Buffer) (w : Word) (f : Format) :
    (s.push f w).held.Clean ∧ (s.push f w).held.size < 8 :=
  ⟨Word.part_clean .., Nat.mod_lt _ (by decide)⟩

private theorem shifted_lt {x n : Nat} (h : x < 2 ^ n) (m : Nat) :
    x <<< m < 2 ^ (n + m) := by
  rw [Nat.shiftLeft_eq, Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)

theorem Word.join_clean {x y : Word} (f : Format) (a : x.Clean) (b : y.Clean) :
    (x.join f y).Clean := by
  simp only [Clean, join] at *
  split
  · exact Nat.or_lt_two_pow (shifted_lt a _) (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide) (by omega)))
  · rw [Nat.add_comm]
    exact Nat.or_lt_two_pow (Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega))) (shifted_lt b _)

def Buffer.run (f : Format) (s : Buffer) (words : List Word) : Buffer :=
  words.foldl (Buffer.push f) s

theorem Buffer.run_bits (f : Format) (s : Buffer) (ws : List Word) (a : s.held.Clean)
    (b : ∀ w ∈ ws, w.Clean) :
    (s.run f ws).bits f = s.bits f ++ ws.flatMap (·.bits f) := by
  unfold run
  induction ws generalizing s with
  | nil => simp
  | cons w ws ih =>
    simp only [List.forall_mem_cons] at b
    rw [List.foldl_cons, ih _ (s.push_clean w f).1 b.2, Buffer.push_bits f a b.1,
      List.flatMap_cons, List.append_assoc]

theorem Buffer.run_clean (f : Format) (s : Buffer) (ws : List Word)
    (a : s.held.Clean ∧ s.held.size < 8) :
    (s.run f ws).held.Clean ∧ (s.run f ws).held.size < 8 := by
  unfold run
  induction ws generalizing s with
  | nil => exact a
  | cons w ws ih => exact ih _ (s.push_clean w f)

/-- The actual sequence of arguments, including zero-bit codes. -/
def pieces (f : Format) (tables : Array Alphabet) : List Token → Option (List Word)
  | [] => some []
  | ⟨none, x⟩ :: ts => (pieces f tables ts).map (x :: ·)
  | ⟨some (i, s), x⟩ :: ts => do
    let a ← tables[i]?
    let w ← (number f a.table).lookup s
    return w :: x :: (← pieces f tables ts)

theorem pieces_write {f : Format} {tables : Array Alphabet} {ts : List Token}
    (validTables : tables.all fun a => a.kind.format = f && valid a.kind a.size a.table)
    (fits : ts.all (·.fits tables)) :
    ∃ ws, pieces f tables ts = some ws ∧ (∀ w ∈ ws, w.Clean) ∧
      write f tables ts = some (ws.flatMap (·.bits f)) := by
  induction ts with
  | nil => exact ⟨[], rfl, by simp, rfl⟩
  | cons t ts ih =>
    rw [List.all_cons, Bool.and_eq_true] at fits
    obtain ⟨ws, got, clean, written⟩ := ih fits.2
    obtain ⟨code, x⟩ := t
    have fit := fits.1
    simp only [Token.fits, Bool.and_eq_true, decide_eq_true_eq] at fit
    cases code with
    | none =>
      refine ⟨x :: ws, by simp [pieces, got], List.forall_mem_cons.mpr ⟨fit.1, clean⟩, ?_⟩
      exact write_cons (by rfl) written
    | some code =>
      obtain ⟨i, s⟩ := code
      obtain ⟨a, here, present⟩ := (Option.any_eq_true ..).mp fit.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at present
      have validA := Array.all_eq_true_iff_forall_mem.mp validTables a (Array.mem_of_getElem? here)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at validA
      obtain ⟨w, assigned, _⟩ := read_code validA.1 validA.2 present.1
      have ok := canonical _ _ _ validA.2
      simp only [agrees, Bool.and_eq_true, validA.1, List.all_eq_true] at ok
      have small : w.value < 2 ^ w.size := of_decide_eq_true (ok.1 _ (mem_of_lookup assigned))
      refine ⟨w :: x :: ws, by simp [pieces, here, got, assigned],
        List.forall_mem_cons.mpr ⟨small, List.forall_mem_cons.mpr ⟨fit.1, clean⟩⟩, ?_⟩
      rw [List.flatMap_cons, List.flatMap_cons, ← List.append_assoc]
      apply write_cons _ written
      simp [emit, Array.getElem?_map, here, assigned]

/-- info: 'Kotsubu.Spec.Writer.Word.parts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Word.parts

end Kotsubu.Spec.Writer
