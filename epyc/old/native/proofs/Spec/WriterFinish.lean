import Spec.WriterAppend

/-! # The last byte and the file

The final call writes a byte exactly when there are pending bits. JPEG
uses one bits for the rest and escapes the complete bytes as well as this
last one. Deflate and both WebP writers use zeros. -/

namespace Kotsubu.Spec.Writer

def Word.filled (f : Format) (w : Word) : Nat :=
  if f = .jpeg then (w.value <<< (8 - w.size)) ||| (2 ^ (8 - w.size) - 1) else w.value

def Buffer.last (f : Format) (s : Buffer) : List UInt8 :=
  if s.held.size = 0 then [] else [(s.held.filled f).toUInt8]

def Buffer.finish (f : Format) (s : Buffer) : File :=
  let bytes := s.bytes ++ s.last f
  asFile (if f = .jpeg then escape bytes else bytes)

private theorem gather_same {a b : Nat → Bool} {n : Nat} (h : ∀ i < n, a i = b i) :
    gather n a = gather n b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    rw [gather, gather, h 0 (by omega), ih (a := fun j => a (j + 1)) (b := fun j => b (j + 1))
      (fun j hj => h _ (by omega))]

private theorem gather_value {n x : Nat} (h : x < 2 ^ n) : gather n x.testBit = x := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using h
    subst x
    rfl
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have tail : (fun j => x.testBit (j + 1)) = (x / 2).testBit :=
      funext fun j => (Nat.testBit_div_two ..).symm
    rw [gather, testBit_zero_value, tail, ih (by omega), Nat.add_comm, Nat.div_add_mod]

private theorem filled_bit {w : Word} {j : Nat} (f : Format) (h : w.size ≤ 8) (a : w.Clean)
    (b : j < 8) :
    ((w.bits f)[place f j]?.getD (f == .jpeg)) = (w.filled f).testBit j := by
  by_cases jpeg : f = .jpeg
  · subst f
    by_cases inWord : 7 - j < w.size
    · have after : j ≥ 8 - w.size := by omega
      simp [Word.bits, place, Word.filled, List.getElem?_range inWord, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, after, Nat.not_lt.mpr after,
        show w.size - 1 - (7 - j) = j - (8 - w.size) by omega]
    · have tail : j < 8 - w.size := by omega
      have no : (w.bits .jpeg)[7 - j]? = none :=
        List.getElem?_eq_none (by rw [bits_length]; omega)
      simp [place, no, Word.filled, Nat.testBit_two_pow_sub_one, tail]
  · by_cases inWord : j < w.size
    · simp [Word.bits, place, Word.filled, List.getElem?_range inWord, jpeg]
    · have no : (w.bits f)[j]? = none := List.getElem?_eq_none (by rw [bits_length]; omega)
      have low : w.value < 2 ^ j :=
        Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega))
      simp [place, no, Word.filled, jpeg, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt low]

theorem Word.filled_lt {w : Word} (f : Format) (h : w.size ≤ 8) (a : w.Clean) :
    w.filled f < 2 ^ 8 := by
  unfold filled
  split
  · apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq]
      have P := Nat.mul_lt_mul_of_pos_right a (Nat.two_pow_pos (8 - w.size))
      rwa [← Nat.pow_add, Nat.add_sub_of_le h] at P
    · have : 2 ^ (8 - w.size) ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  · exact Nat.lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) h)

private theorem gather_filled {w : Word} (f : Format) (h : w.size ≤ 8) (a : w.Clean) :
    (gather 8 fun j => (w.bits f)[place f j]?.getD (f == .jpeg)) = w.filled f := by
  exact (gather_same (fun _ hj => filled_bit f h a hj)).trans (gather_value (Word.filled_lt f h a))

private theorem packed_last (s : Buffer) (f : Format) (h : s.held.size < 8) (a : s.held.Clean) :
    packedBytes f (s.held.bits f) = s.last f := by
  by_cases z : s.held.size = 0
  · simp [packedBytes, Buffer.last, z]
  · simp only [packedBytes, bits_length, show (s.held.size + 7) / 8 = 1 by omega,
      List.range_one, List.map_cons, Nat.mul_zero, Nat.zero_add, gather_filled f (by omega) a,
      List.map_nil, Buffer.last, ite_eq_right z]

private def atByte (f : Format) (bs : List Bool) (i : Nat) : UInt8 :=
  (gather 8 fun j => bs[8 * i + place f j]?.getD (f == .jpeg)).toUInt8

private theorem atByte_next {xs : List Bool} (h : xs.length = 8) (f : Format) (ys : List Bool)
    (i : Nat) : atByte f (xs ++ ys) (i + 1) = atByte f ys i := by
  apply congrArg Nat.toUInt8
  apply gather_same
  intro j _
  rw [List.getElem?_append_right (by omega), h,
    show 8 * (i + 1) + place f j - 8 = 8 * i + place f j by omega]

private theorem atByte_first {w : Word} (h : w.size = 8) (fit : w.Clean) (f : Format)
    (bs : List Bool) : atByte f (w.bits f ++ bs) 0 = w.value.toUInt8 := by
  apply congrArg Nat.toUInt8
  have full : w.filled f = w.value := by simp [Word.filled, h]
  refine Eq.trans (gather_same ?_) ((gather_filled f (by omega) fit).trans full)
  intro j hj
  rw [Nat.mul_zero, Nat.zero_add, List.getElem?_append_left (by rw [bits_length, h]; unfold place; split <;> omega)]

private theorem packed_head (f : Format) (b : UInt8) (bs : List Bool) :
    packedBytes f ((Word.mk 8 b.toNat).bits f ++ bs) = b :: packedBytes f bs := by
  let w : Word := ⟨8, b.toNat⟩
  have h : (w.bits f).length = 8 := bits_length ..
  change (List.range (((w.bits f ++ bs).length + 7) / 8)).map (atByte f (w.bits f ++ bs)) =
    b :: (List.range ((bs.length + 7) / 8)).map (atByte f bs)
  rw [List.length_append, h, show (8 + bs.length + 7) / 8 = (bs.length + 7) / 8 + 1 by omega,
    List.range_succ_eq_map, List.map_cons, List.map_map]
  apply congr (congrArg List.cons ((atByte_first (w := w) rfl b.toNat_lt f bs).trans (by simp [w])))
  exact List.map_congr_left fun i _ => atByte_next h f bs i

private theorem packed_front (f : Format) (bytes : List UInt8) (bs : List Bool) :
    packedBytes f (octets f bytes ++ bs) = bytes ++ packedBytes f bs := by
  induction bytes with
  | nil => rfl
  | cons b bytes ih =>
    unfold octets at ih ⊢
    rw [List.flatMap_cons, List.append_assoc, packed_head, ih, List.cons_append]

theorem Buffer.finish_pack (f : Format) (s : Buffer)
    (h : s.held.Clean ∧ s.held.size < 8) :
    s.finish f = pack f (s.bits f) := by
  rw [bits, pack, packed_front, packed_last _ f h.2 h.1]
  rfl

/-- With any bits already held, the actual bytes of these steps, plus the
    final partial byte if present, are precisely those of pack. -/
theorem finish_write {f : Format} {tables : Array Alphabet} {ts : List Token}
    (validTables : tables.all fun a => a.kind.format = f && valid a.kind a.size a.table)
    (fits : ts.all (·.fits tables)) {s : Buffer} (start : s.held.Clean ∧ s.held.size < 8) :
    ∃ ws bs, pieces f tables ts = some ws ∧ write f tables ts = some bs ∧
      (s.run f ws).finish f = pack f (s.bits f ++ bs) := by
  obtain ⟨ws, pieces, clean, written⟩ := pieces_write validTables fits
  refine ⟨ws, _, pieces, written, ?_⟩
  rw [Buffer.finish_pack _ _ (Buffer.run_clean f s ws start), Buffer.run_bits f s ws start.1 clean]

/-- Appending exactly enough zero bits (deflate) or always appending seven
    and discarding the left-over zeros (alpha mask) commits the same bytes. -/
theorem Buffer.pad_zero {f : Format} (lowFirst : f ≠ .jpeg) (s : Buffer) {n : Nat}
    (start : s.held.Clean ∧ s.held.size < 8)
    (padding : n = 7 ∨ n = (8 - s.held.size) % 8) :
    (s.push f ⟨n, 0⟩).bytes = s.bytes ++ s.last f := by
  have z : (s.held.join f ⟨n, 0⟩).value = s.held.value := by simp [Word.join, lowFirst]
  have len : (s.held.join f ⟨n, 0⟩).size = s.held.size + n := rfl
  have small : s.held.value < 2 ^ 8 :=
    Nat.lt_of_lt_of_le start.1 (Nat.pow_le_pow_right (by decide) (by omega))
  change s.bytes ++ (s.held.join f ⟨n, 0⟩).complete f = _
  by_cases whole : s.held.size = 0
  · simp [Word.complete, len, last, whole]
    omega
  · have one : (s.held.size + n) / 8 = 1 := by omega
    simp [Word.complete, len, one, last, whole, Word.part, z, Word.filled, lowFirst, Nat.mod_eq_of_lt small]

end Kotsubu.Spec.Writer
