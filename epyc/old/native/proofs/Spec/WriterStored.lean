import Spec.WriterMatch

/-! # Stored blocks supply the same bytes as literals

Both complementary lengths and every stored byte come from the supplied
bit string. A stored block can start at any bit position. -/

namespace Kotsubu.Spec.Writer

@[simp] theorem octets_size (f : Format) (xs : List UInt8) :
    (octets f xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold octets at ih ⊢
    rw [List.flatMap_cons, List.length_append, bits_length, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem feed_byte {file : File} {i : Nat} {b : UInt8}
    (feed : Feeds .deflate file (8 * i) (low 8 b.toNat)) : byte file i = .ok b.toNat := by
  have one (j : Nat) (small : j < 8) :
      lowBit file (8 * i + j) = .ok (b.toNat.testBit j).toNat := by
    apply feed
    simp [low, Word.bits, List.getElem?_range small]
  by_cases h : i < file.size
  · have found : byte file i = .ok file[i].toNat := by rw [byte, dite_eq_left h]
    rw [found]
    apply congrArg Except.ok
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 8
    · have value := one j hj
      rw [lowBit, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega,
        found, read_bind, read_pure, Except.ok.injEq] at value
      rw [Nat.testBit_eq_decide_div_mod_eq, value]
      cases b.toNat.testBit j <;> rfl
    · have bound : 256 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (i := 8) (by decide) (by omega)
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le file[i].toNat_lt bound),
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le b.toNat_lt bound)]
  · have first := one 0 (by decide)
    rw [lowBit, show (8 * i + 0) / 8 = i by omega, byte, dite_eq_right h, read_error] at first
    contradiction

theorem octet_byte {file : File} {xs : List UInt8} {i j : Nat} {b : UInt8}
    (h : Feeds .deflate file (8 * i) (octets .deflate xs)) (x : xs[j]? = some b) :
    byte file (i + j) = .ok b.toNat := by
  induction xs generalizing i j with
  | nil => contradiction
  | cons a xs ih =>
    change Feeds .deflate file (8 * i) (low 8 a.toNat ++ octets .deflate xs) at h
    obtain ⟨head, tail⟩ := h.append
    rw [low_length] at tail
    cases j with
    | zero =>
      have eq : a = b := Option.some.inj x
      subst a
      exact feed_byte head
    | succ j =>
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact ih (by rw [Nat.mul_succ]; exact tail) x

theorem octet_part {file : File} {xs : List UInt8} {i : Nat}
    (space : i + xs.length ≤ file.size) (h : Feeds .deflate file (8 * i) (octets .deflate xs)) :
    part file i xs.length = .ok (asFile xs) := by
  simp only [part, rule, space, decide_true, ite_true, read_bind, read_pure, Except.ok.injEq]
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  apply Array.ext
  · change i + xs.length ≤ file.data.size at space
    simp only [Array.size_extract, asFile, List.size_toArray]
    omega
  · intro j left right
    have lt : j < xs.length := by simpa [asFile] using right
    have value := octet_byte h (List.getElem?_eq_getElem lt)
    have ok : i + j < file.size := by omega
    rw [byte, dite_eq_left ok, Except.ok.injEq, UInt8.toNat_inj] at value
    rw [Array.getElem_extract]
    exact value.trans (List.getElem_toArray right).symm

theorem low_pair {file : File} {i x : Nat} (small : x < 65536)
    (h : Feeds .deflate file (8 * i) (low 16 x)) : little file i 2 = .ok x := by
  have pair := Word.split_bits .deflate ⟨16, x⟩
  have done : (Word.mk 16 x).residue .deflate = ⟨0, 0⟩ := by
    simp [Word.residue, Word.part]
    omega
  rw [done, show (Word.mk 0 0).bits .deflate = [] by rfl, List.append_nil] at pair
  have full : (Word.mk 16 x).complete .deflate =
      [(x % 256).toUInt8, ((x / 2 ^ 8) % 256).toUInt8] := by
    simp [Word.complete, Word.part, show 16 / 8 = 2 by decide,
      show List.range 2 = [0, 1] by decide, Nat.shiftRight_eq_div_pow]
  rw [full] at pair
  change octets .deflate _ = low 16 x at pair
  rw [← pair] at h
  have a := octet_byte h (j := 0) (b := (x % 256).toUInt8) rfl
  have b := octet_byte h (j := 1) (b := ((x / 2 ^ 8) % 256).toUInt8) rfl
  simp only [Nat.add_zero, Nat.toUInt8, UInt8.toNat_ofNat', show 2 ^ 8 = 256 by decide] at a b
  simp only [little, a, b, read_bind, read_pure, Except.ok.injEq]
  omega

theorem plain_length (i : Nat) (last : Bool) (data : List UInt8) :
    (plainBlock i last data).length = 3 + align i + 32 + 8 * data.length := by
  simp only [plainBlock, List.length_append, low_length, octets_size]

theorem stored_input {file : File} {i : Nat} {last : Bool} {data : List UInt8}
    (size : data.length ≤ 65535)
    (space : i + (plainBlock i last data).length ≤ 8 * file.size)
    (h : Feeds .deflate file i (plainBlock i last data)) (out : File) :
    Deflate.stored file (i + 3) out =
      .ok (out ++ asFile data, i + (plainBlock i last data).length) := by
  let start := (i + 3 + 7) / 8
  have boundary : i + (3 + align i) = 8 * start := by unfold start align; omega
  rw [plain_length] at space ⊢
  unfold plainBlock at h
  obtain ⟨heading, bytes⟩ := h.append
  obtain ⟨head, complement⟩ := heading.append
  have count := head.append.2
  simp only [List.length_append, low_length] at count complement bytes
  rw [boundary] at count
  rw [show i + (3 + align i + 16) = 8 * (start + 2) by omega] at complement
  rw [show i + (3 + align i + 16 + 16) = 8 * (start + 4) by omega] at bytes
  have length := low_pair (by omega : data.length < 65536) count
  have inverted := low_pair (by omega : 65535 - data.length < 65536) complement
  have contents := octet_part (by omega) bytes
  unfold Deflate.stored
  simp only [← show start = (i + 3 + 7) / 8 by rfl, length, inverted, read_bind, rule,
    Nat.add_sub_of_le size, decide_true, ite_true, contents, read_pure, Except.ok.injEq, Prod.mk.injEq]
  exact ⟨trivial, by omega⟩

end Kotsubu.Spec.Writer
