import Spec.WriterCopies

/-! # Why a match copies the intended input

A fresh byte of a copy can come from an earlier byte of the same copy.
The invariant is the whole prefix of the original input, including any
blocks written before this one. -/

namespace Kotsubu.Spec.Writer

def earlier (input : List UInt8) (pos : Nat) : File := asFile (input.take pos)

theorem earlier_size {input : List UInt8} {pos : Nat} (h : pos ≤ input.length) :
    (earlier input pos).size = pos := by
  rw [earlier, asFile_size, List.length_take_of_le h]

theorem earlier_push {input : List UInt8} {pos : Nat} {b : UInt8} (h : input[pos]? = some b) :
    (earlier input pos).push b = earlier input (pos + 1) := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.mp h
  rw [earlier, earlier, List.take_succ_eq_append_getElem lt]
  apply ByteArray.ext
  rw [ByteArray.data_push]
  simp [asFile]

theorem earlier_more (input : List UInt8) (pos n : Nat) :
    earlier input pos ++ asFile ((input.drop pos).take n) = earlier input (pos + n) := by
  apply ByteArray.ext
  simp [earlier, asFile, ByteArray.data_append, List.take_add]

private theorem earlier_get {input : List UInt8} {pos i : Nat}
    (h : pos ≤ input.length) (before : i < pos) :
    input[i]? = some ((earlier input pos).get! i) := by
  have inside : i < (input.take pos).toArray.size := by
    rw [List.size_toArray, List.length_take_of_le h]
    exact before
  change input[i]? = some ((input.take pos).toArray[i]!)
  rw [getElem!_pos (input.take pos).toArray i inside, List.getElem_toArray, List.getElem_take,
    List.getElem?_eq_getElem (by omega)]

private theorem copy_equal (input : List UInt8) (pos distance n : Nat)
    (back : 0 < distance) (enough : distance ≤ pos) (endAt : pos + n ≤ input.length)
    (same : ∀ j < n, input[pos + j]? = input[pos + j - distance]?) :
    Deflate.copy (earlier input pos) distance n = earlier input (pos + n) := by
  induction n generalizing pos with
  | zero => rfl
  | succ n ih =>
    have known : pos ≤ input.length := by omega
    have source := same 0 (by omega)
    rw [Nat.add_zero, earlier_get known (by omega : pos - distance < pos)] at source
    rw [Deflate.copy, earlier_size known, earlier_push source, ih _ (by omega) (by omega) ?_,
      show pos + 1 + n = pos + (n + 1) by omega]
    intro j hj
    rw [Nat.add_assoc, Nat.add_comm 1]
    exact same _ (by omega)

theorem copy_input {input : List UInt8} {pos distance n : Nat}
    (h : matchesInput input pos distance n) :
    distance ≤ (earlier input pos).size ∧ distance ≤ 32768 ∧ pos + n ≤ input.length ∧
    Deflate.copy (earlier input pos) distance n = earlier input (pos + n) := by
  simp only [matchesInput, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨p, d⟩, window⟩, stop⟩, bytes⟩ := h
  exact ⟨by rw [earlier_size (by omega)]; exact d, window, stop, copy_equal _ _ _ _ p d stop bytes⟩

theorem read_error {α β : Type} (e : Fault) (k : α → Read β) :
    ((Except.error e : Read α) >>= k) = .error e := rfl

private theorem symbol_farther {file : File} {cs : Deflate.Codes} {i v s j : Nat}
    (h : Deflate.symbol file cs i v = .ok (s, j)) : i < j := by
  induction cs generalizing i v with
  | nil => contradiction
  | cons a cs ih =>
    obtain ⟨first, symbols⟩ := a
    cases got : lowBit file i with
    | error e => simp [Deflate.symbol, got, read_error] at h
    | ok bit =>
      simp only [Deflate.symbol, got, read_bind] at h
      split at h
      · simp only [read_pure, Except.ok.injEq, Prod.mk.injEq] at h
        omega
      · have := ih h
        omega

/-- A single step of read, in the terms used by Deflate.compressed. -/
theorem coded_step {tables : Array Alphabet} {a : Alphabet} {file : File} {ts : List Token}
    {k s i stop : Nat} {x : Word} (here : tables[k]? = some a) (format : a.kind.format = .deflate)
    (h : read .deflate tables file i (.coded k :: ts.map Token.step) =
      .ok (⟨some (k, s), x⟩ :: ts, stop)) :
    ∃ j, Deflate.symbol file (Deflate.codes (listed a.size a.table)) i = .ok (s, j) ∧
      i < j ∧ lowBits file j x.size = .ok x.value ∧
      read .deflate tables file (j + x.size) (ts.map Token.step) = .ok (ts, stop) := by
  simp only [read, here, Alphabet.read, format] at h
  cases sym : Deflate.symbol file (Deflate.codes (listed a.size a.table)) i with
  | error e => simp [sym, read_error] at h
  | ok pair =>
    obtain ⟨v, j⟩ := pair
    have later := symbol_farther sym
    simp only [sym, read_bind, read_pure, reduceCtorEq, ite_false] at h
    cases word : lowBits file j (a.more v) with
    | error e => simp [word, read_error] at h
    | ok y =>
      simp only [word, read_bind] at h
      cases rest : read .deflate tables file (j + a.more v) (ts.map Token.step) with
      | error e => simp [rest, read_error] at h
      | ok tail =>
        obtain ⟨us, endAt⟩ := tail
        simp [rest, read_bind] at h
        obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
        exact ⟨j, rfl, later, word, rest⟩

theorem read_amount {table : Array (Nat × Nat)} {x : Word} {symbol base i : Nat} {file : File}
    (has : amount table symbol x = some base) (extra : lowBits file i x.size = .ok x.value) :
    Deflate.value file table symbol i = .ok (base, i + x.size) := by
  cases row : table[symbol]? with
  | none => simp [amount, row] at has
  | some pair =>
    obtain ⟨n, b⟩ := pair
    simp [amount, row] at has
    obtain ⟨⟨rfl, _⟩, rfl⟩ := has
    simp only [Deflate.value, row, extra, read_bind, read_pure]

end Kotsubu.Spec.Writer
