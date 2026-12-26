import Spec.PngPlaces
import Spec.ReadFacts

/-! # One PNG row across calls to the reader -/

namespace Kotsubu.Spec.Png.Places

open ReadFacts

theorem pull_flat (n : Nat) (parts : Parts) :
    (pull n parts).1 = parts.flatten.take n ∧ (pull n parts).2.flatten = parts.flatten.drop n := by
  induction parts generalizing n with
  | nil => simp [pull]
  | cons b bs ih =>
    rw [pull, List.flatten_cons]
    split
    · next h =>
      rw [List.take_append_of_le_length h, List.drop_append_of_le_length h]
      simp
    · next h =>
      have le := Nat.le_of_not_ge h
      rw [List.take_append, List.take_of_length_le le, List.drop_append, List.drop_eq_nil_of_le le]
      simp [ih]

/-- Suspend a partially filled row until more bytes arrive. A completed
    row never needs to look at the next part, even if that part is empty. -/
theorem pull_more (n : Nat) (earlier later : Parts) :
    let (first, rest) := pull n earlier
    pull n (earlier ++ later) =
      if n ≤ first.length then (first, rest ++ later)
      else
        let (last, after) := pull (n - first.length) later
        (first ++ last, after) := by
  induction earlier generalizing n with
  | nil =>
    cases n with
    | zero => cases later <;> simp [pull]
    | succ => simp [pull]
  | cons b bs ih =>
    by_cases h : n ≤ b.length
    · simp [pull, h, Nat.min_eq_left h]
    · simp only [List.cons_append, pull, h, ite_false, List.length_append]
      have ih' := ih (n - b.length)
      dsimp at ih'
      rw [ih']
      have same : n - b.length ≤ (pull (n - b.length) bs).1.length ↔
          n ≤ b.length + (pull (n - b.length) bs).1.length := by omega
      by_cases done : n - b.length ≤ (pull (n - b.length) bs).1.length
      · simp [done, same.mp done]
      · simp [done, mt same.mpr done, List.append_assoc, Nat.sub_sub]

/-- Only the prefix through the requested bytes is needed. -/
theorem pull_prefix {n : Nat} {parts : Parts} {bytes : List UInt8}
    (before : parts.flatten <+: bytes) (enough : n ≤ parts.flatten.length) :
    (pull n parts).1 = bytes.take n ∧ (pull n parts).2.flatten <+: bytes.drop n := by
  obtain ⟨tail, rfl⟩ := before
  rw [List.take_append_of_le_length enough, List.drop_append_of_le_length enough,
    (pull_flat n parts).1, (pull_flat n parts).2]
  exact ⟨rfl, tail, rfl⟩

theorem filtered {data : File} {i : Nat} (bytes : Nat) (here : i < data.size) :
    (data.data.toList.drop i).take (1 + bytes) =
      data.get! i :: (data.extract (i + 1) (i + 1 + bytes)).data.toList := by
  have hi : i < data.data.toList.length := by simpa using here
  rw [List.drop_eq_getElem_cons hi, Nat.add_comm 1, List.take_succ_cons, get_at here]
  simp [ByteArray.data_extract, Array.toList_extract, List.extract]
  rfl

theorem decode_rows {data : File} {bytes step n i : Nat} {above : ByteArray} {found : List ByteArray}
    (ok : rows data bytes step n i above = .ok found)
    {parts : Parts} (before : parts.flatten <+: data.data.toList.drop i)
    (enough : n * (1 + bytes) ≤ parts.flatten.length) :
    ∃ rest, decode (1 + bytes) step n above parts = some (found, rest) ∧
      rest.flatten = parts.flatten.drop (n * (1 + bytes)) := by
  induction n generalizing i above found parts with
  | zero =>
    simp only [rows, pure_ok] at ok
    exact ⟨parts, by simp [decode, ← ok], by simp⟩
  | succ n ih =>
    rw [rows, byte_ok] at ok
    obtain ⟨here, ok⟩ := ok
    rw [rule_ok] at ok
    obtain ⟨_, ok⟩ := ok
    rw [part_ok] at ok
    obtain ⟨_, ok⟩ := ok
    obtain ⟨more, parsed, result⟩ := bind_ok.mp ok
    cases pure_ok.mp result
    rw [Nat.succ_mul] at enough
    have size : 1 + bytes ≤ parts.flatten.length := by omega
    obtain ⟨chunk, rest⟩ := pull_prefix before size
    rw [filtered bytes here] at chunk
    rw [List.drop_drop, ← Nat.add_assoc] at rest
    have length : (pull (1 + bytes) parts).1.length = 1 + bytes := by
      rw [(pull_flat _ _).1, List.length_take, Nat.min_eq_left size]
    rw [chunk] at length
    obtain ⟨after, done, used⟩ := ih parsed rest (by rw [(pull_flat _ _).2, List.length_drop]; omega)
    refine ⟨after, ?_, ?_⟩
    · simp only [decode, chunk, length, guard, ite_true, pure_bind, Array.toArray_toList, done]
      rfl
    · rw [used, (pull_flat _ _).2, List.drop_drop, Nat.succ_mul, Nat.add_comm (1 + bytes)]

end Kotsubu.Spec.Png.Places
