import Spec.WriterTokens
import Spec.WriterBits

/-! # Packing, filling and escaping a stream of bits -/

namespace Kotsubu.Spec.Writer

theorem read_bind {α β : Type} (a : α) (f : α → Read β) :
    ((Except.ok a : Read α) >>= f) = f a := rfl

theorem read_pure {α : Type} (a : α) : (pure a : Read α) = .ok a := rfl

def bit (f : Format) (file : File) (i : Nat) : Read Nat :=
  if f = .jpeg then highBit file i else lowBit file i

/-- Starting at i, the file supplies all of these bits. Nothing is
    assumed about any bit before or after them. -/
def Feeds (f : Format) (file : File) (i : Nat) (bits : List Bool) : Prop :=
  ∀ j b, bits[j]? = some b → bit f file (i + j) = .ok b.toNat

theorem Feeds.cons {f file i b bs} (h : Feeds f file i (b :: bs)) :
    bit f file i = .ok b.toNat ∧ Feeds f file (i + 1) bs := by
  refine ⟨h 0 b rfl, ?_⟩
  intro j a ha
  rw [show i + 1 + j = i + (j + 1) by omega]
  exact h (j + 1) a ha

theorem Feeds.append {f file i xs ys} (h : Feeds f file i (xs ++ ys)) :
    Feeds f file i xs ∧ Feeds f file (i + xs.length) ys := by
  constructor
  · intro j b hb
    exact h j b ((List.getElem?_append_left (List.getElem?_eq_some_iff.mp hb).choose).trans hb)
  · intro j b hb
    rw [Nat.add_assoc]
    apply h
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact hb

theorem gather_lt (n : Nat) (b : Nat → Bool) : gather n b < 2 ^ n := by
  induction n generalizing b with
  | zero => simp [gather]
  | succ n ih =>
    rw [gather, Nat.pow_succ]
    have := ih (fun j => b (j + 1))
    cases b 0 <;> simp <;> omega

theorem gather_at {n i : Nat} (h : i < n) (b : Nat → Bool) :
    gather n b / 2 ^ i % 2 = (b i).toNat := by
  induction n generalizing b i with
  | zero => omega
  | succ n ih =>
    rw [gather]
    cases i with
    | zero => cases b 0 <;> simp <;> omega
    | succ i =>
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ i), ← Nat.div_div_eq_div_mul]
      have head (x : Nat) : ((b 0).toNat + 2 * x) / 2 = x := by
        cases b 0 <;> simp <;> omega
      rw [head]
      exact ih (by omega : i < n) (fun j => b (j + 1))

def asFile (l : List UInt8) : File := ⟨l.toArray⟩

@[simp] theorem asFile_size (l : List UInt8) : (asFile l).size = l.length :=
  List.size_toArray

theorem byte_list {i : Nat} {l : List UInt8} {b : UInt8} (h : l[i]? = some b) :
    byte (asFile l) i = .ok b.toNat := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  have H : i < (asFile l).size := by simpa using hi
  rw [byte, dite_eq_left H]
  exact congrArg (fun b : UInt8 => Except.ok b.toNat) (List.getElem_toArray H)

theorem packed_byte (f : Format) (bits : List Bool) (i : Nat) (hi : i < (bits.length + 7) / 8) :
    byte (asFile (packedBytes f bits)) i =
      .ok (gather 8 fun j => bits[8 * i + place f j]?.getD (f == .jpeg)) := by
  let raw := gather 8 (fun j => bits[8 * i + place f j]?.getD (f == .jpeg))
  have h : (packedBytes f bits)[i]? = some raw.toUInt8 := by
    rw [packedBytes, List.getElem?_map, List.getElem?_range hi]
    rfl
  rw [byte_list h, Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (gather_lt ..)]

theorem packed_bit (f : Format) (bits : List Bool) (i : Nat)
    (hi : i / 8 < (bits.length + 7) / 8) :
    bit f (asFile (packedBytes f bits)) i = .ok (bits[i]?.getD (f == .jpeg)).toNat := by
  have small : place f (i % 8) < 8 := by unfold place; split <;> omega
  have pos : 8 * (i / 8) + place f (place f (i % 8)) = i := by
    unfold place
    split <;> omega
  have value := gather_at small (fun j => bits[8 * (i / 8) + place f j]?.getD (f == .jpeg))
  rw [pos] at value
  have readAt (file : File) : bit f file i =
      (do return (← byte file (i / 8)) / 2 ^ place f (i % 8) % 2) := by
    unfold bit place
    split <;> rfl
  rw [readAt, packed_byte f bits _ hi, read_bind, read_pure, value]

theorem packed_feeds (f : Format) (bits : List Bool) : Feeds f (asFile (packedBytes f bits)) 0 bits := by
  intro j b hb
  have bound := (List.getElem?_eq_some_iff.mp hb).choose
  rw [Nat.zero_add, packed_bit f bits j (by omega), hb]
  rfl

private theorem after (pre : List UInt8) (b : UInt8) (post : List UInt8) :
    byte (asFile (pre ++ b :: post)) pre.length = .ok b.toNat := by
  apply byte_list
  rw [List.getElem?_append_right (by omega), Nat.sub_self]
  rfl

private theorem after_next (pre : List UInt8) (b c : UInt8) (post : List UInt8) :
    byte (asFile (pre ++ b :: c :: post)) (pre.length + 1) = .ok c.toNat := by
  apply byte_list
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  rfl

private theorem asFile_push (done : List UInt8) (b : UInt8) :
    (asFile done).push b = asFile (done ++ [b]) := by
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [ByteArray.data_push]
  simp [asFile]

private theorem escape_cons (b : UInt8) (bs : List UInt8) :
    escape (b :: bs) = if b = 255 then 255 :: 0 :: escape bs else b :: escape bs := by
  unfold escape
  rw [List.flatMap_cons]
  split <;> rfl

private theorem escape_enough (bs : List UInt8) : bs.length ≤ (escape bs).length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    rw [escape_cons]
    split <;> simp only [List.length_cons] <;> omega

/-- Entropy decoding stops at the first byte of EOI, even after a last
    byte of all ones. The input and output prefixes can be arbitrary. -/
private theorem escape_decode (bs pre done : List UInt8) (fuel : Nat) (enough : bs.length ≤ fuel) :
    Jpeg.entropyCoded (asFile (pre ++ (escape bs ++ [255, 217]))) pre.length (asFile done)
      (fuel + 1) = .ok (asFile (done ++ bs), pre.length + (escape bs).length) := by
  induction bs generalizing pre done fuel with
  | nil =>
    rw [Jpeg.entropyCoded, show escape [] = [] by rfl, List.nil_append, after, read_bind,
      List.append_nil]
    simp only [show (255 : UInt8).toNat = 255 by rfl, ne_eq, not_true_eq_false, ite_false,
      after_next, read_bind]
    rfl
  | cons b bs ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have tail : bs.length ≤ fuel := by simp at enough; exact enough
      rw [Jpeg.entropyCoded, escape_cons]
      by_cases ff : b = 255
      · subst b
        have step := ih (pre ++ [255, 0]) (done ++ [255]) fuel tail
        simp only [List.append_assoc, List.length_append, List.cons_append, List.nil_append,
          show ([255, 0] : List UInt8).length = 2 by rfl, Nat.add_assoc] at step
        simp only [ite_true, List.cons_append, after, read_bind, show (255 : UInt8).toNat = 255 by rfl,
          ne_eq, not_true_eq_false, ite_false, after_next, show (0 : UInt8).toNat = 0 by rfl,
          asFile_push, List.length_cons]
        rw [show (escape bs).length + 1 + 1 = 2 + (escape bs).length by omega]
        exact step
      · have ne : b.toNat ≠ 255 := fun h => ff (UInt8.toNat_inj.mp h)
        have step := ih (pre ++ [b]) (done ++ [b]) fuel tail
        simp only [List.append_assoc, List.length_append, List.cons_append, List.nil_append,
          show [b].length = 1 by rfl, Nat.add_assoc] at step
        simp only [ff, ite_false, List.cons_append, after, read_bind, ite_eq_left ne,
          Nat.toUInt8, UInt8.ofNat_toNat, asFile_push, List.length_cons]
        rw [Nat.add_comm (escape bs).length]
        exact step

theorem unpack_pack (f : Format) (bits : List Bool) :
    unpack f (pack f bits) = .ok (asFile (packedBytes f bits)) := by
  by_cases h : f = .jpeg
  · subst f
    let bs := packedBytes .jpeg bits
    have input : pack .jpeg bits ++ ⟨#[255, 217]⟩ = asFile (escape bs ++ [255, 217]) := by
      apply ByteArray.ext
      rw [ByteArray.data_append]
      simp [pack, asFile, bs]
    have size : (pack .jpeg bits).size = (escape bs).length := asFile_size _
    have decoded := escape_decode bs [] [] _ (escape_enough bs)
    simp only [List.nil_append, List.length_nil, Nat.zero_add] at decoded
    simp only [unpack, ne_eq, not_true_eq_false, ite_false, input, size,
      show ByteArray.empty = asFile [] by rfl, decoded, read_bind]
    simp [rule, read_bind, read_pure, bs]
  · simp [unpack, h, read_pure, pack, asFile]

end Kotsubu.Spec.Writer
