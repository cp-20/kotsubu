import Spec.JpegRefine

/-! # Refinement tokens that carry correction bits

A new coefficient uses the run and size one as its Huffman
symbol. Its sign comes first, then up to thirteen corrections.
An end with corrections has symbol zero, with no sign or other
field in front of the correction bits. -/

namespace Kotsubu.Spec.Jpeg.RefineWords
open Writer Coefficient

def digit (positive : Bool) : Word := ⟨1, positive.toNat⟩

def token (k symbol : Nat) (w : Word) : HeaderNames.Input :=
  ⟨k, ⟨2, symbol, w.size⟩, w.value⟩

def sign (z : Nat) (positive : Bool) (w : Word) :=
  token (Kinds.token 0 z (1 + w.size)) (16 * z + 1) ((digit positive).join .jpeg w)

def last (w : Word) := token (256 + w.size) 0 w

theorem single (positive : Bool) : (digit positive).Clean ∧ (digit positive).bits .jpeg = [positive] := by
  unfold Word.Clean
  cases positive <;> decide

theorem signFits {z : Nat} {w : Word} (small : z < 16) (clean : w.Clean) (room : w.size ≤ 13)
    (positive : Bool) : Events.fits 2 [sign z positive w] := by
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact ⟨Word.join_clean .jpeg (single positive).1 clean, ⟨w.size, .sign small room⟩, by omega⟩

theorem lastFits {w : Word} (clean : w.Clean) (room : w.size ≤ 13) :
    Events.fits 2 [last w] := by
  intro t ht
  obtain rfl := List.mem_singleton.mp ht
  exact ⟨clean, ⟨w.size, .last room⟩, by omega⟩

theorem signed (z : Nat) (positive : Bool) {w : Word} (clean : w.Clean) :
    TokenBuffer.value 2 (sign z positive w) =
      ((16 * z + (w.size + 1)) <<< 23) + (positive.toNat <<< w.size) + w.value := by
  have mixed : ((digit positive).join .jpeg w).value = (positive.toNat <<< w.size) + w.value := by
    exact (Nat.shiftLeft_add_eq_or_of_lt clean positive.toNat).symm
  simp [TokenBuffer.value, sign, token, Kinds.token, mixed, Passes.shift, Nat.shiftLeft_eq,
    Nat.add_assoc, Nat.add_comm]

theorem ended (w : Word) :
    TokenBuffer.value 2 (last w) = ((w.size + 256) <<< 23) + w.value := by
  simp [TokenBuffer.value, last, token, Passes.shift, Nat.shiftLeft_eq, Nat.add_comm]

theorem field {s : HeaderNames.Scan} {k symbol : Nat} {w : Word} {file i tail}
    (known : Decoded.Prepared s (token k symbol w))
    (feed : Feeds .jpeg file i (s.stream [token k symbol w] ++ tail)) :
    ∃ j, (book s 2).decode file i = .ok (symbol, j) ∧ Feeds .jpeg file j (w.bits .jpeg ++ tail) ∧
      j + w.size = i + (s.stream [token k symbol w]).length := by
  obtain ⟨a, pre, here, _, read, emitted⟩ := PrefixField.coded known (show 2 < 4 by decide)
  change s.tables[PrefixField.selected s 2]? = some a at here
  change (s.packed (token k symbol w)).bits .jpeg = pre ++ w.bits .jpeg at emitted
  have bits : s.stream [token k symbol w] = pre ++ w.bits .jpeg := by simp [HeaderNames.Scan.stream, emitted]
  rw [bits, List.append_assoc] at feed
  obtain ⟨code, after⟩ := feed.append
  exact ⟨i + pre.length, by simpa [book, here, token] using read file i code, after,
    by simp [bits, Word.bits, Nat.add_assoc]⟩

theorem signRead {s : HeaderNames.Scan} {z : Nat} {positive : Bool} {w : Word} {file i tail}
    (clean : w.Clean) (known : Decoded.Prepared s (sign z positive w))
    (feed : Feeds .jpeg file i (s.stream [sign z positive w] ++ tail)) :
    ∃ j, (book s 2).decode file i = .ok (16 * z + 1, j) ∧
      highBits file j 1 = .ok positive.toNat ∧ Feeds .jpeg file (j + 1) (w.bits .jpeg ++ tail) ∧
      j + 1 + w.size = i + (s.stream [sign z positive w]).length := by
  unfold sign at known feed ⊢
  obtain ⟨j, got, rest, stop⟩ := field known feed
  rw [Word.join_bits .jpeg (single positive).1 clean, List.append_assoc] at rest
  obtain ⟨one, more⟩ := rest.append
  have bit : highBits file j 1 = .ok positive.toNat := read_word (single positive).1 one
  rw [(single positive).2] at more
  exact ⟨j, got, bit, more, by rw [Nat.add_assoc]; exact stop⟩

theorem lastRead {s : HeaderNames.Scan} {scan : Scan} {w : Word} {file c tail}
    (known : Decoded.Prepared s (last w))
    (feed : Feeds .jpeg file (Cursor.bit c) (s.stream [last w] ++ tail)) :
    ∃ j, scan.laterAc (book s 2) file c = .ok { c with bit := j, ends := 1 } ∧
      Feeds .jpeg file j (w.bits .jpeg ++ tail) ∧ j + w.size = c.bit + (s.stream [last w]).length := by
  unfold last at known feed ⊢
  obtain ⟨j, got, rest, stop⟩ := field known feed
  refine ⟨j, ?_, rest, stop⟩
  simp [Scan.laterAc, got, read_bind, Scan.endOfBand, rule, highBits, read_pure]

/-- info: 'Kotsubu.Spec.Jpeg.RefineWords.single' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms single

/-- info: 'Kotsubu.Spec.Jpeg.RefineWords.signFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms signFits

/-- info: 'Kotsubu.Spec.Jpeg.RefineWords.lastFits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lastFits

/-- info: 'Kotsubu.Spec.Jpeg.RefineWords.signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms signed

/-- info: 'Kotsubu.Spec.Jpeg.RefineWords.ended' depends on axioms: [propext] -/
#guard_msgs in #print axioms ended

/-- info: 'Kotsubu.Spec.Jpeg.RefineWords.field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms field

/-- info: 'Kotsubu.Spec.Jpeg.RefineWords.signRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms signRead

/-- info: 'Kotsubu.Spec.Jpeg.RefineWords.lastRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lastRead

end Kotsubu.Spec.Jpeg.RefineWords
