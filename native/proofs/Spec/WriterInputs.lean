import Spec.WriterNumbering
import Spec.WriterCopies

/-! # The actual inputs to the numberers and to write_sequences

The memory proofs also cover malformed arguments. For the functional
claim a safe call alone does not suffice. Check the counts, symbols and
lengths before numbering, and the entire list of runs before writing it.
These checks use the arrays of the caller, not a log of values chosen by
a loop. See webp_lengths and block_runs in the proof builds. -/

namespace Kotsubu.Spec.Writer

/-- Parallel arrays returned to the caller of make_lengths. Only the
    first limit + 1 counts are initialized, including the zero at 0. -/
structure LengthInput where
  kind : Kind
  size : Nat
  n : Nat
  symbols : List Nat
  lengths : List Nat
  counts : Array Nat

def LengthInput.table (a : LengthInput) : Table := a.symbols.zip a.lengths

def LengthInput.ready (a : LengthInput) : Bool :=
  (a.kind = .webp ∨ a.kind = .webpLengths) && 2 ≤ a.n &&
    a.size ≤ (if a.kind = .webpLengths then 19 else 1304) &&
    a.symbols.length = a.n && a.lengths.length = a.n && valid a.kind a.size a.table &&
    (List.range (a.kind.limit + 1)).all fun i => a.counts[i]? = some (a.lengths.count i)

theorem LengthInput.histogram {a : LengthInput} (ok : a.ready) {i : Nat} (inside : i ≤ a.kind.limit) :
    a.counts[i]? = some ((a.table.map Prod.snd).count i) := by
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  have length : a.symbols.length = a.lengths.length := by obtain ⟨⟨⟨⟨_, h⟩, k⟩, _⟩, _⟩ := ok; omega
  simpa [table, List.map_snd_zip, length] using ok.2 i (List.mem_range.mpr (by omega))

/-- The witness is part of the result, not the definition of what was
    expected. None denotes seen = 0. A named slot must have been visited
    and contain the number calculated from the original table. -/
def recorded (k : Kind) (size : Nat) (table : Table) (witness : Nat → Option Nat)
    (output : Nat → Nat) : Bool :=
  valid k size table && table.all fun (s, _) =>
    let expected := observe k s (visits k table)
    expected.isSome && witness s = expected && some (output s) = expected

def LengthInput.numbered (a : LengthInput) (witness : Nat → Option Nat) (output : Nat → Nat) : Bool :=
  a.ready && recorded a.kind a.size a.table witness output

theorem recorded_lookup {k size table witness output s word}
    (ok : recorded k size table witness output) (has : (number k.format table).lookup s = some word) :
    witness s = some (stored k word) ∧ output s = stored k word := by
  obtain ⟨v, slots⟩ := Bool.and_eq_true _ _ |>.mp ok
  have member : s ∈ (number k.format table).map Prod.fst :=
    List.mem_map.mpr ⟨(s, word), mem_of_lookup has, rfl⟩
  rw [number_names] at member
  obtain ⟨⟨_, n⟩, named, rfl⟩ := List.mem_map.mp member
  have slot := List.all_eq_true.mp slots (_, n) named
  simpa [observed_code v, has] using slot

/-- The form of a Sequence in deflate-blocks.h. length counts bytes
    beyond three. The distance argument is a symbol, not a byte count. -/
structure Sequence where
  literals : Nat
  length : UInt8
  distance : UInt8
  more : UInt32 := 0
  deriving DecidableEq, Repr

structure RunInput where
  literals : List UInt8
  literalCount : Nat
  list : List Sequence
  count : Nat
  run : Nat

def RunInput.ready (b : RunInput) : Bool :=
  b.literals.length = b.literalCount && b.literalCount ≤ 65535 && b.list.length = b.count &&
    b.count ≤ 8192 + 256 && (b.list.map Sequence.literals).sum + b.run = b.literalCount &&
    b.list.all fun s => s.distance.toNat < 30

theorem RunInput.exact {b : RunInput} (ok : b.ready) :
    (b.list.map Sequence.literals).sum + b.run = b.literalCount ∧
    ∀ s ∈ b.list, s.distance.toNat < 30 := by
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at ok
  exact ⟨ok.1.2, ok.2⟩

/-- length_symbol and distance_bits, keeping the high extra bits of the
    distance in their original positions until they are needed. -/
def Sequence.codes (s : Sequence) : List Token :=
  let x := s.length.toNat
  let extra := if x = 255 then 0 else Nat.log2 x - 2
  let l := if x = 255 then 285 else 257 + 4 * extra + x / 2 ^ extra
  let d := s.distance.toNat
  let bits := d / 2 - 1
  [⟨some (0, l), ⟨extra, x % 2 ^ extra⟩⟩, ⟨some (1, d), ⟨bits, s.more.toNat / 2 ^ (32 - bits)⟩⟩]

private def runLiterals (bytes : List UInt8) : List Token :=
  bytes.map fun x => { code := some (0, x.toNat) }

private def sequences (bytes : List UInt8) : List Sequence → List Token
  | [] => runLiterals bytes ++ [{ code := some (0, 256) }]
  | s :: more => runLiterals (bytes.take s.literals) ++ s.codes ++ sequences (bytes.drop s.literals) more

/-- An invalid input cannot be described by the truncated runs in a
    memory-safe execution. Unused low bits of more must also be clear. -/
def RunInput.tokens (b : RunInput) : Option (List Token) :=
  if b.ready && b.list.all (fun s => s.more.toNat % 2 ^ (32 - (s.distance.toNat / 2 - 1)) = 0) then
    some (sequences b.literals b.list)
  else none

end Kotsubu.Spec.Writer
