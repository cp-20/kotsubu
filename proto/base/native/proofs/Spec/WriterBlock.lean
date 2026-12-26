import Spec.WriterCompressed
import Spec.WriterStored

/-! # The bytes supplied by a single block

For a coded block only the actual header and the written bits are given.
For a stored block the raw bytes are checked against the source. The
decoder starts with exactly the earlier input in both cases. -/

namespace Kotsubu.Spec.Writer

theorem after_rule {α : Type} {x : α} {text : String} {test : Bool} {rest : Read α} :
    ((rule text test >>= fun _ => rest) = .ok x) ↔ test ∧ rest = .ok x := by
  cases test <;> simp [rule, read_error, read_bind]

private theorem payload_ok {tables : Array Alphabet} {ts : List Token} {bs : List Bool}
    (h : payload .deflate tables ts = .ok bs) :
    (tables.all fun a => a.kind.format = .deflate && valid a.kind a.size a.table) ∧
    ts.all (·.fits tables) ∧ write .deflate tables ts = some bs := by
  simp only [payload, after_rule] at h
  obtain ⟨valid, fits, wrote⟩ := h
  refine ⟨valid, fits, ?_⟩
  cases got : write .deflate tables ts with
  | none => rw [got] at wrote; contradiction
  | some ys => simpa [got, read_pure] using wrote

theorem payload_read {tables : Array Alphabet} {ts : List Token} {bs : List Bool} {file : File} {i : Nat}
    (h : payload .deflate tables ts = .ok bs) (feed : Feeds .deflate file i bs) :
    read .deflate tables file i (ts.map Token.step) = .ok (ts, i + bs.length) := by
  obtain ⟨valid, fits, wrote⟩ := payload_ok h
  obtain ⟨xs, done, reading⟩ := write_read valid fits
  rw [wrote] at done
  cases done
  exact reading _ _ feed

private theorem coded_header {file : File} {i : Nat} {l d : Table} {head : List Bool} {ts : List Token}
    (h : (Block.coded head l d ts).header file i = .ok ()) (out : File) :
    Deflate.block file deflateLimits i out =
      Deflate.compressed file 32768 (literalCodes l) (distanceCodes d) (8 * file.size) (i + head.length) out := by
  cases kind : lowBits file (i + 1) 2 with
  | error e => simp [Block.header, kind, read_error] at h
  | ok k =>
    simp only [Block.header, kind, read_bind] at h
    rw [Deflate.block, kind, read_bind]
    match k with
    | 0 | _ + 3 => contradiction
    | 1 =>
      simp only [read_pure, read_bind, after_rule, decide_eq_true_eq] at h
      rw [h.1]
      change Deflate.compressed _ _ (Deflate.codes Deflate.fixedLiterals)
        (Deflate.codes Deflate.fixedDistances) _ _ _ = _
      rw [h.2.1, h.2.2.1]
      rfl
    | 2 =>
      cases row : Deflate.codesInBlock file deflateLimits (i + 3) with
      | error e => simp [row, read_error] at h
      | ok result =>
        obtain ⟨⟨lc, dc⟩, start⟩ := result
        simp only [row, read_bind, after_rule, decide_eq_true_eq] at h
        simp only [read_bind, h.1, h.2.1, h.2.2.1]
        rfl

theorem coded_input {input : List UInt8} {file : File} {i pos next : Nat} {l d : Table}
    {head bits : List Bool} {ts : List Token}
    (source : copies input pos ts = some next)
    (written : (Block.coded head l d ts).bits = .ok bits)
    (header : (Block.coded head l d ts).header file i = .ok ())
    (feed : Feeds .deflate file i bits)
    (room : i + bits.length ≤ 8 * file.size) :
    0 < bits.length ∧ Deflate.block file deflateLimits i (earlier input pos) =
      .ok (earlier input next, i + bits.length) := by
  rw [Block.bits] at written
  cases p : payload .deflate (deflateTables l d) ts with
  | error e => rw [p, read_error] at written; contradiction
  | ok body =>
    rw [p, read_bind, read_pure, Except.ok.injEq] at written
    subst bits
    have reading := payload_read p feed.append.2
    obtain ⟨lt, decode⟩ := compressed_input reading source
    rw [List.length_append] at room ⊢
    rw [coded_header header, ← Nat.add_assoc]
    exact ⟨by omega, decode _ (by omega)⟩

end Kotsubu.Spec.Writer
