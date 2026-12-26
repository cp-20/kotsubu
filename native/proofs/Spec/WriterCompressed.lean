import Spec.WriterMatch

/-! # From codes in a deflate block to bytes of the original input -/

namespace Kotsubu.Spec.Writer

def literalCodes (l : Table) := Deflate.codes (listed 288 l)
def distanceCodes (d : Table) := Deflate.codes (listed 32 d)

private theorem first_literal {l d : Table} {file : File} {ts : List Token}
    {s i stop : Nat} {x : Word} (readAll : read .deflate (deflateTables l d) file i
      ((⟨some (0, s), x⟩ :: ts).map Token.step) = .ok (⟨some (0, s), x⟩ :: ts, stop)) :
    ∃ j, Deflate.symbol file (literalCodes l) i = .ok (s, j) ∧ i < j ∧
      lowBits file j x.size = .ok x.value ∧ read .deflate (deflateTables l d) file (j + x.size)
        (ts.map Token.step) = .ok (ts, stop) :=
  coded_step (a := ⟨.deflate, 288, l, Block.literalBits⟩) (k := 0) (tables := deflateTables l d) rfl rfl readAll

private theorem first_distance {l d : Table} {file : File} {ts : List Token}
    {s i stop : Nat} {x : Word} (readAll : read .deflate (deflateTables l d) file i
      ((⟨some (1, s), x⟩ :: ts).map Token.step) = .ok (⟨some (1, s), x⟩ :: ts, stop)) :
    ∃ j, Deflate.symbol file (distanceCodes d) i = .ok (s, j) ∧ i < j ∧
      lowBits file j x.size = .ok x.value ∧ read .deflate (deflateTables l d) file (j + x.size)
        (ts.map Token.step) = .ok (ts, stop) :=
  coded_step (a := ⟨.deflate, 32, d, Block.distanceBits⟩) (k := 1) (tables := deflateTables l d) rfl rfl readAll

/-- A decoded token sequence has exactly the bytes of the source range.
    A compressed block needs no more steps than bits. -/
theorem compressed_input {input : List UInt8} {file : File} {l d : Table}
    {i stop pos next : Nat} {ts : List Token}
    (readAll : read .deflate (deflateTables l d) file i (ts.map Token.step) = .ok (ts, stop))
    (source : copies input pos ts = some next) :
    i < stop ∧ ∀ fuel, stop ≤ i + fuel →
      Deflate.compressed file 32768 (literalCodes l) (distanceCodes d) fuel i (earlier input pos)
        = .ok (earlier input next, stop) := by
  obtain ⟨n, enough⟩ : ∃ n, ts.length ≤ n := ⟨_, Nat.le_refl _⟩
  induction n generalizing i pos ts with
  | zero =>
    have : ts = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    subst ts
    contradiction
  | succ n ih =>
    cases ts with
    | nil => contradiction
    | cons t ts =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at enough
      obtain ⟨code, x⟩ := t
      match code with
      | none => contradiction
      | some (k + 1, _) => contradiction
      | some (0, s) =>
        obtain ⟨j, first, step, extra, rest⟩ := first_literal readAll
        rw [copies] at source
        by_cases literal : s < 256
        · simp only [literal, ite_true, Option.ite_none_right_eq_some] at source
          obtain ⟨⟨rfl, byte⟩, tail⟩ := source
          obtain ⟨later, decode⟩ := ih rest tail enough
          refine ⟨by omega, ?_⟩
          intro fuel bound
          cases fuel with
          | zero => omega
          | succ fuel =>
            simp only [Deflate.compressed, first, read_bind, literal, ite_true]
            exact (earlier_push byte) ▸ decode fuel (by omega)
        by_cases endCode : s = 256
        · simp only [ite_eq_right literal, ite_eq_left endCode, Option.ite_none_right_eq_some,
            Option.some.injEq] at source
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := source
          have eq : j = stop := (Prod.mk.inj (Except.ok.inj rest)).2
          subst j
          refine ⟨step, ?_⟩
          intro fuel bound
          cases fuel with
          | zero => omega
          | succ fuel =>
            simp only [Deflate.compressed, first, read_bind, ite_eq_right literal,
              ite_eq_left endCode, read_pure]
        simp only [literal, endCode, ite_false] at source
        cases ts with
        | nil => contradiction
        | cons t more =>
          obtain ⟨code, y⟩ := t
          match code with
          | none | some (0, _) | some (k + 2, _) => contradiction
          | some (1, sym) =>
            obtain ⟨k, dist, advance, bits, tail⟩ := first_distance rest
            cases len : amount Deflate.lengthTable (s - 257) x with
            | none => simp [len] at source
            | some length =>
              cases dis : amount Deflate.distanceTable sym y with
              | none => simp [len, dis] at source
              | some distance =>
                simp only [len, dis, Option.bind_eq_bind, Option.bind_some, Option.ite_none_right_eq_some] at source
                obtain ⟨matchInput, source⟩ := source
                obtain ⟨valid, window, _, equal⟩ := copy_input (Bool.and_eq_true .. |>.mp matchInput).1
                obtain ⟨later, decode⟩ := ih tail source (by simp at enough; omega)
                refine ⟨by omega, ?_⟩
                intro fuel bound
                cases fuel with
                | zero => omega
                | succ fuel =>
                  simp only [Deflate.compressed, first, read_bind, literal, endCode, ite_false,
                    read_amount len extra, dist, read_amount dis bits, rule, valid, window, decide_true, ite_true, equal]
                  exact decode fuel (by omega)

end Kotsubu.Spec.Writer
