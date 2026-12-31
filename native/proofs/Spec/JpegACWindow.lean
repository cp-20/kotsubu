import Spec.JpegACWrap
import Spec.JpegRefineOp

/-! # The bits beside each short AC refinement token

The fourteen stored bits are nearest first. An earlier sign or
end has a one, even when its own sign was negative. This supplies
the leading bit of a positive sign. The first end in a list does
not need a preceding one. -/

namespace Kotsubu.Spec.Jpeg.ACWindow
open ACChange ACRank Refine

def flags (xs : Nat → Cell) : Mask := fun i => token (xs i)

def bit : Cell → Bool
  | .old _ b => b
  | .first _ | .blank => true

theorem one {c : Cell} (set : token c = true) : bit c = true := by
  cases c <;> simp_all [token, bit]

def recent (xs : Nat → Cell) : Nat → List Bool
  | 0 => List.replicate 14 false
  | i + 1 => (bit (xs i) :: recent xs i).take 14

def raw (xs : Nat → Cell) (start : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => raw xs start n ++ [bit (xs (start + n))]

theorem history (xs : Nat → Cell) (i n more : Nat) (fits : n + more ≤ 14) :
    ((recent xs (i + n)).take (n + more)).reverse =
      ((recent xs i).take more).reverse ++ raw xs i n := by
  induction n with
  | zero => simp [raw]
  | succ n ih =>
    have step : recent xs (i + n.succ) = (bit (xs (i + n)) :: recent xs (i + n)).take 14 := rfl
    rw [step, List.take_take, Nat.min_eq_left fits, Nat.succ_add,
      List.take_succ_cons, List.reverse_cons, ih (by omega), raw, List.append_assoc]

def correction : Cell → Option Bool
  | .old _ b => some b
  | .blank | .first _ => none

def path (xs : Nat → Cell) (start : Nat) : Nat → Path
  | 0 => []
  | n + 1 => path xs start n ++ [correction (xs (start + n))]

theorem exactBits {xs start n} (same : rank (flags xs) start = rank (flags xs) (start + n)) :
    raw xs start n = bits (path xs start n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have empty := ACWrap.noEarlier same (i := start + n) (by omega) (by omega)
    have eq : rank (flags xs) start = rank (flags xs) (start + n) := by
      rw [Nat.add_succ, rank, empty] at same
      simpa using same
    rw [raw, path, ih eq]
    unfold flags at empty
    cases val : xs (start + n) <;> simp_all [token, bits, bit, correction]

def plain (xs : Nat → Cell) (stop n : Nat) : Option Bool → List Bool
  | none => ((recent xs stop).take n).reverse
  | some false => false :: ((recent xs stop).take n).reverse
  | some true => ((recent xs stop).take (n + 1)).reverse

theorem ending {xs start n words}
    (same : rank (flags xs) start = rank (flags xs) (start + n))
    (size : start + n < 16 * words) (short : ¬ ACWrap.odd (flags xs) words start (start + n)) :
    plain xs (start + n) n none = bits (path xs start n) := by
  have bound := (ACWrap.small (by omega) same size short).1
  simpa [plain, exactBits same] using history xs start n 0 (by omega)

theorem sign {xs prev n words} (earlier : flags xs prev = true)
    (same : rank (flags xs) (prev + 1) = rank (flags xs) (prev + 1 + n))
    (size : prev + 1 + n < 16 * words)
    (short : ¬ ACWrap.odd (flags xs) words (prev + 1) (prev + 1 + n)) (positive : Bool) :
    plain xs (prev + 1 + n) n (some positive) = positive :: bits (path xs (prev + 1) n) := by
  cases positive with
  | false => exact congrArg (false :: ·) (ending same size short)
  | true =>
    have bound := (ACWrap.small (by omega) same size short).1
    have first : (recent xs (prev + 1)).take 1 = [true] := by
      rw [recent, List.take_take, show min 1 14 = 1 by decide, List.take_succ_cons]
      simp [one earlier]
    rw [plain, history xs (prev + 1) n 1 (by omega), first, exactBits same]
    rfl

/-- info: 'Kotsubu.Spec.Jpeg.ACWindow.one' depends on axioms: [propext] -/
#guard_msgs in #print axioms one

/-- info: 'Kotsubu.Spec.Jpeg.ACWindow.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms history

/-- info: 'Kotsubu.Spec.Jpeg.ACWindow.exactBits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exactBits

/-- info: 'Kotsubu.Spec.Jpeg.ACWindow.ending' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ending

/-- info: 'Kotsubu.Spec.Jpeg.ACWindow.sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sign

end Kotsubu.Spec.Jpeg.ACWindow
