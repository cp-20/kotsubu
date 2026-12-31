import Spec.JpegACRunUpdate
import Spec.JpegRefineWords

/-! # Two JPEG token numbers for the same single-block end

A single end with no corrections can be implicit or explicitly
recorded after a full block and an empty one. In a refinement, its
old token has kind 256. Replacing it gives kind zero. The two slots
must be distinct, but the selected code and all emitted bits agree. -/

namespace Kotsubu.Spec.Jpeg.ACOneEnd

open Writer Coefficient ACNotes ACRecord ACUpdates ACRunUpdate

def provisional (m : Nat) := if m = 1 then 0 else 256 * 2 ^ 23

def bare := RefineWords.last ⟨0, 0⟩

def entry (m : Nat) (explicit : Bool) :=
  if m = 1 ∨ explicit then RunToken.input 1 else bare

theorem kinds :
    (RunToken.input 1).kind = 0 ∧ bare.kind = 256 ∧
    TokenBuffer.value 2 (RunToken.input 1) = 0 ∧ TokenBuffer.value 2 bare = 2 ^ 31 := by
  decide

theorem numbered (m : Nat) (mode : m = 1 ∨ m = 2) (recorded : Bool) :
    direct m 1 (provisional m) = true ∧
    TokenBuffer.value m (entry m recorded) = (if recorded then code m 1 else provisional m) := by
  rcases mode with rfl | rfl <;> cases recorded <;> decide

theorem placed (m : Nat) (mode : m = 1 ∨ m = 2) (marked : Bool) (run : Nat)
    (left : List Block) (b : Block) (right : List Block)
    (has : 0 < b.signs) (few : (left ++ b :: right).length ≤ 32)
    (fit : ∀ a ∈ left ++ b :: right, a.signs ≤ 63)
    (single : (walk (beginAt run) left).pending = 1) :
    let t := walk (beginAt run) left
    let records := notes (beginAt run) (left ++ b :: right)
    let v := visit (change m) t.index ⟨provisional m, marked⟩ records
    v.token = TokenBuffer.value m (entry m (needed t)) ∧ v.odd = marked := by
  obtain ⟨written, odd⟩ := atEnd m ⟨provisional m, marked⟩ run left b right has few fit
  obtain ⟨directly, token⟩ := numbered m mode (needed (walk (beginAt run) left))
  dsimp only at written odd ⊢
  rw [written, odd, single, directly, token]
  simp

theorem shared (s : HeaderNames.Scan) : s.item (RunToken.input 1) = s.item bare := by
  rfl

theorem both {s : HeaderNames.Scan} {xs}
    (all : Decoded.Account s xs) (zero : RunToken.input 1 ∈ xs) (other : bare ∈ xs) :
    (∃ i j, i < s.n ∧ j < s.n ∧ i ≠ j ∧ s.kind i = 0 ∧ s.kind j = 256 ∧ s.value i = s.value j) ∧
    Entries.issued s (s.item bare) ∧ s.packed (RunToken.input 1) = s.packed bare ∧
    s.stream [RunToken.input 1] = s.stream [bare] := by
  obtain ⟨⟨i, a, k, h, _⟩, _, first, _⟩ := Entries.value all zero
  obtain ⟨⟨j, b, l, g, _⟩, name, second, _⟩ := Entries.value all other
  rw [kinds.1] at k
  rw [kinds.2.1] at l
  have diff : i ≠ j := by intro same; subst j; omega
  have same : s.value i = s.value j := by rw [h, g]; rfl
  have eq : s.packed (RunToken.input 1) = s.packed bare := by rw [first, second, shared]
  exact ⟨⟨i, j, a, b, diff, k, l, same⟩, name, eq, by simp [HeaderNames.Scan.stream, eq]⟩

theorem read {s : HeaderNames.Scan} {xs file} (scan : Scan) (c : Cursor)
    (progressive : scan.progressive) (mode : s.mode = 1 ∨ s.mode = 2) (recorded : Bool)
    (all : Decoded.Account s xs) (present : entry s.mode recorded ∈ xs)
    (feed : Feeds .jpeg file c.bit (s.stream [entry s.mode recorded])) :
    let next := { c with bit := c.bit + (s.stream [entry s.mode recorded]).length, ends := 1 }
    scan.laterAc (book s 2) file c = .ok next := by
  unfold entry at present feed ⊢
  split at present
  next h =>
    rw [ite_eq_left h] at feed ⊢
    have room : RunToken.allowed s.mode 1 := by unfold RunToken.allowed; omega
    exact (RunToken.read scan c progressive (encoded (by decide) room) room all present feed).2
  next h =>
    rw [ite_eq_right h] at feed ⊢
    have prepared := Decoded.checked all _ present
    unfold bare at prepared feed ⊢
    obtain ⟨j, got, _, used⟩ := RefineWords.lastRead (scan := scan) (c := c) (file := file)
      (tail := []) prepared (by simpa using feed)
    change j + 0 = _ at used
    rw [Nat.add_zero] at used
    rw [← used]
    exact got

/-- info: 'Kotsubu.Spec.Jpeg.ACOneEnd.kinds' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms kinds

/-- info: 'Kotsubu.Spec.Jpeg.ACOneEnd.numbered' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms numbered

/-- info: 'Kotsubu.Spec.Jpeg.ACOneEnd.placed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms placed

/-- info: 'Kotsubu.Spec.Jpeg.ACOneEnd.shared' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms shared

/-- info: 'Kotsubu.Spec.Jpeg.ACOneEnd.both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms both

/-- info: 'Kotsubu.Spec.Jpeg.ACOneEnd.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.ACOneEnd
