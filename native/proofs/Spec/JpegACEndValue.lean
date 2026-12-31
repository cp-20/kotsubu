import Spec.JpegACEndSlot

/-! # The meaning of the words at a JPEG end slot

Take the copies or replacements from a concrete block prefix.
Recover one table index per kind and its entire field from each
stored word. Reading the resulting stream consumes precisely this
run. No pending run means that even the end code is absent. -/

namespace Kotsubu.Spec.Jpeg.ACEndValue
open Writer Coefficient ACNotes ACRecord ACEndSlot

def read (s : HeaderNames.Scan) (scan : Scan) (file : File) (c : Cursor) (n : Nat) :=
  if n = 0 then Except.ok c
  else if s.mode = 1 then scan.firstAc (book s 2) file c else scan.laterAc (book s 2) file c

def next (s : HeaderNames.Scan) (c : Cursor) (marked : Bool) (t : State) :=
  if t.pending = 0 then c
  else { c with bit := c.bit + (s.stream (wanted s.mode marked t)).length, ends := t.pending }

theorem fits {m : Nat} (mode : m = 1 ∨ m = 2) (marked : Bool) (t : State)
    (bound : t.pending ≤ 32767) : Events.fits m (wanted m marked t) := by
  unfold wanted
  split
  next plain =>
    rw [plain.1]
    exact RefineWords.lastFits (w := ⟨0, 0⟩) (by unfold Word.Clean; decide) (by decide)
  next =>
    unfold portion
    split
    next => simp [Events.fits]
    next nz => exact Events.run_fits mode (by omega) bound

theorem assigned {s : HeaderNames.Scan} {xs : List HeaderNames.Input}
    (mode : s.mode = 1 ∨ s.mode = 2) (marked : Bool) (run : Nat)
    (left : List Block) (b : Block) (right : List Block)
    (has : 0 < b.signs) (few : (left ++ b :: right).length ≤ 32)
    (fit : ∀ a ∈ left ++ b :: right, a.signs ≤ 63) (start : run ≤ 32735)
    (all : Decoded.Account s xs)
    (used : ∀ t ∈ wanted s.mode marked (walk (beginAt run) left), t ∈ xs) :
    let st := walk (beginAt run) left
    let records := notes (beginAt run) (left ++ b :: right)
    ∀ word ∈ ACEndSlot.write s.mode marked st.index records,
      ∃ input ∈ wanted s.mode marked st, TokenBuffer.value s.mode input = word ∧
        Entries.names s input ∧ Entries.issued s (s.item input) ∧
        Passes.load s.bits s.mode word = Issued.word s.output (s.item input) ∧
        (Separated.first s.mode (s.item input)).extra.join .jpeg (Separated.rest s.mode (s.item input)) =
          ⟨input.meaning.plain, input.payload⟩ := by
  dsimp only
  rw [select mode marked run left b right has few fit start]
  intro word hw
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
  exact ⟨t, ht, rfl, Entries.value all (used t ht)⟩

theorem counted {s : HeaderNames.Scan} {xs file}
    (scan : Scan) (c : Cursor) (progressive : scan.progressive)
    (mode : s.mode = 1 ∨ s.mode = 2) (marked : Bool) (t : State)
    (valid : ok t) (bound : t.pending ≤ 32767)
    (all : Decoded.Account s xs) (used : ∀ u ∈ wanted s.mode marked t, u ∈ xs)
    (feed : Feeds .jpeg file c.bit (s.stream (wanted s.mode marked t))) :
    read s scan file c t.pending = .ok (next s c marked t) := by
  by_cases empty : t.pending = 0
  · simp [read, next, empty]
  unfold read next
  rw [ite_eq_right empty, ite_eq_right empty]
  unfold wanted at used feed ⊢
  split at used
  next plain =>
    rw [ite_eq_left plain] at feed ⊢
    have one := omitted valid plain.2.2
    have bareEq : ACOneEnd.entry s.mode false = ACOneEnd.bare := by
      simp [ACOneEnd.entry, plain.1]
    have there : ACOneEnd.entry s.mode false ∈ xs := by rw [bareEq]; exact used _ (by simp)
    rw [ite_eq_right (show s.mode ≠ 1 by omega), one, ← bareEq]
    exact ACOneEnd.read scan c progressive mode false all there (by rw [bareEq]; exact feed)
  next ordinary =>
    rw [ite_eq_right ordinary] at feed ⊢
    rw [portion, ite_eq_right empty] at used feed ⊢
    have parts : ready s (Events.run s.mode t.pending) := fun u hu => Decoded.checked all u (used u hu)
    obtain ⟨first, last⟩ := EndCodes.run scan c progressive (Nat.pos_of_ne_zero empty) bound parts feed
    split
    · exact first
    · exact last

theorem result {s : HeaderNames.Scan} {xs file}
    (scan : Scan) (c : Cursor) (progressive : scan.progressive)
    (mode : s.mode = 1 ∨ s.mode = 2) (marked : Bool) (run : Nat)
    (left : List Block) (b : Block) (has : 0 < b.signs)
    (few : left.length < 32) (fit : ∀ a ∈ left, a.signs ≤ 63) (start : run ≤ 32735)
    (all : Decoded.Account s xs)
    (used : ∀ t ∈ wanted s.mode marked (walk (beginAt run) left), t ∈ xs)
    (feed : Feeds .jpeg file c.bit (s.stream (wanted s.mode marked (walk (beginAt run) left)))) :
    let t := walk (beginAt run) left
    Events.fits s.mode (wanted s.mode marked t) ∧
    (t.pending = 0 → wanted s.mode marked t = []) ∧
    read s scan file c t.pending = .ok (next s c marked t) := by
  have bound := (room few fit start has).2.1
  have valid := state (ACNotes.initial run) left
  exact ⟨fits mode _ _ bound, fun h => absent valid h _ _,
    counted scan c progressive mode _ _ valid bound all used feed⟩

/-- info: 'Kotsubu.Spec.Jpeg.ACEndValue.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fits

/-- info: 'Kotsubu.Spec.Jpeg.ACEndValue.assigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms assigned

/-- info: 'Kotsubu.Spec.Jpeg.ACEndValue.counted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms counted

/-- info: 'Kotsubu.Spec.Jpeg.ACEndValue.result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms result

end Kotsubu.Spec.Jpeg.ACEndValue
