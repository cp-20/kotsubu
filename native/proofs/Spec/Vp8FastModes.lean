import Spec.Vp8FastSquare

/-! # The fast loop over the 16 small modes

Both programs keep the same top edge. Within a row the fast program keeps
the mode to the left in a local variable. Writing that variable back gives
the left edge of the ordinary reader at every step. -/

namespace Kotsubu.Spec.Vp8.Places
namespace Fast

theorem valid_mode (read : Nat → α → Bool × α) (ok : α → Prop) (p : Nat → Nat)
    (preserves : ∀ i s, ok s → ok (read (p i) s).2) (s : α) (good : ok s) :
    let (v, next) := nextSmall read id p s
    v < 10 ∧ ok next := by
  simp only [nextSmall, id_eq]
  repeat' split
  all_goals
    simp
    repeat' apply preserves
    exact good

theorem set_edge {xs : Array Nat} (ok : edgeFits xs) {i v : Nat} (hi : i < 4) (hv : v < 10) :
    edgeFits (xs.set! i v) := by
  have lt : i < xs.size := by rw [ok.1]; exact hi
  refine ⟨by simp [ok.1], ?_⟩
  intro x mem
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp mem
  rw [← getElem!_pos (xs.set! i v) j hj, written xs i v lt]
  split
  · exact hv
  · exact Updates.entry ok.2 (by decide) j

/-- Space, bit position and table indices after n squares. -/
structure AtSquare (data : File) (pos bit n : Nat) (m : Squares) (c : Coder) (b : Buffer) : Prop where
  up : edgeFits m.up
  side : edgeFits m.side
  good : c.good
  holds : Holds data c b
  room : pos + 140 ≤ data.size
  low : pos ≤ b.pos
  high : b.pos ≤ pos + 8 * n
  moved : c.bit ≤ bit + 49 * n

def writtenSlow (m : Squares) (x y : Nat) (pair : Nat × Coder) : Squares × Coder :=
  let (v, c) := pair
  (⟨m.up.set! x v, m.side.set! y v, m.small.push v⟩, c)

def writtenFast (m : Squares) (x : Nat) (pair : Nat × Buffer) : Squares × Nat × Buffer :=
  let (v, b) := pair
  ({ m with up := m.up.set! x v, small := m.small.push v }, v, b)

def slowStep (data : File) (y : Nat) (pair : Squares × Coder) (x : Nat) : Squares × Coder :=
  let (m, c) := pair
  let p := modeProbs m.up[x]! m.side[y]!
  writtenSlow m x y (nextSmall (bool data) id (p[·]!) c)

def inner (read : Nat → Buffer → Bool × Buffer) (more : Buffer → Buffer)
    (packed : Array Nat → Nat → Nat) (triple : Squares × Nat × Buffer) (x : Nat) : Squares × Nat × Buffer :=
  let (m, mode, b) := triple
  let p := modeProbs m.up[x]! mode
  writtenFast m x (nextSmall read more (packed p) b)

def fastStep (data : File) := inner bufferedBool (moreBits data) packedProbs

def save (y : Nat) (m : Squares) (v : Nat) : Squares := { m with side := m.side.set! y v }

def startRow (y : Nat) (pair : Squares × Buffer) : Squares × Nat × Buffer :=
  (pair.1, pair.1.side[y]! % 16, pair.2)

def endRow (y : Nat) (triple : Squares × Nat × Buffer) : Squares × Buffer :=
  (save y triple.1 triple.2.1, triple.2.2)

variable {data : File} {pos bit n y : Nat} {m : Squares} {c : Coder} {b : Buffer}

theorem AtSquare.next (ok : AtSquare data pos bit n m c b) {x y : Nat}
    (hx : x < 4) (hy : y < 4) (slow : Nat × Coder) (fast : Nat × Buffer)
    (valid : let (v, next) := slow; v < 10 ∧ next.good)
    (same : let (v, next) := slow; let (u, last) := fast
            u = v ∧ Holds data next last ∧ b.pos ≤ last.pos ∧ last.pos ≤ b.pos + 8 ∧ next.bit ≤ c.bit + 7 * 7) :
    ∃ v next last, slow = (v, next) ∧ fast = (v, last) ∧
      AtSquare data pos bit (n + 1) ⟨m.up.set! x v, m.side.set! y v, m.small.push v⟩ next last := by
  obtain ⟨up, side, _, _, room, low, high, moved⟩ := ok
  dsimp only at same valid
  obtain ⟨eq, holds, lo, hi, steps⟩ := same
  exact ⟨slow.1, slow.2, fast.2, rfl, Prod.ext eq rfl, set_edge up hx valid.1, set_edge side hy valid.1,
    valid.2, holds, room, by omega, by omega, by omega⟩

/-- Move both readers one square, with the left mode already in its slot. -/
theorem AtSquare.read (ok : AtSquare data pos bit n m c b) (hn : n < 16)
    (x y : Nat) (hx : x < 4) (hy : y < 4) :
    let p := modeProbs m.up[x]! m.side[y]!
    ∃ v next last,
      nextSmall (bool data) id (p[·]!) c = (v, next) ∧
      nextSmall bufferedBool (moreBits data) (packedProbs p) b = (v, last) ∧
      AtSquare data pos bit (n + 1) ⟨m.up.set! x v, m.side.set! y v, m.small.push v⟩ next last := by
  let p := modeProbs m.up[x]! m.side[y]!
  have fit : Sized 9 (· < 256) p :=
    Small.row (Updates.entry ok.up.2 (by decide) x) (Updates.entry ok.side.2 (by decide) y)
  have enough : b.pos + 8 ≤ data.size := by
    have high := ok.high
    have room := ok.room
    omega
  exact ok.next hx hy (nextSmall (bool data) id (p[·]!) c)
    (nextSmall bufferedBool (moreBits data) (packedProbs p) b)
    (valid_mode (bool data) Coder.good (p[·]!)
      (fun i s good => bool_good data _ s (Updates.entry fit.2 (by decide) i) good) c ok.good)
    (fast_square data p c b fit.1 fit.2 ok.good ok.holds enough)

def Together (data : File) (pos bit n : Nat) (slow : Squares × Coder) (fast : Squares × Buffer) : Prop :=
  fast.1 = slow.1 ∧ AtSquare data pos bit n slow.1 slow.2 fast.2

theorem saved {xs : Array Nat} {v : Nat} (hy : y < xs.size) :
    (xs.set! y v)[y]! = v := by rw [written _ _ _ hy, ite_eq_left rfl]

theorem save_again {s : Squares} {v u : Nat} (hy : y < s.side.size) :
    (save y s v).side.set! y u = s.side.set! y u := by
  apply same_array (by simp [save])
  intro i _
  simp only [save, written s.side y _ hy, written _ y u (by simpa using hy : y < (s.side.set! y v).size)]
  split <;> rfl

theorem start_row {slow : Squares × Coder} {fast : Squares × Buffer}
    (ok : Together data pos bit n slow fast) (hy : y < 4) :
    Together data pos bit n slow (endRow y (startRow y fast)) := by
  obtain ⟨eq, same⟩ := ok
  refine ⟨?_, same⟩
  have lt := Updates.entry same.side.2 (by decide) y
  have hy' : y < slow.1.side.size := by rw [same.side.1]; exact hy
  have unchanged : slow.1.side.set! y (slow.1.side[y]! % 16) = slow.1.side := by
    apply same_array (by simp)
    intro i _
    rw [written _ _ _ hy', Nat.mod_eq_of_lt (by omega)]
    split
    · subst i; rfl
    · rfl
  simp only [endRow, startRow, eq, save, unchanged]

theorem slow_eq {x y u : Nat} {next : Coder}
    (ref : nextSmall (bool data) id ((modeProbs m.up[x]! m.side[y]!)[·]!) c = (u, next)) :
    slowStep data y (m, c) x = (⟨m.up.set! x u, m.side.set! y u, m.small.push u⟩, next) :=
  congrArg (writtenSlow m x y) ref

theorem fast_eq {x v u : Nat} {last : Buffer}
    (act : nextSmall bufferedBool (moreBits data) (packedProbs (modeProbs m.up[x]! v)) b = (u, last)) :
    fastStep data (m, v, b) x = ({ m with up := m.up.set! x u, small := m.small.push u }, u, last) :=
  congrArg (writtenFast m x) act

theorem step_row {slow : Squares × Coder} {fast : Squares × Nat × Buffer}
    (ok : Together data pos bit n slow (endRow y fast)) (hn : n < 16)
    (hy : y < 4) (x : Nat) (hx : x < 4) :
    Together data pos bit (n + 1) (slowStep data y slow x) (endRow y (fastStep data fast x)) := by
  obtain ⟨m, c⟩ := slow
  obtain ⟨s, v, b⟩ := fast
  obtain ⟨eq, same⟩ := ok
  change save y s v = m at eq
  subst m
  have sz : y < s.side.size := by
    have size := same.side.1
    simp [save] at size
    omega
  obtain ⟨u, next, last, ref, act, good⟩ := same.read hn x y hx hy
  have ordinary := slow_eq (m := save y s v) (c := c) (x := x) (y := y) ref
  rw [save_again sz] at ordinary good
  have side : (save y s v).side[y]! = v := saved sz
  rw [side] at act
  rw [ordinary, fast_eq (m := s) (b := b) (x := x) (v := v) act]
  exact ⟨rfl, good⟩

/-- Lockstep iteration of a row, or of all the rows. -/
theorem both {α β : Type} {r : Nat → α → β → Prop} (s : α) (t : β)
    (slow : α → Nat → α) (fast : β → Nat → β) (n : Nat) (start : r 0 s t)
    (each : ∀ i, i < n → ∀ s t, r i s t → r (i + 1) (slow s i) (fast t i)) :
    r n ((List.range n).foldl slow s) ((List.range n).foldl fast t) := by
  induction n with
  | zero => exact start
  | succ i ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    exact each i (by omega) _ _ (ih (fun j hj => each j (by omega)))

def slowRow (data : File) (slow : Squares × Coder) (y : Nat) : Squares × Coder :=
  (List.range 4).foldl (slowStep data y) slow

def outer (cols : List Nat) (read : Nat → Buffer → Bool × Buffer) (more : Buffer → Buffer)
    (packed : Array Nat → Nat → Nat) (fast : Squares × Buffer) (y : Nat) : Squares × Buffer :=
  endRow y (cols.foldl (inner read more packed) (startRow y fast))

def fastRow (data : File) := outer (List.range 4) bufferedBool (moreBits data) packedProbs

theorem row {slow : Squares × Coder} {fast : Squares × Buffer}
    (ok : Together data pos bit (4 * y) slow fast) (hy : y < 4) :
    Together data pos bit (4 * (y + 1)) (slowRow data slow y) (fastRow data fast y) := by
  rw [Nat.mul_add, Nat.mul_one]
  exact both (r := fun i s t => Together data pos bit (4 * y + i) s (endRow y t))
    slow (startRow y fast) (slowStep data y) (fastStep data) 4 (start_row ok hy)
    (fun i hi _ _ good => step_row good (by omega) hy i hi)

/-- The ordinary program numbers squares from 0 to 15. The fast program
    has two separate loops over rows and columns. -/
theorem grouped (f : Nat → α → Nat → α) (init : α) :
    (List.range 16).foldl (fun s i => f (i / 4) s (i % 4)) init =
    (List.range 4).foldl (fun s y => (List.range 4).foldl (f y) s) init := by rfl

theorem slow_rows (data : File) (up side : Array Nat) (c : Coder) :
    readSmall data up side c = (List.range 4).foldl (slowRow data) (⟨up, side, #[]⟩, c) :=
  grouped (slowStep data) (⟨up, side, #[]⟩, c)

/-- Splitting off the two folds is just a change of parentheses. Check it
    with variable lists and readers so the kernel need not run all 16 reads. -/
theorem fast_rows (data : File) (up side : Array Nat) (b : Buffer) :
    surely data up side b = (List.range 4).foldl (fastRow data) (⟨up, side, #[]⟩, b) := by
  delta surely fastRow
  generalize List.range 4 = indices, bufferedBool = read, moreBits data = more, packedProbs = packed
  as_aux_lemma => rfl

theorem run {up side : Array Nat} (u : edgeFits up) (l : edgeFits side)
    (g : c.good) (h : Holds data c b) (room : b.pos + 140 ≤ data.size) :
    Together data b.pos c.bit 16 (readSmall data up side c) (surely data up side b) := by
  rw [slow_rows, fast_rows]
  exact both (r := fun i => Together data b.pos c.bit (4 * i)) (⟨up, side, #[]⟩, c)
    (⟨up, side, #[]⟩, b) (slowRow data) (fastRow data) 4
    ⟨rfl, u, l, g, h, room, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
    (fun _ hi _ _ ok => row ok hi)

theorem done {slow : Squares × Coder} {fast : Squares × Buffer}
    (ok : Together data pos bit 16 slow fast) :
    let (ms, next) := slow
    let (vs, last) := fast
    vs = ms ∧ Holds data next last ∧ pos ≤ last.pos ∧ next.bit ≤ bit + 16 * 9 * 7 := by
  dsimp only
  have lim := ok.2.moved
  exact ⟨ok.1, ok.2.holds, ok.2.low, by omega⟩

end Fast

theorem fast_modes : FastModes := by
  intro data up side c b u l g h room
  have ok := Fast.run u l g h room
  generalize readSmall data up side c = slow, surely data up side b = fast at ok ⊢
  as_aux_lemma => exact Fast.done ok

/-- info: 'Kotsubu.Spec.Vp8.Places.fast_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fast_modes

end Kotsubu.Spec.Vp8.Places
