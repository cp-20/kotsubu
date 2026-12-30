import Spec.Vp8lResumed

/-! # Strips returned by the lossless WebP reader

The reader may finish a copy beyond the requested strip. Its next
call can reuse those pixels, move the start of a lap, or expand green
bytes to full colors. Keep the observations at the time a strip is
returned, even if a later call overwrites that memory. -/

namespace Kotsubu.Spec.Vp8l.Cache
open Kotsubu.Spec.Vp8l.Steps StepsFollowed

/-- The watched word is its_color. The bytes belong to the current
    allocation. A single byte is the green part of a constant color. -/
structure View where
  done : Nat
  used : Nat
  green : Bool
  constant : Nat
  note : Nat → Nat
  data : Nat → Nat

def View.each (b : View) := if b.green then 1 else 4
def View.gone (b : View) := b.done - b.used
def View.word (b : View) (i : Nat) :=
  if b.green then b.constant ||| ((b.note i % 256) <<< 8) else b.note i

/-- COLOR_SAME includes the expansion in leave_loop. Otherwise the
    word stays the same. There is no return to a single channel. -/
structure Stays (a b : View) : Prop where
  same : b.constant = a.constant
  style : b.green = true → a.green = true
  note : ∀ i, i < a.done →
    b.note i = if a.green && !b.green then b.constant ||| ((a.note i % 256) <<< 8) else a.note i

theorem Stays.word {a b : View} (stay : Stays a b) (i : Nat) (old : i < a.done) :
    b.word i = a.word i := by
  have keep := stay.note i old
  have style := stay.style
  cases g : a.green <;> cases h : b.green <;>
    simp [View.word, g, h, stay.same] at keep style ⊢ <;> simp [keep]

/-- Between two calls, the symbolic walk is continuous. The comparison
    of newly produced pixels with the candidate is needed only on the
    part read by this call. Earlier pixels use COLOR_SAME. -/
structure Call (any : Any) (c : Coding) (behind picture : Nat → Nat) (f : File)
    (n : Nat) (s t : State) (a b : View) : Prop where
  took : run any c behind picture f n s = .ok t
  first : ∀ k, k < n → ∀ u, run any c behind picture f k s = .ok u → ¬ Complete u
  boundary : t.steps.wrong = 0 → t.steps.part = 0
  advances : t.steps.wrong = 0 → s.steps.done ≤ t.steps.done
  position : t.steps.wrong = 0 → s.steps.done = a.done ∧ t.steps.done = b.done
  kept : Stays a b
  supplies : t.steps.wrong = 0 → ∀ i, a.done ≤ i → i < b.done → b.word i = picture i

variable {any : Any} {c : Coding} {behind picture : Nat → Nat} {f : File}
  {m n : Nat} {s t u : State} {a b d : View}

theorem Call.piece (r : Call any c behind picture f n s t a b) :
    Piece any c behind picture f n s t a.word b.word := by
  refine ⟨r.took, r.first, r.boundary, r.advances, ?_, ?_⟩
  · intro ok i old
    rw [(r.position ok).1] at old
    exact r.kept.word i old
  · intro ok i lo hi
    rw [(r.position ok).1] at lo
    rw [(r.position ok).2] at hi
    exact r.supplies ok i lo hi

/-- A call can also take zero steps if the preceding one finished
    a copy that already supplies all the requested pixels. -/
inductive Calls (any : Any) (c : Coding) (behind picture : Nat → Nat) (f : File) :
    Nat → State → State → View → View → Prop
  | one {n : Nat} {s t : State} {a b : View} : Call any c behind picture f n s t a b → Calls any c behind picture f n s t a b
  | more {m n : Nat} {s t u : State} {a b d : View} : Calls any c behind picture f m s t a b → Call any c behind picture f n t u b d →
      Calls any c behind picture f (m + n) s u a d

theorem Calls.piece (r : Calls any c behind picture f n s t a b) :
    Piece any c behind picture f n s t a.word b.word ∧
      (t.steps.wrong = 0 → t.steps.done = b.done) := by
  induction r with
  | one x => exact ⟨x.piece, fun ok => (x.position ok).2⟩
  | more _ x ih => exact ⟨ih.1.join x.piece, fun ok => (x.position ok).2⟩

/-- Select one return in a run. The last call can itself be the
    return of interest, using an empty suffix of the program. -/
def AtReturn (any : Any) (c : Coding) (behind : Nat → Nat) (f : File) (s : State)
    (a b d : View) (last : Nat) : Prop :=
  ∀ picture, ∃ m n t u, Calls any c behind picture f m s t a b ∧
    Calls any c behind picture f n t u b d ∧
    (u.steps.wrong ≠ 0 ∨ Complete u ∧ u.steps.«at» = last)

def delivered (b d : View) (i : Nat) := if i < b.done then b.word i else d.word i

theorem AtReturn.resumed {last : Nat} (r : AtReturn any c behind f s a b d last)
    (zero : s.steps.done = 0) :
    Resumed any c behind f s (delivered b d) last := by
  intro p
  obtain ⟨k, l, v, w, entered, left, finish⟩ := r p
  obtain ⟨first, atReturn⟩ := entered.piece
  have later := left.piece.1
  have both := first.join later
  refine ⟨k + l, w, ⟨both.took, both.first, both.boundary, both.advances, ?_, ?_⟩, finish⟩
  · intro _ i old
    omega
  · intro ok i lo hi
    unfold delivered
    split
    · have live := later.earlier ok
      exact first.supplies live i lo (by rw [atReturn live]; assumption)
    · exact both.supplies ok i lo hi

def channel (word lane : Nat) := (word >>> (8 * lane)) % 256

/-- ROWS_FIRST, ROWS_BEFORE and the current part of OLD_STAYS, in
    pixel units except for the return value and the byte addresses. -/
structure Placed (b : View) (start count pos : Nat) : Prop where
  used : b.used ≤ b.done
  here : start ≤ b.done ∧ b.done - start ≤ b.used
  ready : start + count ≤ b.done
  address : pos = b.each * (b.used - (b.done - start))
  stays : ∀ i, b.gone ≤ i → i < b.done → ∀ lane, lane < b.each →
    b.data (b.each * (i - b.gone) + lane) = channel (b.note i) lane

theorem Placed.byte {start count pos : Nat} (r : Placed b start count pos)
    (k : Nat) (inside : k < count) (lane : Nat) (within : lane < b.each) :
    b.data (pos + b.each * k + lane) = channel (b.note (start + k)) lane := by
  have order := r.used
  have range := r.here
  have finish := r.ready
  have eq : b.used - (b.done - start) + k = start + k - b.gone := by unfold View.gone; omega
  rw [r.address, ← Nat.mul_add, eq]
  exact r.stays _ (by unfold View.gone; omega) (by omega) lane within

/-- Bytes at the offset the call returned, including a prefix made
    before this call. The last bit is the bit after the entire image. -/
theorem read_rows (small : Small c) (right : Right behind f) {i j : Nat} {g : Grid Color}
    (read : readPixels c f i = .ok (g, j)) (bound : j < 2 ^ 32)
    {cache : Slots} (initial : Starts c.cacheBits cache)
    (empty : ∀ k, k < cacheSize c.cacheBits → s.stepsCache (280 + k) = simple cache k)
    {last y rows pos : Nat}
    (r : AtReturn any c behind f (stepsBegin any s i c.w (c.w * c.h) c.cacheBits) a b d last)
    (placed : Placed b (y * c.w) (rows * c.w) pos) (room : y + rows ≤ c.h) :
    last = j ∧ ∀ k, k < rows * c.w →
      let color := argb g.values[y * c.w + k]!
      if b.green then b.constant ||| (b.data (pos + k) <<< 8) = color
      else ∀ lane, lane < 4 → b.data (pos + 4 * k + lane) = channel color lane := by
  obtain ⟨endBit, colors⟩ := resumed_picture small right read bound initial empty (r.resumed rfl)
  refine ⟨endBit, ?_⟩
  intro k inside
  have ready := placed.ready
  have room' := Nat.mul_le_mul_right c.w room
  rw [Nat.add_mul, Nat.mul_comm c.h] at room'
  have word := colors (y * c.w + k) (by omega)
  rw [delivered, ite_eq_left (by omega)] at word
  dsimp only
  rw [← word]
  cases green : b.green with
  | true =>
    have got := placed.byte k inside 0 (by simp [View.each, green])
    simp [channel, View.each, green] at got
    simp [green, View.word, got]
  | false =>
    intro lane lt
    simpa [View.each, View.word, green] using placed.byte k inside lane (by simpa [View.each, green])

end Kotsubu.Spec.Vp8l.Cache
