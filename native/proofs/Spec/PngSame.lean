import Spec.PngReading
import Spec.PngStore
import Spec.PngFollowed

/-! # The program in C that follows the PNG reader is the machine in Lean

The proofs of png-reader.c use a program of their own (native/proofs/memory/png-says.h), which
only has numbers. PngFollowed.lean is a translation of it. Here, everything that it can do is
something that the machine of PngReading.lean can do too, with the same numbers. The machine also
has the rows. So the pixels are those of the definition when the C program says that no row is
left.

`Does` has the conditions of each step in the form in which CBMC proves them: the functions of
the C program are not zero. Where they look at the window, it is for any place in it. -/

namespace Kotsubu.Spec.Png.Same

open Places
open Followed

/-! ## The numbers -/

variable {any : Any} {s : State}

/-- How the C reader stores the size of a pixel: only the depth if that is less than a byte, and
    otherwise the number of bytes -/
def Kind (depth step : Int) (bits : Nat) : Prop :=
  ((depth = 1 ∨ depth = 2 ∨ depth = 4) ∧ (bits : Int) = depth) ∨
  (8 ≤ depth ∧ (step = 1 ∨ step = 2 ∨ step = 3 ∨ step = 4 ∨ step = 6 ∨ step = 8) ∧ (bits : Int) = 8 * step)

theorem Kind.small {depth step : Int} {bits : Nat} (kind : Kind depth step bits) : bits ≤ 64 := by
  unfold Kind at kind; omega

/-- This is so for all of the formats that a PNG file can have. -/
theorem kinds {l : Header} (known : ∃ n depths, (n, l.type, depths) ∈ colorTypes ∧ l.depth ∈ depths) :
    Kind l.depth ((l.type.samples * l.depth + 7) / 8 : Nat) (l.type.samples * l.depth) := by
  obtain ⟨_, _, depth, type, _⟩ := l
  obtain ⟨n, depths, one, has⟩ := known
  simp only [colorTypes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at one
  rcases one with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at has <;>
    rcases has with rfl | has <;> (try rcases has with rfl | has) <;> (try rcases has with rfl | has) <;>
    (try rcases has with rfl | has) <;> (try subst has) <;> simp [Kind, ColorType.samples]

theorem count {total first step : Nat} (few : total ≤ 8192) (inside : first < step) (short : step ≤ 8) :
    pngSaysCount any s total first step = (total + step - 1 - first) / step := by
  unfold pngSaysCount; congr 1; omega

theorem width {depth step : Int} {bits n : Nat} (kind : Kind depth step bits) (few : n ≤ 8192) :
    pngSaysStride any s depth step n = 1 + (n * bits + 7) / 8 := by
  rcases kind with ⟨rfl | rfl | rfl, eq⟩ | ⟨whole, rfl | rfl | rfl | rfl | rfl | rfl, eq⟩
  · obtain rfl : bits = 1 := by omega
    simp [pngSaysStride]; omega
  · obtain rfl : bits = 2 := by omega
    simp [pngSaysStride]; omega
  · obtain rfl : bits = 4 := by omega
    simp [pngSaysStride]; omega
  · obtain rfl : bits = 8 := by omega
    simp [pngSaysStride, show ¬depth < 8 by omega]; omega
  · obtain rfl : bits = 16 := by omega
    simp [pngSaysStride, show ¬depth < 8 by omega]; omega
  · obtain rfl : bits = 24 := by omega
    simp [pngSaysStride, show ¬depth < 8 by omega]; omega
  · obtain rfl : bits = 32 := by omega
    simp [pngSaysStride, show ¬depth < 8 by omega]; omega
  · obtain rfl : bits = 48 := by omega
    simp [pngSaysStride, show ¬depth < 8 by omega]; omega
  · obtain rfl : bits = 64 := by omega
    simp [pngSaysStride, show ¬depth < 8 by omega]; omega

/-- A pass of the C program as one of the definition -/
def shape (p : PngPass) : Pass := ⟨p.row, p.column, p.down, p.right⟩

theorem passes_from {i : Nat} (inside : i < 7) :
    (passes true).drop i = shape (pngSaysPass any s i) :: (passes true).drop (i + 1) := by
  match i, inside with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl

theorem shape_inside {i : Nat} (inside : i < 7) :
    let p := pngSaysPass any s i
    p.row < p.down ∧ p.column < p.right ∧ p.down ≤ 8 ∧ p.right ≤ 8 := by
  match i, inside with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => simp [pngSaysPass]

/-! ## Nothing is too large for 32 bits -/

variable {w h bits : Nat}

theorem across_le (wide : w ≤ 8192) (p : Pass) (right : 0 < p.right) : across w p ≤ 8192 := by
  have : across w p ≤ (8192 * p.right + (p.right - 1)) / p.right := by
    refine Nat.div_le_div_right ?_
    have := Nat.le_mul_of_pos_right 8192 right
    omega
  rw [Nat.mul_comm, Nat.mul_add_div right, Nat.div_eq_of_lt (by omega)] at this
  simpa using this

/-- The most that a pass can have -/
def most (p : Pass) : Nat := down 8192 p * stride 8192 64 p

theorem pass_most (wide : w ≤ 8192) (high : h ≤ 8192) (deep : bits ≤ 64) (p : Pass) :
    lines w h p * stride w bits p ≤ most p := by
  refine Nat.mul_le_mul ?_ ?_
  · unfold lines
    split
    · exact Nat.zero_le _
    · exact Nat.div_le_div_right (by omega)
  · refine Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul ?_ deep) _)) _
    exact Nat.div_le_div_right (by omega)

theorem used_most (wide : w ≤ 8192) (high : h ≤ 8192) (deep : bits ≤ 64) (ps : List Pass) :
    used w h bits ps ≤ (ps.map most).sum := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih => exact Nat.add_le_add (pass_most wide high deep p) ih

theorem used_small (wide : w ≤ 8192) (high : h ≤ 8192) (deep : bits ≤ 64) (interlaced : Bool) :
    used w h bits (passes interlaced) ≤ 2 ^ 30 := by
  refine Nat.le_trans (used_most wide high deep _) ?_
  cases interlaced <;> decide

theorem stride_small (deep : bits ≤ 64) {p : Pass} (few : across w p ≤ 8192) : stride w bits p ≤ 65537 := by
  have := Nat.mul_le_mul few deep
  unfold stride; omega

theorem whole {n size : Nat} (few : n ≤ 8192) (some : 0 < size) (small : size ≤ 65537) :
    (((n * ((size + (2 ^ 32 - 1)) % 2 ^ 32)) % 2 ^ 32) + n) % 2 ^ 32 = n * size := by
  have bound := Nat.mul_le_mul few small
  obtain ⟨k, rfl⟩ : ∃ k, size = k + 1 := ⟨size - 1, by omega⟩
  rw [show (k + 1 + (2 ^ 32 - 1)) % 2 ^ 32 = k by omega]
  rw [Nat.mul_succ] at bound ⊢
  omega

/-! ## What the C program does -/

/-- Byte number i of what the decompressor has appended -/
def byte (parts : Parts) (i : Nat) : Nat := (parts.flatten.getD i 0).toNat

/-- All that the reader in C can do with a picture. `any` is the place where a proof looks. It
    can be any, so each condition with a window is true for all of them. -/
inductive Does (s : State) (w h : Nat) (depth step interlaced direct ring : Int) : Parts → PngSteps → Prop where
  | start (any : Any) : Does s w h depth step interlaced direct ring [] (pngSaysStart any s w h depth step interlaced)
  | receive {parts now} (any : Any) (part : List UInt8) (run : Does s w h depth step interlaced direct ring parts now)
      (may : pngSaysMayReceive any s now part.length ≠ 0) :
    Does s w h depth step interlaced direct ring (parts ++ [part]) (pngSaysReceive any s now part.length)
  | slide {parts now} (any : Any) (run : Does s w h depth step interlaced direct ring parts now) :
    Does s w h depth step interlaced direct ring parts (pngSaysSlide any s now)
  | decode {parts now} (any : Any) (n : Nat) (run : Does s w h depth step interlaced direct ring parts now)
      (may : pngSaysMayDecode any s now n direct ring ≠ 0) :
    Does s w h depth step interlaced direct ring parts (pngSaysDecode any s now n direct)
  | copy {parts now} (any : Any) (window : Nat → Nat) (run : Does s w h depth step interlaced direct ring parts now)
      (may : pngSaysMayCopy any s now ring ≠ 0)
      (holds : ∀ any, pngSaysHolds any s now window (byte parts (any.pngByte % 2 ^ 32).toNat) ≠ 0)
      (same : ∀ any, pngSaysSame any s now window ≠ 0) :
    Does s w h depth step interlaced direct ring parts (pngSaysCopy any s now)
  | take {parts now} (any : Any) (run : Does s w h depth step interlaced direct ring parts now) (empties : ring ≠ 0) :
    Does s w h depth step interlaced direct ring parts (pngSaysTake any s now)
  | next {parts now} (any : Any) (run : Does s w h depth step interlaced direct ring parts now)
      (may : pngSaysMayNext any s now interlaced ≠ 0) :
    Does s w h depth step interlaced direct ring parts (pngSaysNext any s now w h depth step)

/- The conditions are true for a real picture: one of 1 × 2 pixels, whose second row is the same. -/
private def steps : List (Int × PngSteps) :=
  let any : Any := default; let s : State := default
  let a := pngSaysStart any s 1 2 8 3 0
  let b := pngSaysReceive any s a 8
  let c := pngSaysDecode any s b 1 1
  let d := pngSaysCopy any s c
  let e := pngSaysTake any s d
  let window (i : Nat) : Nat := [1, 5, 6, 7, 1, 5, 6, 7].getD i 0
  [(pngSaysMayReceive any s a 8, b), (pngSaysMayDecode any s b 1 1 1, c), (pngSaysMayCopy any s c 1, d),
    (pngSaysSame ⟨0, 3⟩ s c window, d), (pngSaysDone any s e 1 0, e)]

#guard steps.map (·.1) == [1, 1, 1, 1, 1]
#guard steps.map (·.2.left) == [8, 4, 0, 0, 0]

/-- Both have the same numbers. The C program counts the passes, and also stops at those without
    pixels. `budget` says that the bytes of all rows are enough. -/
structure Agree (w h bits : Nat) (interlaced : Bool) (parts : Parts) (now : PngSteps) (m : Machine) : Prop where
  left : now.left = m.left
  stride : now.stride = stride w bits m.pass
  narrow : across w m.pass ≤ 8192
  tall : m.pass.row < m.pass.down
  row : now.row = m.window.row
  out : now.out = m.window.data.length
  inside : m.window.row ≤ m.window.data.length
  gone : now.gone ≤ parts.flatten.length
  data : m.window.data = parts.flatten.drop now.gone
  y : now.y = m.ring.y
  newest : now.newest = m.ring.newest
  waiting : now.waiting = m.ring.waiting
  again : now.again = m.ring.again
  pass : now.pass ≤ 6
  later : ∃ skipped, m.later = skipped ++ (passes interlaced).drop (now.pass + 1) ∧ ∀ q ∈ skipped, lines w h q = 0
  budget : now.gone + now.row + m.left + used w h bits m.later ≤ used w h bits (passes interlaced)

theorem lines_le (high : h ≤ 8192) {p : Pass} (inside : p.row < p.down) : lines w h p ≤ 8192 := by
  unfold lines
  split
  · exact Nat.zero_le _
  · have := across_le high ⟨p.column, p.row, p.right, p.down⟩ (Nat.lt_of_le_of_lt (Nat.zero_le _) inside)
    exact this

/-- The numbers of the ring stay small, on a canvas because of the height. -/
theorem ring_small {plain direct : Bool} {ps : List Pass} {parts : Parts} {m : Machine} (high : h ≤ 8192)
    (tall : m.pass.row < m.pass.down) (run : Machine.Run w h bits plain direct ps parts m) :
    m.ring.y ≤ 8192 ∧ m.ring.newest ≤ 8192 ∧ m.ring.waiting ≤ 8192 ∧ m.ring.again ≤ 8192 := by
  obtain ⟨spare, r, done, gone, earlier, expected, g⟩ := Machine.good run
  have few := Nat.le_trans g.inside (lines_le (w := w) high tall)
  have storage := g.storage
  unfold Machine.Storage at storage
  split at storage
  · obtain ⟨⟨⟨waiting, again, newest⟩, _⟩, _⟩ := storage
    split at newest <;> omega
  · have := storage.bound; have := storage.room; have := storage.count
    omega

theorem used_none {qs : List Pass} (none : ∀ q ∈ qs, lines w h q = 0) (more : List Pass) :
    used w h bits (qs ++ more) = used w h bits more := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have := ih fun q hq => none q (by simp [hq])
    unfold used at this ⊢
    rw [List.cons_append, List.map_cons, List.sum_cons, none q (by simp), Nat.zero_mul, Nat.zero_add, this]

/-! ## The conditions of the steps -/

section
variable {parts : Parts} {now : PngSteps} {n : Nat} {direct ring interlaced : Int} {window : Nat → Nat}

theorem ne_zero {b : Bool} : ((b.toNat : Nat) : Int) ≠ 0 ↔ b = true := by cases b <;> simp

theorem bytes_are (pair : n = 1 ∨ n = 2) (small : now.stride ≤ 65537) :
    pngSaysBytes any s now n = n * now.stride := by
  rcases pair with rfl | rfl <;> simp [pngSaysBytes]; omega

theorem may_receive (inside : now.row ≤ now.out) (small : now.out < 2 ^ 32) (left : now.left ≤ 2 ^ 30)
    (may : pngSaysMayReceive any s now n ≠ 0) : now.out + n ≤ now.row + now.left + 305 := by
  simp only [pngSaysMayReceive, ne_zero, Bool.and_eq_true, decide_eq_true_eq] at may
  omega

theorem may_decode (inside : now.row ≤ now.out) (small : now.out < 2 ^ 32) (size : now.stride ≤ 65537)
    (newest : now.newest ≤ 8192) (may : pngSaysMayDecode any s now n direct ring ≠ 0) :
    now.again = 0 ∧ (n = 1 ∨ n = 2 ∧ direct ≠ 0) ∧ (ring ≠ 0 → now.waiting ≠ 0 → now.newest + n < 8) ∧
      n * now.stride ≤ now.out - now.row ∧ n * now.stride ≤ now.left := by
  simp only [pngSaysMayDecode, ne_zero, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    bne_eq_false_iff_eq, beq_iff_eq, bne_iff_ne] at may
  obtain ⟨⟨⟨⟨again, pair⟩, room⟩, there⟩, due⟩ := may
  have pair' : n = 1 ∨ n = 2 := pair.imp id And.left
  rw [bytes_are pair' size] at there due
  refine ⟨again, pair, fun some full => ?_, ?_, due⟩
  · rcases room with (none | empty) | room
    · exact absurd none some
    · exact absurd empty full
    · omega
  · omega

/-- If the window has any byte of the stream in its place, it has all of them. -/
theorem holds_all (small : now.gone + now.out < 2 ^ 32)
    (holds : ∀ any, pngSaysHolds any s now window (byte parts (any.pngByte % 2 ^ 32).toNat) ≠ 0) {k : Nat} (inside : k < now.out) :
    window k = byte parts (now.gone + k) := by
  have here := holds ⟨(now.gone + k : Nat), 0⟩
  have place : ((now.gone + k : Nat) : Int) % 2 ^ 32 = (now.gone + k : Nat) := by omega
  simp only [pngSaysHolds, place, Int.toNat_natCast, ne_zero, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at here
  rw [show (now.gone + k + (2 ^ 32 - now.gone)) % 2 ^ 32 = k by omega] at here
  exact here.resolve_left (by omega)

theorem may_copy (inside : now.row ≤ now.out) (small : now.out < 2 ^ 32) (may : pngSaysMayCopy any s now ring ≠ 0) :
    ring ≠ 0 ∧ now.stride ≤ now.out - now.row ∧ now.stride ≤ now.left := by
  simp only [pngSaysMayCopy, ne_zero, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at may
  omega

theorem same_all (size : 0 < now.stride) (small : now.row + now.stride < 2 ^ 32)
    (same : ∀ any, pngSaysSame any s now window ≠ 0) :
    now.y ≠ 0 ∧ ((window now.row = 2 ∧ ∀ k, k < now.stride - 1 → window (now.row + 1 + k) = 0) ∨
      (window now.row ≤ 1 ∧ now.stride ≤ now.row ∧ ∀ k, k < now.stride → window (now.row + k) = window (now.row - now.stride + k))) := by
  have after : now.y ≠ 0 := by
    intro zero
    exact same default (by simp [pngSaysSame, zero])
  refine ⟨after, ?_⟩
  by_cases up : window now.row = 2
  · refine .inl ⟨up, fun k less => ?_⟩
    have here := same ⟨0, k⟩
    have place : (((k : Nat) : Int) % 2 ^ 32).toNat = k := by omega
    simp only [pngSaysSame, place, Bool.not_eq_true', bne_eq_false_iff_eq, after, up, beq_self_eq_true, ite_true, ite_false,
      ne_zero, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at here
    rw [show ((now.row + 1) % 2 ^ 32 + k) % 2 ^ 32 = now.row + 1 + k by omega] at here
    have := here.resolve_left (by omega)
    omega
  · have here (k : Nat) (less : k < now.stride) := same ⟨0, k⟩
    have place (k : Nat) (less : k < now.stride) : (((k : Nat) : Int) % 2 ^ 32).toNat = k := by omega
    simp only [pngSaysSame, Bool.not_eq_true', bne_eq_false_iff_eq, after, up, beq_iff_eq, ite_false,
      ne_zero, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at here
    have first := here 0 size
    refine .inr ⟨first.1.1, first.1.2, fun k less => ?_⟩
    have last := (here k less).2
    rw [place k less] at last
    have last := last.resolve_left (by omega)
    rw [show (now.row + k) % 2 ^ 32 = now.row + k by omega,
      show ((now.row + (2 ^ 32 - now.stride)) % 2 ^ 32 + k) % 2 ^ 32 = now.row - now.stride + k by omega] at last
    exact last

theorem may_next (may : pngSaysMayNext any s now interlaced ≠ 0) :
    interlaced ≠ 0 ∧ now.left = 0 ∧ now.waiting = 0 ∧ now.again = 0 ∧ now.pass < 6 := by
  simp only [pngSaysMayNext, ne_zero, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true', bne_eq_false_iff_eq] at may
  omega

theorem is_done (may : pngSaysDone any s now ring interlaced ≠ 0) :
    now.left < now.stride ∧ (ring = 0 ∨ now.left ≠ 0 ∨ (now.waiting = 0 ∧ now.again = 0 ∧ (interlaced = 0 ∨ now.pass = 6))) := by
  simp only [pngSaysDone, ne_zero, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true', bne_eq_false_iff_eq, beq_iff_eq] at may
  omega

end

/-! ## The same numbers -/

section
variable {parts : Parts} {now : PngSteps} {m : Machine} {interlaced : Bool}

/-- The bounds that the arithmetic in 32 bits needs -/
theorem Agree.bounds (agree : Agree w h bits interlaced parts now m) (wide : w ≤ 8192) (high : h ≤ 8192) (deep : bits ≤ 64) :
    now.gone + now.row + now.left ≤ 2 ^ 30 ∧ now.stride ≤ 65537 ∧ 0 < now.stride ∧ now.row ≤ now.out ∧
      now.gone + now.out = parts.flatten.length := by
  have total := used_small wide high deep interlaced
  have budget := agree.budget
  have left := agree.left
  have size := stride_small deep agree.narrow
  have pos := Machine.stride_pos w bits m.pass
  have := agree.stride; have := agree.row; have := agree.out; have := agree.inside; have := agree.gone
  have : m.window.data.length = parts.flatten.length - now.gone := by rw [agree.data, List.length_drop]
  omega

theorem Agree.receive {any : Any} {s : State} (agree : Agree w h bits interlaced parts now m) (part : List UInt8)
    (small : now.out + part.length < 2 ^ 32) :
    Agree w h bits interlaced (parts ++ [part]) (pngSaysReceive any s now part.length) (m.receive part) := by
  have gone := agree.gone
  exact { agree with
    out := by
      change (now.out + part.length) % 2 ^ 32 = (m.window.data ++ part).length
      rw [List.length_append, ← agree.out]; omega
    inside := by
      change m.window.row ≤ (m.window.data ++ part).length
      rw [List.length_append]; have := agree.inside; omega
    gone := by
      change now.gone ≤ (parts ++ [part]).flatten.length
      simp only [List.flatten_append, List.length_append]; omega
    data := by
      change m.window.data ++ part = (parts ++ [part]).flatten.drop now.gone
      rw [List.flatten_append, List.drop_append_of_le_length gone, agree.data]; simp }

theorem Agree.slid (agree : Agree w h bits interlaced parts now m) (n : Nat) (bound : n ≤ m.window.row) :
    Agree w h bits interlaced parts { now with row := now.row - n, out := now.out - n, gone := now.gone + n }
      { m with window := m.window.slide n } := by
  have gone := agree.gone; have inside := agree.inside; have row := agree.row; have out := agree.out; have budget := agree.budget
  have size : m.window.data.length = parts.flatten.length - now.gone := by rw [agree.data, List.length_drop]
  exact { agree with
    row := by change now.row - n = m.window.row - n; rw [row]
    out := by change now.out - n = (m.window.data.drop n).length; rw [List.length_drop, out]
    inside := by change m.window.row - n ≤ (m.window.data.drop n).length; rw [List.length_drop]; omega
    gone := by change now.gone + n ≤ _; omega
    data := by change m.window.data.drop n = _; rw [agree.data, List.drop_drop]
    budget := by
      change now.gone + n + (now.row - n) + m.left + used w h bits m.later ≤ _
      omega }

/-- The C program slides by as much as the machine. -/
theorem slides {any : Any} {s : State} (agree : Agree w h bits interlaced parts now m) (small : parts.flatten.length < 2 ^ 32) :
    pngSaysSlide any s now = { now with
      row := now.row - m.window.skip, out := now.out - m.window.skip, gone := now.gone + m.window.skip } := by
  have gone := agree.gone; have inside := agree.inside; have row := agree.row; have out := agree.out
  have size : m.window.data.length = parts.flatten.length - now.gone := by rw [agree.data, List.length_drop]
  have skipped : (if (if now.out < 32768 then 0 else (now.out + (2 ^ 32 - 32768)) % 2 ^ 32) < now.row then
      (if now.out < 32768 then 0 else (now.out + (2 ^ 32 - 32768)) % 2 ^ 32) else now.row) = m.window.skip := by
    unfold Window.skip; split <;> split <;> omega
  have bound : m.window.skip ≤ m.window.row := Nat.min_le_right _ _
  simp only [pngSaysSlide, decide_eq_true_eq, skipped, PngSteps.mk.injEq, true_and, and_true]
  omega

theorem Agree.slide {any : Any} {s : State} (agree : Agree w h bits interlaced parts now m)
    (small : parts.flatten.length < 2 ^ 32) :
    Agree w h bits interlaced parts (pngSaysSlide any s now) m.slide := by
  rw [slides agree small]
  exact agree.slid _ (Nat.min_le_right _ _)

theorem slot_is {any : Any} {s : State} {direct : Int} (agree : Agree w h bits interlaced parts now m) (small : now.newest ≤ 8192) :
    pngSaysSlot any s now direct = m.ring.next (decide (direct ≠ 0)) := by
  simp only [pngSaysSlot, Ring.next, agree.waiting, agree.newest, bne_iff_ne, beq_iff_eq, decide_eq_true_eq]
  have := agree.newest
  split
  · omega
  · split
    · rfl
    · omega

theorem Agree.decode {any : Any} {s : State} {n : Nat} {direct : Int} (agree : Agree w h bits interlaced parts now m)
    (wide : w ≤ 8192) (high : h ≤ 8192) (deep : bits ≤ 64) (pair : n = 1 ∨ n = 2) (newest : now.newest ≤ 8192)
    (waiting : now.waiting ≤ 8192) (y : now.y ≤ 8192) (there : n * now.stride ≤ now.out - now.row) (due : n * now.stride ≤ now.left) :
    Agree w h bits interlaced parts (pngSaysDecode any s now n direct) (m.decode w bits (decide (direct ≠ 0)) n) := by
  obtain ⟨total, size, pos, inside, all⟩ := agree.bounds wide high deep
  have slot := slot_is (any := any) (s := s) (direct := direct) agree newest
  have small : pngSaysSlot any s now direct ≤ 8193 := by
    unfold pngSaysSlot
    split
    · omega
    · split
      · split <;> omega
      · omega
  have row := agree.row; have left := agree.left; have out := agree.out; have budget := agree.budget
  have cost : n * now.stride = n * Places.stride w bits m.pass := by rw [agree.stride]
  exact { agree with
    left := by
      change (now.left + (2 ^ 32 - pngSaysBytes any s now n)) % 2 ^ 32 = m.left - n * Places.stride w bits m.pass
      rw [bytes_are pair size]; omega
    row := by
      change (now.row + pngSaysBytes any s now n) % 2 ^ 32 = m.window.row + n * Places.stride w bits m.pass
      rw [bytes_are pair size]; omega
    inside := by
      change m.window.row + n * Places.stride w bits m.pass ≤ m.window.data.length
      omega
    y := by change (now.y + n) % 2 ^ 32 = m.ring.y + n; rw [← agree.y]; omega
    newest := by
      change ((pngSaysSlot any s now direct + n) % 2 ^ 32 + (2 ^ 32 - 1)) % 2 ^ 32 = m.ring.next _ + n - 1
      rw [← slot]; omega
    waiting := by change (now.waiting + n) % 2 ^ 32 = m.ring.waiting + n; rw [← agree.waiting]; omega
    budget := by
      change now.gone + (now.row + pngSaysBytes any s now n) % 2 ^ 32 + (m.left - n * Places.stride w bits m.pass) + used w h bits m.later ≤ _
      rw [bytes_are pair size]; omega }

theorem Agree.copy {any : Any} {s : State} (agree : Agree w h bits interlaced parts now m)
    (wide : w ≤ 8192) (high : h ≤ 8192) (deep : bits ≤ 64) (again : now.again ≤ 8192) (y : now.y ≤ 8192)
    (there : now.stride ≤ now.out - now.row) (due : now.stride ≤ now.left) :
    Agree w h bits interlaced parts (pngSaysCopy any s now) (m.copy w bits) := by
  obtain ⟨total, size, pos, inside, all⟩ := agree.bounds wide high deep
  have row := agree.row; have left := agree.left; have out := agree.out; have budget := agree.budget; have stride := agree.stride
  exact { agree with
    left := by change (now.left + (2 ^ 32 - now.stride)) % 2 ^ 32 = m.left - Places.stride w bits m.pass; omega
    row := by change (now.row + now.stride) % 2 ^ 32 = m.window.row + Places.stride w bits m.pass; omega
    inside := by change m.window.row + Places.stride w bits m.pass ≤ m.window.data.length; omega
    y := by change (now.y + 1) % 2 ^ 32 = m.ring.y + 1; rw [← agree.y]; omega
    again := by change (now.again + 1) % 2 ^ 32 = m.ring.again + 1; rw [← agree.again]; omega
    budget := by
      change now.gone + (now.row + now.stride) % 2 ^ 32 + (m.left - Places.stride w bits m.pass) + used w h bits m.later ≤ _
      omega }

/-- The bytes at the row cursor, from which decode_rows() makes the next rows, are those from which
    the machine does. CBMC proves `holds` where it is called. -/
theorem Agree.reads {s : State} {window : Nat → Nat} (agree : Agree w h bits interlaced parts now m)
    (wide : w ≤ 8192) (high : h ≤ 8192) (deep : bits ≤ 64) (small : parts.flatten.length < 2 ^ 32)
    (holds : ∀ any, pngSaysHolds any s now window (byte parts (any.pngByte % 2 ^ 32).toNat) ≠ 0) {k : Nat}
    (there : k < now.out - now.row) : ∃ b, m.pending[k]? = some b ∧ window (now.row + k) = b.toNat := by
  obtain ⟨total, size, pos, inside, all⟩ := agree.bounds wide high deep
  have arrived : now.gone + (now.row + k) < parts.flatten.length := by omega
  refine ⟨parts.flatten[now.gone + (now.row + k)], ?_, ?_⟩
  · rw [Machine.pending, agree.data, List.getElem?_drop, List.getElem?_drop, ← agree.row, List.getElem?_eq_getElem arrived]
  · rw [holds_all (by omega) holds (by omega), byte, List.getD, List.getElem?_eq_getElem arrived]; rfl

/-- What the C program compares is what the machine wants to know. -/
theorem Agree.same {s : State} {window : Nat → Nat} (agree : Agree w h bits interlaced parts now m)
    (wide : w ≤ 8192) (high : h ≤ 8192) (deep : bits ≤ 64) (small : parts.flatten.length < 2 ^ 32)
    (there : now.stride ≤ now.out - now.row)
    (holds : ∀ any, pngSaysHolds any s now window (byte parts (any.pngByte % 2 ^ 32).toNat) ≠ 0)
    (same : ∀ any, pngSaysSame any s now window ≠ 0) : m.same w bits := by
  obtain ⟨total, size, pos, inside, all⟩ := agree.bounds wide high deep
  obtain ⟨after, choice⟩ := same_all pos (by omega) same
  have row := agree.row; have out := agree.out
  have value (k : Nat) (less : k < now.out) : ∃ b, m.window.data[k]? = some b ∧ window k = b.toNat := by
    have inside : now.gone + k < parts.flatten.length := by omega
    refine ⟨parts.flatten[now.gone + k], ?_, ?_⟩
    · rw [agree.data, List.getElem?_drop, List.getElem?_eq_getElem inside]
    · rw [holds_all (by omega) holds less, byte, List.getD, List.getElem?_eq_getElem inside]; rfl
  have first : ((m.pending.take (Places.stride w bits m.pass)).headD 0).toNat = window now.row := by
    obtain ⟨b, at_, eq⟩ := value now.row (by omega)
    rw [eq, List.headD_eq_head?_getD, List.head?_eq_getElem?, List.getElem?_take_of_lt (by rw [← agree.stride]; exact pos),
      Machine.pending, List.getElem?_drop, Nat.add_zero, ← row, at_]; rfl
  have length : (m.pending.take (Places.stride w bits m.pass)).length = now.stride := by
    rw [List.length_take, Machine.pending, List.length_drop, ← agree.stride]; omega
  refine ⟨by have := agree.y; omega, ?_⟩
  rcases choice with ⟨up, zeros⟩ | ⟨plain, kept, equal⟩
  · refine .inl ⟨?_, ?_⟩
    · exact UInt8.toNat_inj.mp (first.trans up)
    · apply List.ext_getElem?
      intro k
      rw [List.getElem?_tail]
      by_cases less : k < now.stride - 1
      · obtain ⟨b, at_, eq⟩ := value (now.row + 1 + k) (by omega)
        rw [zeros k less] at eq
        rw [List.getElem?_replicate, ← agree.stride, ite_eq_left less, List.getElem?_take_of_lt (by omega), Machine.pending,
          List.getElem?_drop, ← row, show now.row + (k + 1) = now.row + 1 + k by omega, at_]
        congr 1
        exact UInt8.toNat_inj.mp eq.symm
      · rw [List.getElem?_eq_none (by rw [length]; omega),
          List.getElem?_eq_none (by rw [List.length_replicate, ← agree.stride]; omega)]
  · refine .inr ⟨by rw [first]; exact plain, by rw [← agree.stride, ← row]; exact kept, ?_⟩
    rw [← agree.stride] at length ⊢
    apply List.ext_getElem?
    intro k
    by_cases less : k < now.stride
    · obtain ⟨a, at_, one⟩ := value (now.row + k) (by omega)
      obtain ⟨b, before, two⟩ := value (now.row - now.stride + k) (by omega)
      rw [List.getElem?_take_of_lt less, List.getElem?_take_of_lt less, Machine.pending, List.getElem?_drop, List.getElem?_drop, ← row,
        at_, before]
      congr 1
      exact UInt8.toNat_inj.mp (one.symm.trans ((equal k less).trans two))
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]

end

/-! ## Every step is one of the machine -/

variable {depth step interlaced direct ring : Int}

theorem begins {any : Any} {s : State} (wide : w ≤ 8192) (high : h ≤ 8192) (some : 0 < w ∧ 0 < h) (kind : Kind depth step bits) :
    ∃ m, Machine.Run w h bits (decide (ring = 0)) (decide (direct ≠ 0)) (passes (decide (interlaced ≠ 0))) [] m ∧
      Agree w h bits (decide (interlaced ≠ 0)) [] (pngSaysStart any s w h depth step interlaced) m ∧
      m.out = [] ∧ passes (decide (interlaced ≠ 0)) = m.pass :: m.later := by
  have deep := kind.small
  have start (p : Pass) (later : List Pass) (all : passes (decide (interlaced ≠ 0)) = p :: later) (first : p.row = 0 ∧ p.column = 0)
      (steps : 0 < p.right ∧ 0 < p.down) (i : Nat) (few : i ≤ 6)
      (rest : later = (passes (decide (interlaced ≠ 0))).drop (i + 1))
      (numbers : pngSaysStart any s w h depth step interlaced =
        ⟨i, lines w h p * stride w bits p, stride w bits p, 0, 0, 0, 0, 7, 0, 0⟩) :
      ∃ m, Machine.Run w h bits (decide (ring = 0)) (decide (direct ≠ 0)) (passes (decide (interlaced ≠ 0))) [] m ∧
        Agree w h bits (decide (interlaced ≠ 0)) [] (pngSaysStart any s w h depth step interlaced) m ∧
        m.out = [] ∧ passes (decide (interlaced ≠ 0)) = m.pass :: m.later := by
    have columns : 0 < across w p := by unfold across; rw [first.2]; exact Nat.div_pos (by omega) steps.1
    have rows : 0 < down h p := by unfold down; rw [first.1]; exact Nat.div_pos (by omega) steps.2
    have some : 0 < lines w h p := by unfold lines; rw [ite_eq_right (by omega)]; exact rows
    refine ⟨_, .begin .empty (fun _ => .empty) all some, ?_, rfl, all⟩
    rw [numbers]
    exact { left := rfl, stride := rfl, narrow := across_le wide p steps.1, tall := by change p.row < p.down; rw [first.1]; exact steps.2, row := rfl, out := rfl, inside := Nat.le_refl _,
            gone := Nat.le_refl _, data := rfl, y := rfl, newest := rfl, waiting := rfl, again := rfl, pass := few,
            later := ⟨[], rest, by simp⟩,
            budget := by rw [all]; simp [Machine.begin, used] }
  by_cases plain : interlaced = 0
  · refine start ⟨0, 0, 1, 1⟩ [] (by simp [passes, plain]) ⟨rfl, rfl⟩ (by decide) 6 (by decide) (by simp [passes, plain]) ?_
    have columns : across w ⟨0, 0, 1, 1⟩ = w := by simp [across]
    have rows : lines w h ⟨0, 0, 1, 1⟩ = h := by simp [lines, down, columns]; omega
    have size := stride_small (w := w) (bits := bits) (p := ⟨0, 0, 1, 1⟩) deep (by rw [columns]; exact wide)
    simp only [pngSaysStart, plain, bne_self_eq_false, Bool.false_eq_true, ite_false, width kind wide]
    rw [show 1 + (w * bits + 7) / 8 = stride w bits ⟨0, 0, 1, 1⟩ by unfold stride; rw [columns],
      whole high (Machine.stride_pos ..) size, rows]
  · refine start ⟨0, 0, 8, 8⟩ ((passes true).drop 1) (by simp [passes, plain]) ⟨rfl, rfl⟩ (by decide) 0 (by decide) (by simp [plain]) ?_
    have narrow : across w ⟨0, 0, 8, 8⟩ ≤ 8192 := across_le wide _ (by decide)
    have low : down h ⟨0, 0, 8, 8⟩ ≤ 8192 := across_le high ⟨0, 0, 8, 8⟩ (by decide)
    have rows : lines w h ⟨0, 0, 8, 8⟩ = down h ⟨0, 0, 8, 8⟩ := by
      unfold lines; rw [ite_eq_right]; simp only [across]; omega
    have some : (interlaced != 0) = true := by simp [plain]
    simp only [pngSaysStart, some, ite_true, count wide (show 0 < 8 by decide) (Nat.le_refl 8), count high (show 0 < 8 by decide) (Nat.le_refl 8)]
    change PngSteps.mk _ ((((down h ⟨0, 0, 8, 8⟩ * ((pngSaysStride any s depth step (across w ⟨0, 0, 8, 8⟩) + _) % _)) % _) + down h ⟨0, 0, 8, 8⟩) % _)
      (pngSaysStride any s depth step (across w ⟨0, 0, 8, 8⟩)) _ _ _ _ _ _ _ = _
    rw [width kind narrow]
    change PngSteps.mk _ ((((down h ⟨0, 0, 8, 8⟩ * ((stride w bits ⟨0, 0, 8, 8⟩ + _) % _)) % _) + _) % _) (stride w bits ⟨0, 0, 8, 8⟩) _ _ _ _ _ _ _ = _
    rw [whole low (Machine.stride_pos ..) (stride_small deep narrow), rows]

/-- Going on to the next pass is a step of the machine, or none if that pass has no pixels. -/
theorem goes_on {any : Any} {s : State} {parts : Parts} {now : PngSteps} {m : Machine} (wide : w ≤ 8192) (high : h ≤ 8192)
    (kind : Kind depth step bits) (places : interlaced ≠ 0 → ring ≠ 0)
    (run : Machine.Run w h bits (decide (ring = 0)) (decide (direct ≠ 0)) (passes (decide (interlaced ≠ 0))) parts m)
    (agree : Agree w h bits (decide (interlaced ≠ 0)) parts now m) (may : pngSaysMayNext any s now interlaced ≠ 0) :
    ∃ m', Machine.Run w h bits (decide (ring = 0)) (decide (direct ≠ 0)) (passes (decide (interlaced ≠ 0))) parts m' ∧
      Agree w h bits (decide (interlaced ≠ 0)) parts (pngSaysNext any s now w h depth step) m' ∧
      (m' = m ∧ m.left = 0 ∧ m.ring.waiting = 0 ∧ m.ring.again = 0 ∨
        ∃ later, m' = m.next w h bits (shape (pngSaysPass any s (now.pass + 1))) later) := by
  have deep := kind.small
  obtain ⟨lace, over, empty, none, more⟩ := may_next may
  have mode : decide (interlaced ≠ 0) = true := by simp [lace]
  rw [mode] at run agree ⊢
  have number : (now.pass + 1) % 2 ^ 32 = now.pass + 1 := by omega
  obtain ⟨skipped, order, without⟩ := agree.later
  rw [passes_from (any := any) (s := s) (show now.pass + 1 < 7 by omega)] at order
  obtain ⟨down', right, low, short⟩ := shape_inside (any := any) (s := s) (show now.pass + 1 < 7 by omega)
  generalize shapeEq : pngSaysPass any s (now.pass + 1) = q at order down' right low short
  have columns : pngSaysCount any s w q.column q.right = across w (shape q) := count wide right short
  have rows : pngSaysCount any s h q.row q.down = down h (shape q) := count high down' low
  have narrow : across w (shape q) ≤ 8192 := across_le wide _ (Nat.lt_of_le_of_lt (Nat.zero_le _) right)
  have few : down h (shape q) ≤ 8192 := across_le high ⟨q.column, q.row, q.right, q.down⟩ (Nat.lt_of_le_of_lt (Nat.zero_le _) down')
  simp only [pngSaysNext, number, shapeEq, columns, rows, Bool.or_eq_true, Bool.not_eq_true', bne_eq_false_iff_eq]
  split
  · next zero =>
    have nothing : lines w h (shape q) = 0 := by
      unfold lines; split
      · rfl
      · rcases zero with zero | zero
        · contradiction
        · exact zero
    refine ⟨m, run, { agree with pass := by change now.pass + 1 ≤ 6; omega, later := ⟨skipped ++ [shape q], ?_, ?_⟩ },
      .inl ⟨rfl, by rw [← agree.left]; exact over, by rw [← agree.waiting]; exact empty, by rw [← agree.again]; exact none⟩⟩
    · rw [order]; simp
    · intro p hp
      rcases List.mem_append.mp hp with old | new
      · exact without p old
      · rw [List.mem_singleton.mp new]; exact nothing
  · next both =>
    have rows' : lines w h (shape q) = down h (shape q) := by unfold lines; rw [ite_eq_right (by omega)]
    have zero : m.left = 0 := by rw [← agree.left]; exact over
    refine ⟨_, .next skipped run (by simp [places lace]) zero ⟨by rw [← agree.waiting]; exact empty, by rw [← agree.again]; exact none⟩
      order without (by omega), ?_, .inr ⟨_, rfl⟩⟩
    have size := width (any := any) (s := s) kind narrow
    change pngSaysStride any s depth step (across w (shape q)) = stride w bits (shape q) at size
    have cost := whole few (Machine.stride_pos w bits (shape q)) (stride_small deep narrow)
    rw [size, cost]
    exact { left := by change _ = lines w h (shape q) * _; rw [rows'], stride := rfl, narrow := narrow, tall := down', row := agree.row,
            out := agree.out, inside := agree.inside, gone := agree.gone, data := agree.data, y := rfl, newest := agree.newest,
            waiting := empty, again := none, pass := by change now.pass + 1 ≤ 6; omega,
            later := ⟨[], rfl, by simp⟩,
            budget := by
              have budget := agree.budget
              rw [order, used_none without, zero] at budget
              change _ + _ + _ + (lines w h (shape q) * stride w bits (shape q) + used w h bits ((passes true).drop (now.pass + 1 + 1))) ≤ _ at budget
              change now.gone + now.row + lines w h (shape q) * stride w bits (shape q) + used w h bits ((passes true).drop (now.pass + 1 + 1)) ≤ _
              omega }

theorem follows_bounded {s : State} {parts : Parts} {now : PngSteps} (wide : w ≤ 8192) (high : h ≤ 8192) (some : 0 < w ∧ 0 < h)
    (kind : Kind depth step bits) (places : interlaced ≠ 0 → ring ≠ 0)
    (does : Does s w h depth step interlaced direct ring parts now) :
    ∃ m, Machine.Run w h bits (decide (ring = 0)) (decide (direct ≠ 0)) (passes (decide (interlaced ≠ 0))) parts m ∧
      Agree w h bits (decide (interlaced ≠ 0)) parts now m ∧ parts.flatten.length ≤ 2 ^ 30 + 305 := by
  have deep := kind.small
  induction does with
  | start any =>
    obtain ⟨m, run, agree, _⟩ := begins wide high some kind
    exact ⟨m, run, agree, by simp⟩
  | receive any part does may ih =>
    obtain ⟨m, run, agree, before⟩ := ih
    obtain ⟨sum, size, pos, inside, all⟩ := agree.bounds wide high deep
    have := may_receive inside (by omega) (by omega) may
    refine ⟨_, .receive part run, agree.receive part (by omega), ?_⟩
    simp only [List.flatten_append, List.length_append, List.flatten_cons, List.flatten_nil, List.append_nil]; omega
  | slide any does ih =>
    obtain ⟨m, run, agree, before⟩ := ih
    exact ⟨_, .slide run, agree.slide (by omega), before⟩
  | decode any n does may ih =>
    obtain ⟨m, run, agree, before⟩ := ih
    obtain ⟨sum, size, pos, inside, all⟩ := agree.bounds wide high deep
    obtain ⟨y, newest, waiting, again⟩ := ring_small high agree.tall run
    rw [← agree.y] at y; rw [← agree.newest] at newest; rw [← agree.waiting] at waiting
    obtain ⟨none, pair, room, there, due⟩ := may_decode inside (by omega) size newest may
    refine ⟨_, .decode run ?_ ?_ ?_, agree.decode wide high deep (pair.imp id And.left) newest waiting y there due, before⟩
    · refine ⟨by rw [← agree.again]; exact none, by simpa using pair, fun ring full => ?_⟩
      rw [← agree.newest]
      exact room (by simpa using ring) (by rw [agree.waiting]; exact full)
    · rw [Machine.pending, List.length_drop, ← agree.stride, ← agree.row, ← agree.out]; exact there
    · rw [← agree.stride, ← agree.left]; exact due
  | copy any window does may holds same ih =>
    obtain ⟨m, run, agree, before⟩ := ih
    obtain ⟨sum, size, pos, inside, all⟩ := agree.bounds wide high deep
    obtain ⟨y, newest, waiting, again⟩ := ring_small high agree.tall run
    rw [← agree.y] at y; rw [← agree.again] at again
    obtain ⟨has, there, due⟩ := may_copy inside (by omega) may
    refine ⟨_, .copy run (by simp [has]) ?_ ?_ (agree.same wide high deep (by omega) there holds same), agree.copy wide high deep again y there due, before⟩
    · rw [Machine.pending, List.length_drop, ← agree.stride, ← agree.row, ← agree.out]; exact there
    · rw [← agree.stride, ← agree.left]; exact due
  | take any does has ih =>
    obtain ⟨m, run, agree, before⟩ := ih
    exact ⟨_, .take run (by simp [has]), { agree with waiting := rfl, again := rfl }, before⟩
  | next any does may ih =>
    obtain ⟨m, run, agree, before⟩ := ih
    obtain ⟨_, run', agree', _⟩ := goes_on wide high kind places run agree may
    exact ⟨_, run', agree', before⟩

/-- For all that the C program can do there is a run of the machine with the same numbers. -/
theorem follows {s : State} {parts : Parts} {now : PngSteps} (wide : w ≤ 8192) (high : h ≤ 8192) (some : 0 < w ∧ 0 < h)
    (kind : Kind depth step bits) (places : interlaced ≠ 0 → ring ≠ 0)
    (does : Does s w h depth step interlaced direct ring parts now) :
    ∃ m, Machine.Run w h bits (decide (ring = 0)) (decide (direct ≠ 0)) (passes (decide (interlaced ≠ 0))) parts m ∧
      Agree w h bits (decide (interlaced ≠ 0)) parts now m := by
  obtain ⟨m, run, agree, _⟩ := follows_bounded wide high some kind places does
  exact ⟨m, run, agree⟩

/-- When the C program says that no row is left, the machine has finished. -/
theorem finishes {any : Any} {s : State} {parts : Parts} {now : PngSteps} {m : Machine} (places : interlaced ≠ 0 → ring ≠ 0)
    (run : Machine.Run w h bits (decide (ring = 0)) (decide (direct ≠ 0)) (passes (decide (interlaced ≠ 0))) parts m)
    (agree : Agree w h bits (decide (interlaced ≠ 0)) parts now m) (done : pngSaysDone any s now ring interlaced ≠ 0) :
    m.finished w h bits (decide (ring = 0)) := by
  obtain ⟨over, rest⟩ := is_done done
  rw [agree.left, agree.stride] at over
  have zero : now.left = 0 := by
    obtain ⟨_, _, _, _, _, _, g⟩ := Machine.good run
    rw [g.left] at over
    have : lines w h m.pass - m.ring.y = 0 :=
      Nat.lt_one_iff.mp (Nat.lt_of_mul_lt_mul_right (by simpa using over : _ * stride w bits m.pass < 1 * stride w bits m.pass))
    rw [agree.left, g.left, this, Nat.zero_mul]
  obtain ⟨skipped, order, without⟩ := agree.later
  refine ⟨over, fun q hq => ?_, fun some => ?_⟩
  · have last : (passes (decide (interlaced ≠ 0))).drop (now.pass + 1) = [] := by
      apply List.drop_of_length_le
      by_cases plain : interlaced = 0
      · simp [plain, passes]
      · have := places plain
        have : now.pass = 6 := by omega
        simp [plain, passes, this]
    rw [order, last, List.append_nil] at hq
    exact without q hq
  · have has : ring ≠ 0 := by simpa using some
    rw [← agree.waiting, ← agree.again]
    omega

/-- For every valid PNG image, in whatever pieces its data arrives: if the C program only takes the
    steps that it allows, until it says that no row is left, there is a run of the machine with the
    same numbers, in which each pixel is delivered once, and is the one of the definition. -/
theorem complete {any : Any} {s : State} {parts : Parts} {now : PngSteps} {l : Look} {compressed data : File} {stop : Nat}
    {image : Image} (resizing : Bool) (wide : w ≤ 8192) (high : h ≤ 8192) (some : 0 < w ∧ 0 < h)
    (known : ∃ n depths, (n, l.header.type, depths) ∈ colorTypes ∧ l.header.depth ∈ depths)
    (inflated : inflate compressed 0 = .ok (data, stop)) (before : parts.flatten <+: data.data.toList)
    (ok : l.image w h compressed = .ok image) (mode : l.header.interlaced = decide (interlaced ≠ 0))
    (places : interlaced ≠ 0 → ring ≠ 0)
    (does : Does s w h l.header.depth ((l.header.type.samples * l.header.depth + 7) / 8 : Nat) interlaced direct ring parts now)
    (done : pngSaysDone any s now ring interlaced ≠ 0) :
    ∃ m, Machine.Run w h (l.header.type.samples * l.header.depth) (decide (ring = 0)) (decide (direct ≠ 0))
        (passes l.header.interlaced) parts m ∧
      Agree w h (l.header.type.samples * l.header.depth) l.header.interlaced parts now m ∧
      (∀ x y, x < w → y < h →
        ((m.result (decide (ring = 0))).filter (writesAt ⟨w, h, l.header.interlaced, resizing⟩ x y)).length = 1) ∧
      display ⟨w, h, l.header.interlaced, resizing⟩ l (m.result (decide (ring = 0))) = image := by
  obtain ⟨m, run, agree⟩ := follows wide high some (kinds known) places does
  have over := finishes places run agree done
  rw [← mode] at run agree
  exact ⟨m, run, agree, Machine.complete resizing inflated before ok run over⟩

/-- info: 'Kotsubu.Spec.Png.Same.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms complete

end Kotsubu.Spec.Png.Same
