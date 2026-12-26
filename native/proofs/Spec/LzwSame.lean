import Spec.LzwPlaces
import Spec.GifPlaces
import Spec.LzwFollowed

/-! # The program in C that follows our LZW reader is the one in Lean

LzwFollowed.lean is a translation of the program in native/proofs/memory/lzw.h. Here, it reads the
same codes as `Places.step`, and joins the same sub-blocks as `Join.step`.

The C program takes turns: it joins a few sub-blocks and forgets the bytes that it has read, so it only
has some bytes of the data at any time. `Has` says which. The proofs of the C code make sure of that
before each code. -/

namespace Kotsubu.Spec.Places.Same

def statusOf : Status → Int
  | .running => 0
  | .complete => 1
  | .short => 2
  | .wrong => 3

/-- A code with a string -/
def Valid (bits : Nat) (t : State) (c : Nat) : Prop := c ≤ t.n ∧ (c < 2 ^ bits ∨ 2 ^ bits + 2 ≤ c)

/-- Both programs know the same. The C program only knows the source of one pixel, which can be any. -/
structure Agree (any : Followed.Any) (bits count : Nat) (s : Followed.State) (t : State) : Prop where
  status : s.said.status = statusOf t.status
  clear : s.said.clear = 2 ^ bits
  first : s.said.first = bits + 1
  «end» : s.said.«end» = front + count
  bit : s.said.bit = t.bit
  n : s.said.n = t.n
  w : s.said.w = t.w
  to : s.said.to = t.to
  strings : ∀ c, Valid bits t c → s.saidStart c = t.start c ∧ s.saidLength c = t.length c
  source : ∀ p : Nat, any.pixel = p → front ≤ p → p < t.to → s.said.source = t.source p

/-- The C program has the bytes behind `gone`, up to all that it has joined. These are enough for the next code, or there are no more. -/
structure Has (data : File) (s : Followed.State) : Prop where
  size : s.said.size ≤ data.size
  gone : 8 * s.said.gone ≤ s.said.bit
  window : s.said.size - s.said.gone ≤ 2 ^ 16
  bytes : ∀ i, s.said.gone ≤ i → i < s.said.size → s.lzwFlat (i - s.said.gone) = at0 data i
  small : ∀ i, s.lzwFlat i < 256
  ready : s.said.bit + s.said.w ≤ 8 * s.said.size ∨ s.said.size = data.size

/-- The numbers are far from 2^32. -/
structure Small (bits : Nat) (data : File) (count : Nat) (t : State) : Prop where
  size : data.size ≤ 2 ^ 30
  width : 1 ≤ bits ∧ bits ≤ 8
  few : count ≤ 2 ^ 26
  bit : t.bit ≤ 8 * data.size
  n : t.n ≤ 4096 ∧ 2 ^ bits < t.n
  w : 1 ≤ t.w ∧ t.w ≤ 12
  codes : t.n ≤ 2 ^ t.w
  to : front ≤ t.to ∧ (t.status = .running → t.to < front + count)
  start : ∀ c, t.start c ≤ t.to
  length : ∀ c, c ≤ t.n → t.length c ≤ c + 1

theorem power_small (bits : Nat) (h : bits ≤ 8) : 2 ^ bits ≤ 256 := Nat.pow_le_pow_right (by omega) h

theorem begin_small (bits : Nat) (data : File) (count : Nat) (size : data.size ≤ 2 ^ 30) (h : 1 ≤ bits ∧ bits ≤ 8) (some : 0 < count) (few : count ≤ 2 ^ 26) :
    Small bits data count (begin bits) := by
  have := power_small bits h.2
  have next : 2 ^ (bits + 1) = 2 * 2 ^ bits := by omega
  have : 1 ≤ 2 ^ bits := Nat.one_le_two_pow
  constructor <;> (try simp [begin, front]) <;> try omega

theorem codeAt_less (data : File) (bit w : Nat) : codeAt data bit w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)

theorem step_small {bits : Nat} {data : File} {count : Nat} {t : State} (small : Small bits data count t) (some : 0 < count) : Small bits data count (step bits data count t) := by
  obtain ⟨size, hbits, few, bit, n, w, codes, to, start, length⟩ := small
  have p := power_small bits hbits.2
  have next : 2 ^ (bits + 1) = 2 * 2 ^ bits := by omega
  have one : 1 ≤ 2 ^ bits := Nat.one_le_two_pow
  have two : 1 ≤ 2 ^ t.w := Nat.one_le_two_pow
  unfold step
  split
  · exact ⟨size, hbits, few, bit, n, w, codes, to, start, length⟩
  split
  · exact ⟨size, hbits, few, bit, n, w, codes, ⟨to.1, by simp⟩, start, length⟩
  rename_i on more
  have on : t.status = .running := by simpa using on
  dsimp only
  split
  · exact ⟨size, hbits, few, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, to, start, fun c h => length c (by dsimp only at h; omega)⟩
  split
  · exact ⟨size, hbits, few, bit, n, w, codes, ⟨to.1, by simp⟩, start, length⟩
  split
  · exact ⟨size, hbits, few, bit, n, w, codes, ⟨to.1, by simp⟩, start, length⟩
  rename_i less
  generalize codeAt data t.bit t.w = code at *
  have long := length code (by omega)
  have double : 2 ^ (t.w + 1) = 2 * 2 ^ t.w := by omega
  refine ⟨size, hbits, few, by dsimp only; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only; split <;> omega
  · dsimp only; (repeat' split) <;> omega
  · dsimp only
    by_cases full : t.n < 4096
    · simp only [full, ite_true]
      split
      · omega
      · next h =>
        by_cases twelve : t.w < 12
        · omega
        · have : t.w = 12 := by omega
          rw [this]; omega
    · simp only [full, ite_false]
      split <;> omega
  · dsimp only
    refine ⟨by omega, ?_⟩
    split <;> simp; omega
  · intro c
    dsimp only
    have := start c
    split
    · unfold set; split <;> omega
    · omega
  · intro c h
    dsimp only at h ⊢
    split
    · next full =>
      simp only [full, ite_true] at h
      unfold set
      split
      · omega
      · exact length c (by omega)
    · next full =>
      simp only [full, ite_false] at h
      exact length c h

theorem after_small (bits : Nat) (data : File) (count : Nat) (size : data.size ≤ 2 ^ 30) (h : 1 ≤ bits ∧ bits ≤ 8) (some : 0 < count) (few : count ≤ 2 ^ 26) :
    ∀ m, Small bits data count (after bits data count m)
  | 0 => begin_small bits data count size h some few
  | m + 1 => step_small (after_small bits data count size h some few m) some

/- ---- What an `if` changes ----
Often, both states only differ in one field. -/

@[local simp] theorem if_said_of (c : Prop) [Decidable c] (a b : Followed.State) : (if c then a else b).said = if c then a.said else b.said := by split <;> rfl
@[local simp] theorem if_saidStart_of (c : Prop) [Decidable c] (a b : Followed.State) : (if c then a else b).saidStart = if c then a.saidStart else b.saidStart := by split <;> rfl
@[local simp] theorem if_saidLength_of (c : Prop) [Decidable c] (a b : Followed.State) : (if c then a else b).saidLength = if c then a.saidLength else b.saidLength := by split <;> rfl
@[local simp] theorem if_lzwFlat_of (c : Prop) [Decidable c] (a b : Followed.State) : (if c then a else b).lzwFlat = if c then a.lzwFlat else b.lzwFlat := by split <;> rfl
@[local simp] theorem if_status (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).status = if c then a.status else b.status := by split <;> rfl
@[local simp] theorem if_clear (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).clear = if c then a.clear else b.clear := by split <;> rfl
@[local simp] theorem if_first (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).first = if c then a.first else b.first := by split <;> rfl
@[local simp] theorem if_end (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).«end» = if c then a.«end» else b.«end» := by split <;> rfl
@[local simp] theorem if_bit (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).bit = if c then a.bit else b.bit := by split <;> rfl
@[local simp] theorem if_n (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).n = if c then a.n else b.n := by split <;> rfl
@[local simp] theorem if_w (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).w = if c then a.w else b.w := by split <;> rfl
@[local simp] theorem if_to (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).to = if c then a.to else b.to := by split <;> rfl
@[local simp] theorem if_source (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).source = if c then a.source else b.source := by split <;> rfl
@[local simp] theorem if_gone (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).gone = if c then a.gone else b.gone := by split <;> rfl
@[local simp] theorem if_size (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).size = if c then a.size else b.size := by split <;> rfl
@[local simp] theorem if_data (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).data = if c then a.data else b.data := by split <;> rfl
@[local simp] theorem if_file (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).file = if c then a.file else b.file := by split <;> rfl
@[local simp] theorem if_from (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).«from» = if c then a.«from» else b.«from» := by split <;> rfl
@[local simp] theorem if_at (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).«at» = if c then a.«at» else b.«at» := by split <;> rfl
@[local simp] theorem if_place (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).place = if c then a.place else b.place := by split <;> rfl
@[local simp] theorem if_byte (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).byte = if c then a.byte else b.byte := by split <;> rfl
@[local simp] theorem if_ended (c : Prop) [Decidable c] (a b : Followed.Said) : (if c then a else b).ended = if c then a.ended else b.ended := by split <;> rfl

/- ---- A code ---- -/

theorem both {u u' v v' : Nat} (a : u = u') (b : v = v') (r : Nat) : (u >>> r) &&& v = (u' >>> r) &&& v' := by subst a b; rfl

/-- Three bytes, as in C and as a sum. Only the bits of the code have to be the same. -/
theorem three_bytes (a b c x y z r w : Nat) (hb : b < 256) (hc : c < 256) (ha : a < 256) (hy : y < 256) (hr : r < 8) (hw : w ≤ 12) (one : 0 < r + w → a = x) (two : 8 < r + w → b = y)
    (three : 16 < r + w → c = z) :
    ((a ||| b <<< 8 % 4294967296 ||| c <<< 16 % 4294967296) >>> r) &&& (1 <<< w % 4294967296 + (4294967296 - 1)) % 4294967296 = (x + 256 * y + 65536 * z) / 2 ^ r % 2 ^ w := by
  have p1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have p2 : 2 ^ w ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) hw
  have mask : (1 <<< w % 4294967296 + (4294967296 - 1)) % 4294967296 = 2 ^ w - 1 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; omega
  have join : (a ||| b <<< 8 % 4294967296 ||| c <<< 16 % 4294967296) = a + 256 * b + 65536 * c := by
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.or_comm a]
    have h1 := Nat.two_pow_add_eq_or_of_lt (i := 8) (b := a) (by omega) b
    have h2 := Nat.two_pow_add_eq_or_of_lt (i := 16) (b := 2 ^ 8 * b + a) (by omega) c
    rw [Nat.mul_comm b, ← h1, Nat.or_comm, Nat.mul_comm c, ← h2]; omega
  have cut (n : Nat) : n / 2 ^ r % 2 ^ w = n % 2 ^ (r + w) / 2 ^ r := by rw [Nat.pow_add, Nat.mod_mul_right_div_self]
  have low (n : Nat) : n &&& (2 ^ w - 1) = n % 2 ^ w := Nat.and_two_pow_sub_one_eq_mod n w
  have right (n : Nat) : n >>> r = n / 2 ^ r := Nat.shiftRight_eq_div_pow n r
  refine Eq.trans (both join mask r) ?_
  show ((a + 256 * b + 65536 * c) >>> r) &&& (2 ^ w - 1) = _
  rw [low, right, cut, cut]
  suffices same : (a + 256 * b + 65536 * c) % 2 ^ (r + w) = (x + 256 * y + 65536 * z) % 2 ^ (r + w) by rw [same]
  clear mask join cut p1 p2 low right
  have cases : r + w = 0 ∨ r + w = 1 ∨ r + w = 2 ∨ r + w = 3 ∨ r + w = 4 ∨ r + w = 5 ∨ r + w = 6 ∨ r + w = 7 ∨ r + w = 8 ∨ r + w = 9 ∨ r + w = 10 ∨ r + w = 11 ∨ r + w = 12 ∨
    r + w = 13 ∨ r + w = 14 ∨ r + w = 15 ∨ r + w = 16 ∨ r + w = 17 ∨ r + w = 18 ∨ r + w = 19 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] at one two three ⊢ <;> simp at one two three ⊢ <;> omega

theorem code_same (any : Followed.Any) (s : Followed.State) (data : File) (has : Has data s) (size : data.size ≤ 2 ^ 30) (w : s.said.w ≤ 12) (more : s.said.bit + s.said.w ≤ 8 * s.said.size) :
    Followed.lzwSaysCode any s = codeAt data s.said.bit s.said.w := by
  obtain ⟨less, gone, window, bytes, small, _⟩ := has
  have place : (s.said.bit + (18446744073709551616 - 8 * s.said.gone % 18446744073709551616)) % 18446744073709551616 % 4294967296 = s.said.bit - 8 * s.said.gone := by omega
  have i0 : (s.said.bit - 8 * s.said.gone) / 8 = s.said.bit / 8 - s.said.gone := by omega
  have i1 : (s.said.bit / 8 - s.said.gone + 1) % 4294967296 = s.said.bit / 8 + 1 - s.said.gone := by omega
  have i2 : (s.said.bit / 8 - s.said.gone + 2) % 4294967296 = s.said.bit / 8 + 2 - s.said.gone := by omega
  have r : (s.said.bit - 8 * s.said.gone) % 8 = s.said.bit % 8 := by omega
  have same := three_bytes (s.lzwFlat (s.said.bit / 8 - s.said.gone)) (s.lzwFlat (s.said.bit / 8 + 1 - s.said.gone)) (s.lzwFlat (s.said.bit / 8 + 2 - s.said.gone))
    (at0 data (s.said.bit / 8)) (at0 data (s.said.bit / 8 + 1)) (at0 data (s.said.bit / 8 + 2)) (s.said.bit % 8) s.said.w (small _) (small _) (small _) (at0_small _ _) (by omega) w
    (fun h => bytes _ (by omega) (by omega)) (fun h => bytes _ (by omega) (by omega)) (fun h => bytes _ (by omega) (by omega))
  simp only [Followed.lzwSaysCode, Nat.reducePow, place, i0, i1, i2, r]
  exact same

/- ---- One step ---- -/

theorem step_same (any : Followed.Any) (bits : Nat) (data : File) (count : Nat) (s : Followed.State) (t : State) (small : Small bits data count t) (same : Agree any bits count s t)
    (has : Has data s) : Agree any bits count (Followed.lzwSays any s) (step bits data count t) := by
  have ⟨size, hbits, few, bit, n, w, codes, to, start, length⟩ := small
  have p := power_small bits hbits.2
  have one : 1 ≤ 2 ^ bits := Nat.one_le_two_pow
  have two : 1 ≤ 2 ^ t.w := Nat.one_le_two_pow
  have now := same.status
  by_cases off : t.status ≠ .running
  · have on := off
    have c : Followed.lzwSays any s = s := by
      have : statusOf t.status ≠ 0 := by cases h : t.status <;> simp_all [statusOf]
      simp [Followed.lzwSays, now, this]
    have l : step bits data count t = t := by simp [step, on]
    rw [c, l]; exact same
  have on : t.status = .running := by simpa using off
  rw [on] at now
  have e1 : 8 * s.said.size % 18446744073709551616 = 8 * s.said.size := by have := has.size; omega
  have e2 : (t.bit + t.w) % 18446744073709551616 = t.bit + t.w := by omega
  by_cases less : ¬t.bit + t.w ≤ 8 * s.said.size
  · -- No bytes are left.
    have full : s.said.size = data.size := by
      have := has.ready; rw [same.bit, same.w] at this; omega
    have c : Followed.lzwSays any s = { s with said.status := 2 } := by
      simp [Followed.lzwSays, now, statusOf, e1, same.bit, same.w, e2]; omega
    have l : step bits data count t = { t with status := .short } := by
      simp [step, on]; omega
    rw [c, l]
    exact { same with status := rfl }
  have more : t.bit + t.w ≤ 8 * s.said.size := by omega
  clear less
  have code := code_same any s data has size (by rw [same.w]; omega) (by rw [same.bit, same.w]; exact more)
  rw [same.bit, same.w] at code
  have enough : ¬8 * data.size < t.bit + t.w := by have := has.size; omega
  have enough2 : ¬8 * s.said.size < t.bit + t.w := by omega
  have e3 : (2 ^ bits + 1) % 4294967296 = 2 ^ bits + 1 := by omega
  have less := codeAt_less data t.bit t.w
  have wide : 2 ^ t.w ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) w.2
  unfold step
  simp only [on, ne_eq, not_true, ite_false, enough]
  generalize codeAt data t.bit t.w = v at code less
  have head : Followed.lzwSays any s = Followed.lzwSays any s := rfl
  by_cases clear : v = 2 ^ bits
  · have c : Followed.lzwSays any s = { s with said.bit := t.bit + t.w, said.n := 2 ^ bits + 1, said.w := bits + 1 } := by
      simp [Followed.lzwSays, now, statusOf, e1, same.bit, same.w, e2, enough2, code, same.clear, same.first, clear, e3]
    rw [c]; simp only [clear, ite_true]
    exact { same with status := now, bit := rfl, n := rfl, w := rfl, strings := fun c h => same.strings c ⟨by have := h.1; dsimp only at this; omega, h.2⟩ }
  by_cases last : v = 2 ^ bits + 1
  · have c : Followed.lzwSays any s = { s with said.status := 2 } := by
      simp [Followed.lzwSays, now, statusOf, e1, same.bit, same.w, e2, enough2, code, same.clear, last, e3]
    rw [c]; simp only [last, ite_true, show ¬2 ^ bits + 1 = 2 ^ bits by omega, ite_false]
    exact { same with status := rfl }
  by_cases unknown : t.n < v
  · have c : Followed.lzwSays any s = { s with said.status := 3 } := by
      simp [Followed.lzwSays, now, statusOf, e1, same.bit, same.w, e2, enough2, code, same.clear, clear, last, unknown, same.n, e3]
    rw [c]; simp only [last, clear, unknown, ite_true, ite_false]
    exact { same with status := rfl }
  have strings := same.strings v ⟨by omega, by omega⟩
  have long := length v (by omega)
  have run := to.2 on
  have e4 : (t.to + t.length v) % 4294967296 = t.to + t.length v := by unfold front at run; omega
  have e5 : (t.length v + 1) % 4294967296 = t.length v + 1 := by omega
  have e6 : (t.n + 1) % 4294967296 = t.n + 1 := by omega
  have e7 : (t.w + 1) % 4294967296 = t.w + 1 := by omega
  have e8 : 1 <<< t.w % 4294967296 = 2 ^ t.w := by rw [Nat.shiftLeft_eq, Nat.one_mul]; omega
  simp only [last, clear, unknown, ite_false]
  constructor
  case source =>
    intro p hp first inside
    dsimp only at inside ⊢
    have q1 : ((p : Int) % 4294967296).toNat = p := by unfold front at run; omega
    have q2 := start v
    by_cases new : t.to ≤ p
    · have q3 : (p + (4294967296 - t.to)) % 4294967296 = p - t.to := by unfold front at run; omega
      have q4 : (t.start v + (p - t.to)) % 4294967296 = t.start v + (p - t.to) := by unfold front at run; omega
      by_cases full : t.n < 4096 <;>
        simp [Followed.lzwSays, now, statusOf, e1, same.bit, same.w, e2, enough2, code, same.clear, clear, last, unknown, same.n, e3, same.to, hp, q1, q3, q4, e4, new, inside, strings, full]
    · have old := same.source p hp first (by omega)
      by_cases full : t.n < 4096 <;>
        simp [Followed.lzwSays, now, statusOf, e1, same.bit, same.w, e2, enough2, code, same.clear, clear, last, unknown, same.n, e3, same.to, hp, q1, new, strings, full, old]
  case strings =>
    intro c h
    have ⟨h1, h2⟩ := h
    dsimp only at h1 ⊢
    by_cases full : t.n < 4096
    · simp only [full, ite_true] at h1 ⊢
      by_cases new : c = t.n + 1
      · simp [Followed.lzwSays, now, statusOf, e1, same.bit, same.w, e2, enough2, code, same.clear, clear, last, unknown, same.n, e3, same.to, e5, e6, strings, full, set, new]
      · have old := same.strings c ⟨by omega, h2⟩
        simp [Followed.lzwSays, now, statusOf, e1, same.bit, same.w, e2, enough2, code, same.clear, clear, last, unknown, same.n, e3, same.to, e5, e6, strings, full, set, new, old]
    · simp only [full, ite_false] at h1 ⊢
      have old := same.strings c ⟨by omega, h2⟩
      simp [Followed.lzwSays, now, statusOf, e1, same.bit, same.w, e2, enough2, code, same.clear, clear, last, unknown, same.n, e3, same.to, e5, e6, strings, full, old]
  case status =>
    by_cases full : t.n < 4096 <;> by_cases done : front + count ≤ t.to + t.length v <;>
      simp [Followed.lzwSays, now, statusOf, e1, same.bit, same.w, e2, enough2, code, same.clear, clear, last, unknown, same.n, e3, same.to, same.«end», e4, strings, full, done]
  case w =>
    by_cases full : t.n < 4096
    · by_cases wider : 2 ^ t.w ≤ t.n + 1 <;> by_cases twelve : t.w < 12 <;>
        simp [Followed.lzwSays, now, statusOf, e1, same.bit, same.w, e2, enough2, code, same.clear, clear, last, unknown, same.n, e3, e6, e7, e8, strings, full, wider, twelve]
    · by_cases wider : 2 ^ t.w ≤ t.n <;> by_cases twelve : t.w < 12 <;>
        simp [Followed.lzwSays, now, statusOf, e1, same.bit, same.w, e2, enough2, code, same.clear, clear, last, unknown, same.n, e3, e6, e7, e8, strings, full, wider, twelve]
  all_goals
    by_cases full : t.n < 4096 <;>
      simp [Followed.lzwSays, now, statusOf, e1, same.bit, same.w, e2, enough2, code, same.clear, same.first, same.«end», clear, last, unknown, same.n, e3, e4, e6, same.to, strings, full]

/- ---- The sub-blocks ---- -/

open GifPlaces (Join)

/-- The C program knows the place of one byte, which can be any, and what is there. -/
structure Joins (any : Followed.Any) (f : File) (s : Followed.State) (t : Join) : Prop where
  «at» : s.said.«at» = t.«at»
  size : s.said.size = t.size
  ended : s.said.ended = (t.ended.toNat : Int)
  source : ∀ k : Nat, any.byte = k → k < t.size → s.said.place = t.source k ∧ s.said.byte = at0 f (t.source k)

theorem block_same (any : Followed.Any) (s : Followed.State) (f : File) (data : Nat → Nat) (file : f.size ≤ 2 ^ 30) (reads : ∀ i, i < f.size → data i = at0 f i) (t : Join)
    (known : s.said.file = f.size) (near : t.«at» ≤ f.size + 1024 ∧ t.size ≤ t.«at») (same : Joins any f s t) :
    Joins any f (Followed.lzwSaysBlock any s data) (t.step f) := by
  have now := same.ended
  by_cases on : t.ended = true
  · have c : Followed.lzwSaysBlock any s data = s := by simp [Followed.lzwSaysBlock, now, on]
    have l : t.step f = t := by simp [Join.step, on]
    rw [c, l]; exact same
  simp only [Bool.not_eq_true] at on
  simp only [on, Bool.toNat_false, Int.natCast_zero, Int.ofNat_eq_natCast] at now
  have byte := at0_small f t.«at»
  by_cases none : at0 f t.«at» = 0
  · have c : Followed.lzwSaysBlock any s data = { s with said.ended := 1 } := by
      by_cases out : f.size ≤ t.«at»
      · simp [Followed.lzwSaysBlock, now, same.«at», known, out]
      · simp [Followed.lzwSaysBlock, now, same.«at», known, reads _ (by omega : t.«at» < f.size), none]
    have l : t.step f = { t with ended := true } := by simp [Join.step, on, none]
    rw [c, l]
    exact { same with ended := rfl }
  have inside : t.«at» < f.size := by
    false_or_by_contra
    apply none; simp [at0]; omega
  have here := reads _ inside
  have out : ¬f.size ≤ t.«at» := by omega
  have e1 : (t.«at» + 1) % 4294967296 = t.«at» + 1 := by omega
  have e2 : (f.size + (4294967295 - t.«at»)) % 4294967296 = f.size - (t.«at» + 1) := by omega
  have least : (if at0 f t.«at» < f.size - (t.«at» + 1) then at0 f t.«at» else f.size - (t.«at» + 1)) = min (at0 f t.«at») (f.size - (t.«at» + 1)) := by
    split <;> omega
  have l : t.step f = { t with
      «at» := t.«at» + 1 + min (at0 f t.«at») (f.size - (t.«at» + 1)), size := t.size + min (at0 f t.«at») (f.size - (t.«at» + 1))
      source := fun k => if t.size ≤ k ∧ k < t.size + min (at0 f t.«at») (f.size - (t.«at» + 1)) then t.«at» + 1 + (k - t.size) else t.source k } := by
    simp [Join.step, on, none]
  rw [l]
  have e3 : (t.«at» + 1 + min (at0 f t.«at») (f.size - (t.«at» + 1))) % 4294967296 = t.«at» + 1 + min (at0 f t.«at») (f.size - (t.«at» + 1)) := by omega
  have e4 : (t.size + min (at0 f t.«at») (f.size - (t.«at» + 1))) % 4294967296 = t.size + min (at0 f t.«at») (f.size - (t.«at» + 1)) := by omega
  constructor
  case source =>
    intro k hk less
    dsimp only at less ⊢
    have q1 : ((k : Int) % 4294967296).toNat = k := by omega
    by_cases new : t.size ≤ k
    · have q2 : (k + (4294967296 - t.size)) % 4294967296 = k - t.size := by omega
      have q3 : k - t.size < min (at0 f t.«at») (f.size - (t.«at» + 1)) := by omega
      have q4 : (t.«at» + 1 + (k - t.size)) % 4294967296 = t.«at» + 1 + (k - t.size) := by omega
      have q5 := reads (t.«at» + 1 + (k - t.size)) (by omega)
      simp [Followed.lzwSaysBlock, now, same.«at», same.size, known, here, e1, e2, least, hk, q1, q2, q4, out, none, new, less, q3, q5]
    · have old := same.source k hk (by omega)
      simp [Followed.lzwSaysBlock, now, same.«at», same.size, known, here, e1, e2, least, hk, q1, out, none, new, old]
  all_goals
    simp [Followed.lzwSaysBlock, now, same.«at», same.size, known, here, e1, e2, least, e3, e4, out, none, on]

/- ---- The beginning and the end ---- -/

/-- Each color gets its string, and nothing else changes. -/
theorem color_same (any : Followed.Any) (s : Followed.State) (c : Nat) (color : c < s.said.clear) :
    let u := Followed.lzwSaysColor any s c
    u.said = s.said ∧ (u.saidStart c = c % 256 ∧ u.saidLength c = 1) ∧ ∀ d, d ≠ c → u.saidStart d = s.saidStart d ∧ u.saidLength d = s.saidLength d := by
  have : ¬c ≥ s.said.clear := by omega
  simp only [Followed.lzwSaysColor, this, decide_false, Bool.false_eq_true, if_false, if_true, and_self, true_and]
  intro d other
  simp [other]

/-- With strings for all colors, both programs begin in the same way. -/
theorem begin_same (any : Followed.Any) (s u : Followed.State) (bits count : Nat) (data : Nat → Nat) (file i : Nat) (h : 1 ≤ bits ∧ bits ≤ 8) (few : count ≤ 2 ^ 26)
    (begun : u.said = (Followed.lzwSaysBegin any s bits count data file i).said) (colors : ∀ c, c < 2 ^ bits → u.saidStart c = c % 256 ∧ u.saidLength c = 1) :
    Agree any bits count u (begin bits) ∧ u.said.file = file ∧ ∀ f, Joins any f u { «at» := i } := by
  have := power_small bits h.2
  have clear : (1 <<< bits) % 4294967296 = 2 ^ bits := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.mod_eq_of_lt (by omega)
  have n : (2 ^ bits + 1) % 4294967296 = 2 ^ bits + 1 := Nat.mod_eq_of_lt (by omega)
  have w : (bits + 1) % 4294967296 = bits + 1 := by omega
  have last : (288 + count) % 4294967296 = 288 + count := by omega
  refine ⟨?_, by simp [begun, Followed.lzwSaysBegin], fun f => ?_⟩
  · constructor
    case strings =>
      intro c valid
      simp only [Valid, begin] at valid ⊢
      exact colors c (by omega)
    case source =>
      intro p _ first behind
      simp only [begin] at behind
      omega
    all_goals simp [begun, Followed.lzwSaysBegin, begin, front, statusOf, clear, n, w, last]
  · constructor
    case source => intro k _ less; simp only at less; omega
    all_goals simp [begun, Followed.lzwSaysBegin]

/-- At its end, the reader takes one more step or none. -/
theorem end_same (any : Followed.Any) (s : Followed.State) (data : Nat → Nat) :
    Followed.lzwSaysEnd any s data = Followed.lzwSaysBlock any s data ∨ Followed.lzwSaysEnd any s data = s := by
  simp only [Followed.lzwSaysEnd]
  split
  · exact .inl rfl
  · exact .inr rfl

end Kotsubu.Spec.Places.Same
