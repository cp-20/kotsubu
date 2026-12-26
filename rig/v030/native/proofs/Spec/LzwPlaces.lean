import Spec.Lzw

/-! # The strings of LZW codes as places in the output

Every string that a code adds to the table stands in the output already: it is the string
before, and the pixel behind that. So a table needs only a place and a length for each code.
Our GIF reader works like this. `step` is the same as a small program. It writes no pixels,
but notes which earlier one each of them is a copy of.

The proofs for the C code have this program too, line by line: lzw_says() in
native/proofs/memory/lzw.h, and native/test/readers/lzw.mjs compares both. They say that the
reader always has the numbers of this program, that it goes on until the status isn't
`running`, and that each pixel is a copy of the one at `source`. `statement` says that this
gives the indices which `lzw` defines. -/

namespace Kotsubu.Spec.Places

/-- The pixels start here. In front of them, there is each color at the place with its number. -/
def front : Nat := 288

inductive Status where
  | running
  /-- All pixels are there. -/
  | complete
  /-- The data or an end code ends them before that. -/
  | short
  /-- A code isn't in the table. -/
  | wrong
  deriving Repr, DecidableEq

structure State where
  status : Status
  /-- The next bit in the data -/
  bit : Nat
  /-- The largest code that can be next -/
  n : Nat
  /-- The bits of the next code -/
  w : Nat
  /-- The place for the next pixel -/
  to : Nat
  /-- Where the string of each code starts, and how long it is -/
  start : Nat → Nat
  length : Nat → Nat
  /-- Which pixel each one is a copy of -/
  source : Nat → Nat

/-- A table with another value for one code -/
def set (table : Nat → Nat) (code value : Nat) : Nat → Nat := fun c => if c = code then value else table c

def begin (bits : Nat) : State where
  status := .running
  bit := 0
  n := 2 ^ bits + 1
  w := bits + 1
  to := front
  start := fun c => c % 256
  length := fun _ => 1
  source := fun _ => 0

/-- The byte at this place. The data ends with zeros. -/
def at0 (data : File) (i : Nat) : Nat := if h : i < data.size then data[i].toNat else 0

/-- The code with w bits, up to 12, from this bit on. Other bits of the three bytes don't matter, so a
    reader can have anything there. See `codeAt_eq`. -/
def codeAt (data : File) (bit w : Nat) : Nat :=
  (at0 data (bit / 8) + 256 * at0 data (bit / 8 + 1) + 65536 * at0 data (bit / 8 + 2)) / 2 ^ (bit % 8) % 2 ^ w

/-- Read one code. -/
def step (bits : Nat) (data : File) (count : Nat) (s : State) : State :=
  if s.status ≠ .running then s
  else if 8 * data.size < s.bit + s.w then { s with status := .short }
  else
    let code := codeAt data s.bit s.w
    if code = 2 ^ bits then { s with bit := s.bit + s.w, n := 2 ^ bits + 1, w := bits + 1 }
    else if code = 2 ^ bits + 1 then { s with status := .short }
    else if s.n < code then { s with status := .wrong }
    else
      let start := s.start code
      let length := s.length code
      let next := if s.n < 4096 then s.n + 1 else s.n
      { status := if front + count ≤ s.to + length then .complete else .running
        bit := s.bit + s.w
        n := next
        w := if 2 ^ s.w ≤ next ∧ s.w < 12 then s.w + 1 else s.w
        to := s.to + length
        start := if s.n < 4096 then set s.start next s.to else s.start
        length := if s.n < 4096 then set s.length next (length + 1) else s.length
        source := fun p => if s.to ≤ p ∧ p < s.to + length then start + (p - s.to) else s.source p }

/-- After so many codes -/
def after (bits : Nat) (data : File) (count : Nat) : Nat → State
  | 0 => begin bits
  | m + 1 => step bits data count (after bits data count m)

/-- What the definition says about data for which the program ends like this. Then the output is
    known. -/
def Right (bits : Nat) (data : File) (count : Nat) (output : Nat → Nat) : Status → Prop
  | .running => True
  | .complete => lzw bits data count = .ok (.ofFn fun i : Fin count => output (front + i))
  | .short => lzw bits data count = .error (.damaged "there is an index for each pixel")
  | .wrong => lzw bits data count = .error (.damaged "each LZW code is in the table")

/-- Any output has the right indices if it begins with the colors and each pixel is the same
    as its source. -/
def Statement : Prop :=
  ∀ (bits : Nat) (data : File) (count m : Nat) (output : Nat → Nat), 1 ≤ bits → bits ≤ 8 → 0 < count →
    let s := after bits data count m
    (∀ c, c < 256 → output c = c) →
    (∀ p, front ≤ p → p < s.to → p < front + count → output p = output (s.source p)) →
    Right bits data count output s.status

/- ---- Bits ---- -/

theorem byte_at (data : File) (i : Nat) (h : i < data.size) : byte data i = .ok (at0 data i) := by
  simp [byte, at0, h]

theorem at0_small (data : File) (i : Nat) : at0 data i < 256 := by
  unfold at0
  split
  · exact UInt8.toNat_lt _
  · omega

theorem lowBit_at (data : File) (i : Nat) (h : i < 8 * data.size) :
    lowBit data i = .ok (at0 data (i / 8) / 2 ^ (i % 8) % 2) := by
  simp [lowBit, byte_at data (i / 8) (by omega), bind, Except.bind, pure, Except.pure]

/-- The sum of these bits -/
def bits (data : File) (i : Nat) : (n : Nat) → Nat
  | 0 => 0
  | n + 1 => at0 data (i / 8) / 2 ^ (i % 8) % 2 + 2 * bits data (i + 1) n

theorem lowBits_eq (data : File) (n i : Nat) (h : i + n ≤ 8 * data.size) :
    lowBits data i n = .ok (bits data i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp [lowBits, bits, lowBit_at data i (by omega), ih (i + 1) (by omega), bind, Except.bind, pure, Except.pure]

/-- All bytes as one number -/
def number (data : File) (i : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => at0 data i + 256 * number data (i + 1) k

theorem bits_of (v : Nat) (n : Nat) : v % 2 ^ (n + 1) = v % 2 + 2 * (v / 2 % 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]

/-- The bits in a window of so many bytes -/
theorem bits_eq (data : File) (n i k : Nat) (h : i % 8 + n ≤ 8 * k) :
    bits data i n = number data (i / 8) k / 2 ^ (i % 8) % 2 ^ n := by
  induction n generalizing i k with
  | zero => simp [bits, Nat.mod_one]
  | succ n ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [bits, bits_of]
    have small : i % 8 < 8 := Nat.mod_lt _ (by omega)
    have first : at0 data (i / 8) / 2 ^ (i % 8) % 2 = number data (i / 8) (k + 1) / 2 ^ (i % 8) % 2 := by
      rw [number]
      generalize number data (i / 8 + 1) k = r
      generalize at0 data (i / 8) = b
      generalize i % 8 = j at small
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
    rw [first]
    congr 2
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    by_cases last : i % 8 = 7
    · have next : (i + 1) / 8 = i / 8 + 1 := by omega
      have zero : (i + 1) % 8 = 0 := by omega
      have := at0_small data (i / 8)
      rw [ih (i + 1) k (by omega), next, zero, last, number]
      congr 1
      simp
      omega
    · have same : (i + 1) / 8 = i / 8 := by omega
      have more : (i + 1) % 8 = i % 8 + 1 := by omega
      rw [ih (i + 1) (k + 1) (by omega), same, more]

theorem codeAt_eq (data : File) (bit w : Nat) (hw : w ≤ 12) (h : bit + w ≤ 8 * data.size) :
    lowBits data bit w = .ok (codeAt data bit w) := by
  rw [lowBits_eq data w bit h, bits_eq data w bit 3 (by omega)]
  have next : bit / 8 + 1 + 1 = bit / 8 + 2 := rfl
  simp only [codeAt, number, next]
  congr 3
  omega

/- ---- Strings ---- -/

/-- So many pixels from a place on -/
def slice (output : Nat → Nat) (start length : Nat) : List Nat := (List.range length).map fun k => output (start + k)

@[simp] theorem slice_length (output : Nat → Nat) (start length : Nat) : (slice output start length).length = length := by simp [slice]

theorem slice_next (output : Nat → Nat) (start length : Nat) :
    slice output start (length + 1) = slice output start length ++ [output (start + length)] := by
  simp [slice, List.range_succ]

theorem slice_first (output : Nat → Nat) (start length : Nat) (h : 1 ≤ length) :
    (slice output start length).take 1 = [output start] := by
  obtain ⟨n, rfl⟩ : ∃ n, length = n + 1 := ⟨length - 1, by omega⟩
  simp [slice, List.range_succ_eq_map]

theorem slice_same (output : Nat → Nat) (a b length : Nat) (h : ∀ k < length, output (a + k) = output (b + k)) :
    slice output a length = slice output b length := by
  simp only [slice]
  exact List.map_congr_left fun k hk => h k (List.mem_range.mp hk)

/-- What both programs know is the same. -/
structure Same (code : Nat) (output : Nat → Nat) (s : Lzw) (found : Array Nat) (t : State) : Prop where
  code_eq : s.bits = code
  n : t.n = s.largest
  w : t.w = s.width
  size : 2 ^ code + 2 ≤ s.table.size ∧ s.table.size ≤ 4096
  to : t.to = front + found.size
  found_eq : found.toList = slice output front found.size
  color : ∀ c, c < 2 ^ code → t.start c = c ∧ t.length c = 1
  /-- The strings of the table -/
  string : ∀ c, c < s.table.size → c ≠ 2 ^ code → c ≠ 2 ^ code + 1 →
    s.table[c]? = some (slice output (t.start c) (t.length c)) ∧ 1 ≤ t.length c ∧ t.start c + t.length c ≤ t.to
  /-- And the one that the next code can add -/
  none_last : s.last = none → s.table.size = 2 ^ code + 2
  last : ∀ l, s.last = some l → s.table.size < 4096 →
    ∃ k, 1 ≤ k ∧ l = slice output (t.start t.n) k ∧ t.length t.n = k + 1 ∧ t.start t.n + k = t.to

/-- At the start, and after a clear code -/
theorem same_begin {code : Nat} (h1 : 1 ≤ code) (h8 : code ≤ 8) {output : Nat → Nat} (colors : ∀ c, c < 256 → output c = c)
    {found : Array Nat} {t : State} (n : t.n = 2 ^ code + 1) (w : t.w = code + 1) (to : t.to = front + found.size)
    (found_eq : found.toList = slice output front found.size) (color : ∀ c, c < 2 ^ code → t.start c = c ∧ t.length c = 1) :
    Same code output (.start code) found t := by
  have large : 2 ^ code ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) h8
  have two : 2 ^ 1 ≤ 2 ^ code := Nat.pow_le_pow_right (by omega) h1
  have size : (Lzw.start code).table.size = 2 ^ code + 2 := by simp [Lzw.start]
  refine ⟨rfl, ?_, ?_, ?_, to, found_eq, color, ?_, fun _ => size, ?_⟩
  · simp [n, Lzw.largest, Lzw.start]
  · have : (2 ^ code + 1).log2 = code := by
      rw [Nat.log2_eq_iff (by omega)]
      constructor
      · omega
      · rw [Nat.pow_succ]; omega
    simp only [w, Lzw.width, Lzw.largest, size]
    simp only [Lzw.start, Option.isSome_none, Bool.false_eq_true, ite_false, Nat.add_one_sub_one, this]
    omega
  · rw [size]; omega
  · intro c hc h h'
    rw [size] at hc
    have hc : c < 2 ^ code := by omega
    have : (List.map (fun index => [index]) (List.range (2 ^ code)) ++ [[], []])[c]? = some [c] := by
      rw [List.getElem?_append_left (by simpa using hc)]
      simp [hc]
    refine ⟨?_, by simp [color c hc], by simp only [color c hc, to, front]; omega⟩
    simpa [Lzw.start, color c hc, slice, colors c (by omega), List.range_succ] using this
  · intro l h
    simp [Lzw.start] at h

/- ---- One code ---- -/

/-- More bits are only needed when the largest code gets one. -/
theorem width_next (n w : Nat) (h : w = min 12 (n.log2 + 1)) (hn : 1 ≤ n) :
    min 12 ((n + 1).log2 + 1) = if 2 ^ w ≤ n + 1 ∧ w < 12 then w + 1 else w := by
  have low := Nat.log2_self_le (n := n) (by omega)
  have high := Nat.lt_log2_self (n := n)
  by_cases full : n + 1 = 2 ^ (n.log2 + 1)
  · have next : (n + 1).log2 = n.log2 + 1 := by
      rw [Nat.log2_eq_iff (by omega)]
      exact ⟨by omega, by rw [full]; exact Nat.pow_lt_pow_right (by omega) (by omega)⟩
    rw [next]
    by_cases big : n.log2 + 1 < 12
    · have : w = n.log2 + 1 := by omega
      rw [ite_eq_left ⟨by rw [this]; omega, by omega⟩]; omega
    · rw [ite_eq_right (by omega)]; omega
  · have next : (n + 1).log2 = n.log2 := by
      rw [Nat.log2_eq_iff (by omega)]
      exact ⟨by omega, by omega⟩
    rw [next]
    by_cases big : n.log2 + 1 < 12
    · have : w = n.log2 + 1 := by omega
      rw [ite_eq_right (by rw [this]; omega)]; omega
    · rw [ite_eq_right (by omega)]; omega

theorem slice_append (output : Nat → Nat) (start a b : Nat) :
    slice output start (a + b) = slice output start a ++ slice output (start + a) b := by
  simp only [slice, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun k _ => by simp [Nat.add_assoc]

theorem all_list (found : Array Nat) (string : List Nat) : (found ++ string).toList = found.toList ++ string := by
  simp

theorem all_size (found : Array Nat) (string : List Nat) : (found ++ string).size = found.size + string.length := by
  rw [← Array.length_toList, all_list]
  simp

theorem largest_or (s : Lzw) : (s.last = none ∧ s.largest = s.table.size - 1) ∨ (∃ l, s.last = some l ∧ s.largest = s.table.size) := by
  cases h : s.last <;> simp [Lzw.largest, h]

/-- The string of a code in the definition, and where it stands -/
theorem same_string {code : Nat} {output : Nat → Nat} {s : Lzw} {found : Array Nat} {t : State} {c : Nat}
    (same : Same code output s found t) (clear : c ≠ 2 ^ code) (stop : c ≠ 2 ^ code + 1) (inside : c ≤ t.n)
    (small : c < 4096) (first : output t.to = output (t.start c)) :
    s.table.getD c (s.last.getD [] ++ (s.last.getD []).take 1) = slice output (t.start c) (t.length c) ∧
      1 ≤ t.length c ∧ t.start c < t.to := by
  have n := same.n
  by_cases known : c < s.table.size
  · obtain ⟨entry, one, fits⟩ := same.string c known clear stop
    refine ⟨?_, one, by omega⟩
    rw [Array.getD_eq_getD_getElem?, entry]
    rfl
  · rcases largest_or s with ⟨none, large⟩ | ⟨l, some, large⟩
    · have := same.size
      have := Nat.two_pow_pos code
      omega
    · have c_eq : c = t.n := by omega
      obtain ⟨k, one, l_eq, length, next⟩ := same.last l some (by omega)
      rw [← c_eq] at l_eq length next
      refine ⟨?_, by omega, by omega⟩
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), some, length, slice_next, next, first]
      simp only [Option.getD_some, Option.getD_none, l_eq, slice_first _ _ _ one]

/-- What the definition knows after a code with this string -/
def following (s : Lzw) (string : List Nat) : Lzw :=
  { s with
    table := if s.last.isSome && s.table.size < 4096 then s.table.push (s.last.getD [] ++ string.take 1) else s.table
    last := some string }

theorem length_one {code : Nat} {output : Nat → Nat} {s : Lzw} {found : Array Nat} {t : State} {c : Nat}
    (same : Same code output s found t) (clear : c ≠ 2 ^ code) (stop : c ≠ 2 ^ code + 1) (inside : c ≤ t.n) (small : c < 4096) :
    1 ≤ t.length c := by
  have n := same.n
  have two := Nat.two_pow_pos code
  have size := same.size
  by_cases known : c < s.table.size
  · exact (same.string c known clear stop).2.1
  · rcases largest_or s with ⟨_, _⟩ | ⟨l, some, _⟩
    · omega
    · obtain ⟨k, _, _, length, _⟩ := same.last l some (by omega)
      have : c = t.n := by omega
      rw [this, length]
      omega

theorem step_string {code : Nat} {output : Nat → Nat} {s : Lzw} {found : Array Nat} {t : State} {c : Nat}
    (same : Same code output s found t) (clear : c ≠ 2 ^ code) (stop : c ≠ 2 ^ code + 1) (inside : c ≤ t.n)
    (small : c < 4096) (first : output t.to = output (t.start c)) :
    s.step c = .ok (slice output (t.start c) (t.length c), following s (slice output (t.start c) (t.length c))) := by
  obtain ⟨string, _, _⟩ := same_string same clear stop inside small first
  have inside' : c ≤ s.largest := by have := same.n; omega
  simp only [Lzw.step, Lzw.clear, same.code_eq, clear, ite_false, rule, inside', decide_true, ite_true, bind, Except.bind, pure, Except.pure, string, following]

/-- What both know after such a code is the same again. -/
theorem same_step {code : Nat} {output : Nat → Nat} {s : Lzw} {found : Array Nat} {t u : State} {c : Nat}
    (same : Same code output s found t) (clear : c ≠ 2 ^ code) (stop : c ≠ 2 ^ code + 1) (inside : c ≤ t.n)
    (small : c < 4096) (copied : ∀ k < t.length c, output (t.to + k) = output (t.start c + k)) (one : 1 ≤ t.length c)
    (to : u.to = t.to + t.length c)
    (n : u.n = if t.n < 4096 then t.n + 1 else t.n)
    (w : u.w = if 2 ^ t.w ≤ u.n ∧ t.w < 12 then t.w + 1 else t.w)
    (start : u.start = if t.n < 4096 then set t.start u.n t.to else t.start)
    (length : u.length = if t.n < 4096 then set t.length u.n (t.length c + 1) else t.length) :
    Same code output (following s (slice output (t.start c) (t.length c))) (found ++ slice output (t.start c) (t.length c)) u := by
  have first : output t.to = output (t.start c) := by simpa using copied 0 one
  obtain ⟨_, _, _⟩ := same_string same clear stop inside small first
  have n_eq := same.n
  have size := same.size
  have two := Nat.two_pow_pos code
  have range : t.n ≤ 4096 ∧ 2 ^ code + 1 ≤ t.n := by rcases largest_or s with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
  have here : slice output t.to (t.length c) = slice output (t.start c) (t.length c) := slice_same _ _ _ _ copied
  generalize hS : t.start c = S at *
  generalize hL : t.length c = L at *
  -- How the table grows
  have n_next : u.n = (following s (slice output S L)).largest ∧ (following s (slice output S L)).table.size = u.n := by
    rcases largest_or s with ⟨none, large⟩ | ⟨l, some, large⟩
    · have := same.none_last none
      simp only [Lzw.largest, following, none, Option.isSome_none, Option.isSome_some, Bool.false_and, Bool.false_eq_true, ite_false, ite_true]
      split at n <;> omega
    · simp only [Lzw.largest, following, some, Option.isSome_some, Bool.true_and, decide_eq_true_eq, ite_true]
      split at n <;> rename_i h
      · rw [ite_eq_left (by omega)]
        simp only [Array.size_push]
        omega
      · rw [ite_eq_right (by omega)]
        omega
  refine ⟨same.code_eq, n_next.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have old := same.w
    rw [Lzw.width, ← n_eq] at old
    rw [Lzw.width, ← n_next.1, w, n]
    split
    · rw [width_next t.n t.w old (by omega)]
    · have full : t.n = 4096 := by omega
      have : (4096 : Nat).log2 = 12 := by decide
      rw [full, this] at old
      rw [full, this, old]
      simp
  · rw [n_next.2, n]
    split <;> omega
  · rw [all_size, slice_length, to, same.to, Nat.add_assoc]
  · rw [all_list, all_size, slice_length, slice_append, ← same.to, ← same.found_eq, here]
  · intro d hd
    have ne : d ≠ u.n := by split at n <;> omega
    rw [start, length]
    split <;> simp [set, ne, same.color d hd]
  · intro d hd h h'
    rw [n_next.2] at hd
    by_cases old : d < s.table.size
    · obtain ⟨entry, a, b⟩ := same.string d old h h'
      have ne : d ≠ u.n := by omega
      have keep : u.start d = t.start d ∧ u.length d = t.length d := by
        rw [start, length]
        split <;> simp [set, ne]
      rw [keep.1, keep.2]
      refine ⟨?_, a, by omega⟩
      rw [← entry]
      simp only [following]
      split
      · rw [Array.getElem?_push, ite_eq_right (by omega)]
      · rfl
    · rcases largest_or s with ⟨none, large⟩ | ⟨l, some, large⟩
      · have := same.none_last none
        split at n <;> omega
      · split at n <;> rename_i less
        · have d_eq : d = t.n := by omega
          obtain ⟨k, k1, l_eq, l_length, next⟩ := same.last l some (by omega)
          have ne : d ≠ u.n := by omega
          have keep : u.start d = t.start d ∧ u.length d = t.length d := by
            rw [start, length]
            simp [less, set, ne]
          rw [keep.1, keep.2, d_eq, l_length]
          refine ⟨?_, by omega, by omega⟩
          simp only [following, some, Option.isSome_some, Bool.true_and, decide_eq_true_eq, Option.getD_some]
          rw [ite_eq_left (by omega), Array.getElem?_push, ite_eq_left (by omega), slice_first _ _ _ one, slice_next, next, first, l_eq]
        · omega
  · intro h
    simp [following] at h
  · intro l h less
    simp only [following, Option.some.injEq] at h
    rw [n_next.2] at less
    have small : t.n < 4096 := by split at n <;> omega
    refine ⟨L, one, ?_, ?_, ?_⟩
    · rw [← h, start]
      simp [small, set, here]
    · rw [length]
      simp [small, set]
    · rw [start]
      simp [small, set, to]

/- ---- All codes ---- -/

theorem two_bits {code : Nat} {output : Nat → Nat} {s : Lzw} {found : Array Nat} {t : State}
    (same : Same code output s found t) (h1 : 1 ≤ code) : 2 ≤ t.w := by
  have two : 2 ^ 1 ≤ 2 ^ code := Nat.pow_le_pow_right (by omega) h1
  have size := same.size
  have large : 2 ≤ s.largest := by rcases largest_or s with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
  have := (Nat.le_log2 (n := s.largest) (k := 1) (by omega)).2 (by omega)
  rw [same.w, Lzw.width]
  omega

theorem read_code (data : File) (count most : Nat) (s : Lzw) (i : Nat) (found : Array Nat) (less : found.size < count)
    (w : s.width ≤ 12) (there : i + s.width ≤ 8 * data.size) :
    Lzw.read data count (most + 1) s i found =
      if codeAt data i s.width = s.stop then .error (.damaged "there is an index for each pixel")
      else (s.step (codeAt data i s.width)).bind fun (string, next) => Lzw.read data count most next (i + s.width) (found ++ string) := by
  rw [Lzw.read, ite_eq_right (by omega)]
  simp only [rule, there, decide_true, ite_true, codeAt_eq data i s.width w there, bind, Except.bind]
  by_cases h : codeAt data i s.width = s.stop <;> simp [h]

/-- While the program runs, the definition has the same before it, and the rest to do. -/
theorem same_after (code : Nat) (data : File) (count : Nat) (output : Nat → Nat) (h1 : 1 ≤ code) (h8 : code ≤ 8) (some : 0 < count)
    (colors : ∀ c, c < 256 → output c = c) (m : Nat) :
    let t := after code data count m
    (∀ p, front ≤ p → p < t.to → p < front + count → output p = output (t.source p)) →
    Right code data count output t.status ∧
      (t.status = .running → 2 * m ≤ t.bit ∧ t.bit ≤ 8 * data.size ∧ t.to < front + count ∧
        ∃ (s : Lzw) (found : Array Nat), Same code output s found t ∧
          ∀ rest, m + rest = 4 * data.size + 1 → lzw code data count = Lzw.read data count rest s t.bit found) := by
  induction m with
  | zero =>
    intro t _
    refine ⟨trivial, fun _ => ⟨by simp [t, after, begin], by simp [t, after, begin], by simp [t, after, begin, some], .start code, #[], ?_, ?_⟩⟩
    · exact same_begin h1 h8 colors rfl rfl rfl rfl fun c hc =>
        ⟨Nat.mod_eq_of_lt (by have : 2 ^ code ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) h8; omega), rfl⟩
    · intro rest hr
      have : rest = 4 * data.size + 1 := by omega
      simp [lzw, rule, h1, h8, this, t, after, begin, bind, Except.bind]
  | succ m ih =>
    intro u copied
    have u_eq : u = step code data count (after code data count m) := rfl
    generalize after code data count m = t at *
    by_cases run : t.status = .running
    rotate_left
    · have : u = t := by rw [u_eq, step, ite_eq_left run]
      rw [this] at copied ⊢
      exact ⟨(ih copied).1, fun h => absurd h run⟩
    rw [step, ite_eq_right (by simp [run])] at u_eq
    by_cases ends : 8 * data.size < t.bit + t.w
    · rw [ite_eq_left ends] at u_eq
      rw [u_eq] at copied ⊢
      obtain ⟨_, more⟩ := ih copied
      obtain ⟨steps, inside, less, s, found, same, rest⟩ := more run
      refine ⟨?_, fun h => by simp at h⟩
      simp only [Right]
      rw [rest (4 * data.size - m + 1) (by omega), Lzw.read, ite_eq_right (by have := same.to; omega)]
      have : ¬ t.bit + s.width ≤ 8 * data.size := by rw [← same.w]; omega
      simp [rule, this, bind, Except.bind]
    rw [ite_eq_right ends] at u_eq
    generalize hc : codeAt data t.bit t.w = c at u_eq
    simp only at u_eq
    -- What the definition does with this code
    have reads : ∀ (s : Lzw) (found : Array Nat) (k : Nat), Same code output s found t → t.to < front + count →
        Lzw.read data count (k + 1) s t.bit found = if c = 2 ^ code + 1 then .error (.damaged "there is an index for each pixel")
          else (s.step c).bind fun (string, next) => Lzw.read data count k next (t.bit + t.w) (found ++ string) := by
      intro s found k same less
      have w := same.w
      rw [read_code data count k s t.bit found (by have := same.to; omega) (by rw [Lzw.width]; omega) (by omega), ← w, hc, Lzw.stop, same.code_eq]
    have two : 2 ≤ 2 ^ code := Nat.pow_le_pow_right (n := 2) (by omega) h1
    by_cases clear : c = 2 ^ code
    · rw [ite_eq_left clear] at u_eq
      rw [u_eq] at copied ⊢
      obtain ⟨_, more⟩ := ih copied
      obtain ⟨steps, inside, less, s, found, same, rest⟩ := more run
      have w2 := two_bits same h1
      refine ⟨by simp only [run]; trivial, fun _ => ⟨by simp only; omega, by simp only; omega, less, .start code, found, ?_, ?_⟩⟩
      · exact same_begin h1 h8 colors rfl rfl same.to same.found_eq same.color
      · intro k hk
        rw [rest (k + 1) (by omega), reads s found k same less, ite_eq_right (by omega)]
        simp [Lzw.step, Lzw.clear, same.code_eq, clear, pure, Except.pure, Except.bind]
    rw [ite_eq_right clear] at u_eq
    by_cases stop : c = 2 ^ code + 1
    · rw [ite_eq_left stop] at u_eq
      rw [u_eq] at copied ⊢
      obtain ⟨_, more⟩ := ih copied
      obtain ⟨steps, inside, less, s, found, same, rest⟩ := more run
      refine ⟨?_, fun h => by simp at h⟩
      simp only [Right]
      rw [rest (4 * data.size - m + 1) (by omega), reads s found _ same less, ite_eq_left stop]
    rw [ite_eq_right stop] at u_eq
    by_cases outside : t.n < c
    · rw [ite_eq_left outside] at u_eq
      rw [u_eq] at copied ⊢
      obtain ⟨_, more⟩ := ih copied
      obtain ⟨steps, inside, less, s, found, same, rest⟩ := more run
      refine ⟨?_, fun h => by simp at h⟩
      simp only [Right]
      have : ¬ c ≤ s.largest := by rw [← same.n]; omega
      rw [rest (4 * data.size - m + 1) (by omega), reads s found _ same less, ite_eq_right stop]
      simp [Lzw.step, Lzw.clear, same.code_eq, clear, rule, this, bind, Except.bind]
    rw [ite_eq_right outside] at u_eq
    have u_to : u.to = t.to + t.length c := by rw [u_eq]
    have u_source : u.source = fun p => if t.to ≤ p ∧ p < t.to + t.length c then t.start c + (p - t.to) else t.source p := by rw [u_eq]
    have before : ∀ p, front ≤ p → p < t.to → p < front + count → output p = output (t.source p) := by
      intro p a b d
      have := copied p a (by omega) d
      simp only [u_source] at this
      rwa [ite_eq_right (by omega)] at this
    obtain ⟨_, more⟩ := ih before
    obtain ⟨steps, inside, less, s, found, same, rest⟩ := more run
    have from_there : front ≤ t.to := by rw [same.to]; omega
    have copies : ∀ k, k < t.length c → t.to + k < front + count → output (t.to + k) = output (t.start c + k) := by
      intro k a b
      have := copied (t.to + k) (by omega) (by omega) b
      simp only [u_source] at this
      rwa [ite_eq_left (by omega), Nat.add_sub_cancel_left] at this
    have small : c < 4096 := by
      have : c < 2 ^ t.w := by rw [← hc]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
      have : 2 ^ t.w ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) (by rw [same.w, Lzw.width]; omega)
      omega
    have w2 := two_bits same h1
    have one := length_one same clear stop (by omega) small
    have string := step_string same clear stop (by omega) small (by simpa using copies 0 one (by omega))
    have next : ∀ k, m + 1 + k = 4 * data.size + 1 → lzw code data count =
        Lzw.read data count k (following s (slice output (t.start c) (t.length c))) u.bit (found ++ slice output (t.start c) (t.length c)) := by
      intro k hk
      rw [rest (k + 1) (by omega), reads s found k same less, ite_eq_right stop, string, u_eq]
      rfl
    by_cases done : front + count ≤ t.to + t.length c
    · have status : u.status = .complete := by rw [u_eq]; simp only; rw [ite_eq_left done]
      refine ⟨?_, fun h => by rw [status] at h; simp at h⟩
      rw [status]
      simp only [Right]
      obtain ⟨k, hk⟩ : ∃ k, m + 1 + (k + 1) = 4 * data.size + 1 := ⟨4 * data.size - m - 1, by omega⟩
      have size : count ≤ (found ++ slice output (t.start c) (t.length c)).size := by
        rw [all_size, slice_length]
        have := same.to
        omega
      rw [next (k + 1) hk, Lzw.read, ite_eq_left size]
      congr 1
      apply Array.ext
      · simp; omega
      · intro i a b
        have a' : i < count := by simpa using b
        have value : (found ++ slice output (t.start c) (t.length c)).toList[i]? = Option.some (output (front + i)) := by
          rw [all_list, same.found_eq]
          have to := same.to
          by_cases old : i < found.size
          · rw [List.getElem?_append_left (by simpa using old)]
            simp [slice, old]
          · rw [List.getElem?_append_right (by simpa using Nat.not_lt.mp old), slice_length]
            have k : i - found.size < t.length c := by omega
            have := copies (i - found.size) k (by omega)
            simp only [slice, List.getElem?_map, List.getElem?_range k, Option.map_some, ← this]
            congr 2
            omega
        simp only [Array.getElem_ofFn, Array.getElem_extract, Nat.zero_add]
        rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)] at value
        exact Option.some.inj value
    · have status : u.status = .running := by rw [u_eq]; simp only; rw [ite_eq_right done]
      refine ⟨by rw [status]; trivial, fun _ => ⟨by rw [u_eq]; simp only; omega, by rw [u_eq]; simp only; omega, by omega, _, _, ?_, next⟩⟩
      exact same_step same clear stop (by omega) small (fun k hk => copies k hk (by omega)) one u_to
        (by rw [u_eq]) (by rw [u_eq]) (by rw [u_eq]) (by rw [u_eq])

theorem statement : Statement := by
  intro code data count m output h1 h8 some s colors copied
  exact (same_after code data count output h1 h8 some colors m copied).1

/-- info: 'Kotsubu.Spec.Places.statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms statement

end Kotsubu.Spec.Places
