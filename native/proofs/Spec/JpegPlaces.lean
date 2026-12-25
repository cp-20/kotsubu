import Spec.JpegScans

/-! # The codes of JPEG files as places among 16 bits

The definition reads a code bit by bit. Our reader looks at the next 16 bits at once: all codes
with n bits begin a range of these numbers, and longer codes come behind it. `length` and
`value` calculate with these ranges, and `step` is a small program that reads a square with
them, one code after the other. `Codes` and `Squares` say that both give what the definition says,
and `codes` and `squares` prove it. -/

namespace Kotsubu.Spec.Jpeg.Places

/-- The rules for a table (Spec/Jpeg.lean, readCodes). Its values are bytes. -/
def valid (c : Code) : Bool :=
  c.counts.length = 16 && c.counts.sum ≤ 256 && c.values.size = c.counts.sum && c.values.all (· < 256) &&
    (codes 1 0 c.counts).all fun (bits, code) => code + 1 < 2 ^ bits

/-- How many codes have n bits -/
def count (c : Code) (n : Nat) : Nat := if n = 0 then 0 else c.counts.getD (n - 1) 0

/-- How many have n bits at most -/
def upTo (c : Code) : (n : Nat) → Nat
  | 0 => 0
  | n + 1 => upTo c n + count c (n + 1)

/-- The first code with n bits -/
def first (c : Code) : (n : Nat) → Nat
  | 0 => 0
  | n + 1 => 2 * (first c n + count c n)

/-- 16 bits that begin with a code of n bits, or fewer, are below this. In C: limit[n] -/
def limit (c : Code) (n : Nat) : Nat := (first c n + count c n) * 2 ^ (16 - n)

/-- How many bits the code has that these 16 bits begin with, or 17 if there is none.
    In C: code_length() -/
def length (c : Code) (next : Nat) : Nat := ((List.range 16).map (· + 1)).find? (next < limit c ·) |>.getD 17

/-- The value of this code, if it has n bits. In C: symbol_of() -/
def value (c : Code) (next n : Nat) : Nat := c.values[upTo c (n - 1) + (next / 2 ^ (16 - n) - first c n)]!

/-- The n bits from bit i on, as a number. Behind the data there are only zeros. -/
def bitsAt (data : File) (i : Nat) : (n : Nat) → Nat
  | 0 => 0
  | n + 1 => 2 * bitsAt data i n + ((highBit data (i + n)).toOption.getD 0)

/-- If the definition finds a code, it's the one that the next 16 bits begin with. -/
def Codes : Prop :=
  ∀ (c : Code) (data : File) (i v stop : Nat), valid c → c.decode data i = .ok (v, stop) →
    let next := bitsAt data i 16
    length c next ≤ 16 ∧ stop = i + length c next ∧ v = value c next (length c next)

/- ---- A square ---- -/

inductive Status where
  | running
  /-- The square is complete. -/
  | complete
  /-- The data breaks a rule. Then the reader can do anything. -/
  | wrong
  deriving Repr, DecidableEq

structure State where
  status : Status
  /-- The next bit of the data -/
  bit : Nat
  /-- The next level, in zigzag order -/
  k : Nat
  levels : Nat → Int

/-- A table with another value for one level -/
def set (levels : Nat → Int) (k : Nat) (level : Int) : Nat → Int := fun i => if i = k then level else levels i

/-- Read the first level of a square. `before` is that of the last square with the same component. -/
def begin (dc : Code) (data : File) (before : Int) (bit : Nat) : State :=
  let next := bitsAt data bit 16
  let n := length dc next
  let size := value dc next n
  { status := if n = 17 ∨ 11 < size then .wrong else .running
    bit := bit + n + size
    k := 1
    levels := set (fun _ => 0) 0 (before + extend (bitsAt data (bit + n) size) size) }

/-- Read one code for the others. -/
def step (ac : Code) (data : File) (s : State) : State :=
  if s.status ≠ .running then s
  else
    let next := bitsAt data s.bit 16
    let n := length ac next
    let both := value ac next n
    let run := both / 16
    let size := both % 16
    let k := s.k + run + 1
    if n = 17 then { s with status := .wrong }
    else if size = 0 ∧ run < 15 then { s with status := if run = 0 then .complete else .wrong, bit := s.bit + n }
    else if 64 < k ∨ (size = 0 ∧ k = 64) ∨ 10 < size then { s with status := .wrong }
    else
      { status := if k = 64 then .complete else .running
        bit := s.bit + n + size
        k
        levels := if size = 0 then s.levels else set s.levels (k - 1) (extend (bitsAt data (s.bit + n) size) size) }

/-- After so many codes for the others -/
def after (dc ac : Code) (data : File) (before : Int) (bit : Nat) : Nat → State
  | 0 => begin dc data before bit
  | m + 1 => step ac data (after dc ac data before bit m)

/-- A scan with all bits of all levels (F.2), for samples with 8 bits -/
def sequential (parts : List Part) : Scan := { parts, progressive := false, bits := 8, first := 0, last := 63, high := 0, low := 0 }

/-- If the definition gives a square, the program is complete after 63 codes at most, with the same
    levels, and at the same bit. The first level of the square before has to keep the rule for its
    size. It is 0 at the start, and then that of a square for which this is known, too. -/
def Squares : Prop :=
  ∀ (p : Part) (data : File) (before : Int) (bit : Nat) (c : Cursor), valid p.dc → valid p.ac →
    (sequential [p]).fits before → (sequential [p]).square p data before { bit, ends := 0, k := 0, levels := blank } = .ok c →
    let s := after p.dc p.ac data before bit 63
    s.status = .complete ∧ s.bit = c.bit ∧ (∀ i, i < 64 → c.levels[i]? = some (s.levels i)) ∧ (sequential [p]).fits (s.levels 0)

/- ---- Bits ---- -/

theorem bit_small (data : File) (i : Nat) : (highBit data i).toOption.getD 0 < 2 := by
  unfold highBit
  cases byte data (i / 8) with
  | error e => simp [bind, Except.bind, Except.toOption]
  | ok v => simp [bind, Except.bind, pure, Except.pure, Except.toOption]; omega

theorem bitsAt_prefix (data : File) (i n k : Nat) : bitsAt data i (n + k) / 2 ^ k = bitsAt data i n := by
  induction k with
  | zero => simp
  | succ k ih =>
    have small := bit_small data (i + (n + k))
    rw [← ih, ← Nat.add_assoc, bitsAt, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    congr 1
    omega

theorem highBits_eq (data : File) (i n v : Nat) (h : highBits data i n = .ok v) : bitsAt data i n = v := by
  induction n generalizing v with
  | zero => simpa [highBits, bitsAt] using h
  | succ n ih =>
    unfold highBits at h
    cases ha : highBits data i n with
    | error e => simp [ha, bind, Except.bind] at h
    | ok a =>
      cases hb : highBit data (i + n) with
      | error e => simp [ha, hb, bind, Except.bind] at h
      | ok b =>
        simp [ha, hb, bind, Except.bind, pure, Except.pure] at h
        simp [bitsAt, ih a ha, hb, Except.toOption, h]

/- ---- Codes ---- -/

theorem below (c : Code) (next n : Nat) : next < limit c n ↔ next / 2 ^ (16 - n) < first c n + count c n :=
  (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).symm

theorem lengths : ∀ n, n < 17 → 1 ≤ n →
    (List.range 16).map (· + 1) = (List.range (n - 1)).map (· + 1) ++ n :: (List.range (16 - n)).map (· + (n + 1)) := by
  decide

/-- The first length whose codes reach this far -/
theorem length_eq (c : Code) (next n : Nat) (h1 : 1 ≤ n) (h16 : n ≤ 16) (hit : next < limit c n)
    (longer : ∀ m, 1 ≤ m → m < n → ¬next < limit c m) : length c next = n := by
  have : ((List.range 16).map (· + 1)).find? (next < limit c ·) = some n := by
    rw [List.find?_eq_some_iff_append]
    refine ⟨by simpa using hit, _, _, lengths n (by omega) h1, ?_⟩
    intro a ha
    simp only [List.mem_map, List.mem_range] at ha
    obtain ⟨m, hm, rfl⟩ := ha
    simpa using longer (m + 1) (by omega) (by omega)
  simp [length, this]

/-- After d bits, the definition is where the calculation says. -/
theorem decode_after (c : Code) (data : File) (i v stop : Nat) (rest : List Nat) (d : Nat) (left : d + rest.length = 16)
    (same : rest = c.counts.drop d) (longer : ∀ m, 1 ≤ m → m ≤ d → ¬bitsAt data i 16 < limit c m)
    (h : Jpeg.decode c.values data (i + d) (bitsAt data i d) (first c (d + 1)) (upTo c d) rest = .ok (v, stop)) :
    length c (bitsAt data i 16) ≤ 16 ∧ stop = i + length c (bitsAt data i 16) ∧
      v = value c (bitsAt data i 16) (length c (bitsAt data i 16)) := by
  induction rest generalizing d with
  | nil => simp [Jpeg.decode] at h
  | cons n rest ih =>
    have less : d + 1 ≤ 16 := by simp at left; omega
    have n_eq : count c (d + 1) = n := by
      have : c.counts[d]? = some n := by
        have := congrArg (·[0]?) same
        simpa using this.symm
      simp [count, List.getD, this]
    have front : bitsAt data i 16 / 2 ^ (16 - (d + 1)) = bitsAt data i (d + 1) := by
      have := bitsAt_prefix data i (d + 1) (16 - (d + 1))
      rwa [show d + 1 + (16 - (d + 1)) = 16 by omega] at this
    unfold Jpeg.decode at h
    cases hb : highBit data (i + d) with
    | error e => simp [hb, bind, Except.bind] at h
    | ok b =>
      have code_eq : 2 * bitsAt data i d + b = bitsAt data i (d + 1) := by simp [bitsAt, hb, Except.toOption]
      simp only [hb, bind, Except.bind, pure, Except.pure, code_eq] at h
      have reach := below c (bitsAt data i 16) (d + 1)
      rw [front, n_eq] at reach
      split at h
      · next hit =>
        have length_is := length_eq c (bitsAt data i 16) (d + 1) (by omega) less (reach.mpr hit) fun m h1 h2 => longer m h1 (by omega)
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [length_is]
        refine ⟨less, by omega, ?_⟩
        rw [value, front, Nat.add_sub_cancel, h.1]
      · next miss =>
        refine ih (d + 1) (by simp at left; omega) ?_ ?_ ?_
        · have := congrArg List.tail same
          simpa using this
        · intro m h1 h2
          by_cases last : m = d + 1
          · subst last; exact fun hit => miss (reach.mp hit)
          · exact longer m h1 (by omega)
        · rw [show first c (d + 1 + 1) = 2 * (first c (d + 1) + n) by rw [← n_eq]; rfl,
            show upTo c (d + 1) = upTo c d + n by rw [← n_eq]; rfl, ← Nat.add_assoc]
          exact h

theorem codes : Codes := by
  intro c data i v stop good h
  have sixteen : c.counts.length = 16 := by simp [valid] at good; exact good.1.1.1.1
  exact decode_after c data i v stop c.counts 0 (by omega) (by simp) (by intro m h1 h2; omega) h

/-- info: 'Kotsubu.Spec.Jpeg.Places.codes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms codes

/- ---- Squares ---- -/

/-- The program, from any state on -/
def run (ac : Code) (data : File) : Nat → State → State
  | 0, s => s
  | m + 1, s => run ac data m (step ac data s)

theorem run_step (ac : Code) (data : File) (m : Nat) (s : State) :
    run ac data m (step ac data s) = step ac data (run ac data m s) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => exact ih (step ac data s)

theorem after_eq (dc ac : Code) (data : File) (before : Int) (bit m : Nat) :
    after dc ac data before bit m = run ac data m (begin dc data before bit) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [after, ih, ← run_step]; rfl

theorem run_complete (ac : Code) (data : File) (m : Nat) (s : State) (h : s.status = .complete) : run ac data m s = s := by
  induction m with
  | zero => rfl
  | succ m ih => rw [run, step, ite_eq_left (by simp [h]), ih]

/-- The definition and the program have the same levels, and are at the same bit. -/
structure Same (c : Cursor) (s : State) : Prop where
  size : c.levels.size = 64
  bit : s.bit = c.bit
  levels : ∀ i, i < 64 → c.levels[i]? = some (s.levels i)

/-- There are more levels, or not. -/
def Going (c : Cursor) (s : State) : Prop := s.status = .running ∧ c.ends = 0 ∧ s.k = c.k ∧ 1 ≤ c.k ∧ c.k ≤ 63
def Done (c : Cursor) (s : State) : Prop := s.status = .complete ∧ (0 < c.ends ∨ 63 < c.k)

theorem put_levels (levels : Array Int) (known : Nat → Int) (k : Nat) (level : Int) (size : levels.size = 64)
    (same : ∀ i, i < 64 → levels[i]? = some (known i)) :
    ∀ i, i < 64 → (levels.setIfInBounds k level)[i]? = some (set known k level i) := by
  intro i hi
  unfold set
  rw [Array.getElem?_setIfInBounds]
  by_cases h : k = i
  · subst h; simp [size, hi]
  · rw [ite_eq_right h, ite_eq_right (fun e => h e.symm)]; exact same i hi

theorem value_small (c : Code) (next n : Nat) (good : valid c) : value c next n < 256 := by
  simp only [valid, Bool.and_eq_true] at good
  have all := good.1.2
  rw [Array.all_eq_true] at all
  unfold value
  generalize upTo c (n - 1) + (next / 2 ^ (16 - n) - first c n) = i
  by_cases h : i < c.values.size
  · rw [getElem!_pos c.values i h]; simpa using all i h
  · rw [getElem!_neg c.values i h]; decide

theorem step_same (parts : List Part) (ac : Code) (data : File) (c next : Cursor) (s : State) (good : valid ac)
    (same : Same c s) (going : Going c s) (h : (sequential parts).firstAc ac data c = .ok next) :
    Same next (step ac data s) ∧ (step ac data s).levels 0 = s.levels 0 ∧
      (Done next (step ac data s) ∨ (Going next (step ac data s) ∧ c.k < next.k)) := by
  obtain ⟨running, ends, k_eq, k1, k63⟩ := going
  unfold Scan.firstAc at h
  cases hd : ac.decode data c.bit with
  | error e => simp [hd, bind, Except.bind] at h
  | ok found =>
    obtain ⟨both, stop⟩ := found
    obtain ⟨n16, stop_eq, both_eq⟩ := codes ac data c.bit both stop good hd
    simp only [hd, bind, Except.bind] at h
    unfold step
    rw [ite_eq_right (by simp [running])]
    simp only [same.bit, ← both_eq]
    rw [ite_eq_right (by omega)]
    generalize length ac (bitsAt data c.bit 16) = n at *
    have low : (sequential parts).low = 0 := rfl
    have last : (sequential parts).last = 63 := rfl
    have bits : (sequential parts).bits = 8 := rfl
    by_cases zero : both % 16 = 0
    · rw [ite_eq_left zero] at h
      by_cases short : both / 16 < 15
      · -- The square ends here.
        rw [ite_eq_left short] at h
        rw [ite_eq_left ⟨zero, short⟩]
        simp only [Scan.endOfBand, rule, sequential, bind, Except.bind] at h
        by_cases none : both / 16 = 0
        · simp [none, highBits, pure, Except.pure] at h
          subst h
          refine ⟨⟨same.size, by simp [stop_eq], same.levels⟩, rfl, .inl ⟨by simp [none], .inl ?_⟩⟩
          simp
        · simp [none] at h
      · -- 16 zeros
        rw [ite_eq_right short] at h
        rw [ite_eq_right (by omega)]
        have run15 : both / 16 = 15 := by
          have : both < 256 := by rw [both_eq]; exact value_small ac _ _ good
          omega
        simp only [rule, last] at h
        by_cases room : c.k + 16 ≤ 63
        · simp [room, pure, Except.pure] at h
          subst h
          rw [ite_eq_right (by omega)]
          simp only [zero, ite_true]
          refine ⟨⟨same.size, by simp [stop_eq], same.levels⟩, by simp, .inr ⟨⟨?_, ends, ?_, ?_, ?_⟩, ?_⟩⟩
          · rw [ite_eq_right (by omega)]
          all_goals first | omega | (simp only; omega)
        · simp [room] at h
    · -- A level, behind some zeros
      rw [ite_eq_right zero] at h
      rw [ite_eq_right (by omega)]
      simp only [rule, low, last, bits] at h
      by_cases few : both % 16 ≤ 10
      · by_cases room : c.k + both / 16 ≤ 63
        · cases hb : highBits data stop (both % 16) with
          | error e => simp [few, room, hb] at h
          | ok b =>
            simp [few, room, hb, pure, Except.pure, Cursor.put] at h
            subst h
            have value_eq := highBits_eq data stop (both % 16) b hb
            rw [ite_eq_right (by omega)]
            simp only [zero, ite_false]
            rw [← stop_eq, value_eq, k_eq, show c.k + both / 16 + 1 - 1 = c.k + both / 16 by omega]
            refine ⟨⟨by simp [same.size], by simp, put_levels c.levels s.levels _ _ same.size same.levels⟩, ?_, ?_⟩
            · simp only [set]; rw [ite_eq_right (by omega)]
            · by_cases full : c.k + both / 16 + 1 = 64
              · exact .inl ⟨by simp [full], .inr (by simp only; omega)⟩
              · refine .inr ⟨⟨by simp [full], ends, rfl, ?_, ?_⟩, ?_⟩
                all_goals first | omega | (simp only; omega)
        · simp [few, room] at h
      · simp [few] at h

theorem run_same (parts : List Part) (ac : Code) (data : File) (good : valid ac) (m fuel : Nat) (c last : Cursor) (s : State)
    (same : Same c s) (state : Done c s ∨ (Going c s ∧ 64 ≤ c.k + m)) (enough : m ≤ fuel)
    (h : (sequential parts).codes ((sequential parts).firstAc ac data) fuel c = .ok last) :
    (run ac data m s).status = .complete ∧ Same last (run ac data m s) ∧ (run ac data m s).levels 0 = s.levels 0 := by
  induction m generalizing fuel c s with
  | zero =>
    rcases state with done | ⟨going, room⟩
    · have : last = c := by
        cases fuel with
        | zero => simpa [Scan.codes] using h.symm
        | succ f =>
          rw [Scan.codes, ite_eq_left (by have := done.2; simp only [sequential]; omega)] at h
          simpa using h.symm
      subst this
      exact ⟨done.1, same, rfl⟩
    · have := going.2.2.2.2; omega
  | succ m ih =>
    rcases state with done | ⟨going, room⟩
    · have : last = c := by
        cases fuel with
        | zero => simpa [Scan.codes] using h.symm
        | succ f =>
          rw [Scan.codes, ite_eq_left (by have := done.2; simp only [sequential]; omega)] at h
          simpa using h.symm
      subst this
      rw [run_complete ac data _ s done.1]
      exact ⟨done.1, same, rfl⟩
    · obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
      have ends := going.2.1
      have k63 := going.2.2.2.2
      rw [Scan.codes, ite_eq_right (by simp only [sequential]; omega)] at h
      cases hn : (sequential parts).firstAc ac data c with
      | error e => simp [hn, bind, Except.bind] at h
      | ok next =>
        simp only [hn, bind, Except.bind] at h
        obtain ⟨same', first', state'⟩ := step_same parts ac data c next s good same going hn
        have := ih f next (step ac data s) same' (state'.imp id fun ⟨going', further⟩ => ⟨going', by omega⟩) (by omega) h
        exact ⟨this.1, this.2.1, by rw [run, this.2.2, first']⟩

theorem extend_large (v n : Nat) (size : 11 < n) (small : v < 2 ^ n) : extend v n ≤ -2048 ∨ 2048 ≤ extend v n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have two : 2 ^ (m + 1) = 2 * 2 ^ m := Nat.pow_succ'
  have large : 2 ^ 11 ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
  have cast : (2 : Int) ^ (m + 1) = ((2 ^ (m + 1) : Nat) : Int) := by simp
  unfold extend
  rw [cast, Nat.add_sub_cancel]
  split <;> omega

theorem fits_iff (parts : List Part) (level : Int) : (sequential parts).fits level = true ↔ -1024 ≤ level ∧ level ≤ 1023 := by
  have : (sequential parts).fits level = (decide (-(2 ^ (8 + 2)) < level + 2 ^ 0) && decide (level < 2 ^ (8 + 2))) := rfl
  rw [this, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
  constructor <;> intro h <;> omega

theorem bitsAt_small (data : File) (i n : Nat) : bitsAt data i n < 2 ^ n := by
  induction n with
  | zero => simp [bitsAt]
  | succ n ih => have := bit_small data (i + n); rw [bitsAt, Nat.pow_succ]; omega

theorem squares : Squares := by
  intro p data before bit c dc ac fits h
  simp only [after_eq]
  unfold Scan.square at h
  have first0 : ¬(sequential [p]).first > 0 := by simp [sequential]
  have high0 : (sequential [p]).high = 0 := rfl
  simp only [first0, high0, ite_false, ite_true] at h
  unfold Scan.firstDc at h
  cases hd : p.dc.decode data bit with
  | error e => simp [hd, bind, Except.bind] at h
  | ok found =>
    obtain ⟨size, stop⟩ := found
    obtain ⟨n16, stop_eq, size_eq⟩ := codes p.dc data bit size stop dc hd
    cases hb : highBits data stop size with
    | error e => simp [hd, hb, bind, Except.bind] at h
    | ok b =>
      have value_eq := highBits_eq data stop size b hb
      have low : (2 : Int) ^ (sequential [p]).low = 1 := by simp [sequential]
      simp only [hd, hb, bind, Except.bind, rule, low, Int.mul_one] at h
      by_cases ok : (sequential [p]).fits (before + extend b size)
      · simp only [ok, ite_true, pure, Except.pure] at h
        have small : size ≤ 11 := by
          have b_small : b < 2 ^ size := by rw [← value_eq]; exact bitsAt_small data stop size
          have before_fits := (fits_iff [p] before).mp fits
          have level_fits := (fits_iff [p] _).mp ok
          by_cases large : 11 < size
          · have := extend_large b size large b_small
            omega
          · omega
        cases ha : (sequential [p]).codes ((sequential [p]).firstAc p.ac data) 64
            (({ bit := stop + size, ends := 0, k := 0, levels := blank } : Cursor).put (before + extend b size)) with
        | error e => simp [ha] at h
        | ok last =>
          simp only [ha, Except.ok.injEq] at h
          have started : begin p.dc data before bit = { status := .running, bit := stop + size, k := 1, levels := set (fun _ => 0) 0 (before + extend b size) } := by
            unfold begin
            simp only [← size_eq, ← stop_eq, value_eq]
            rw [ite_eq_right (by omega)]
          have same : Same (({ bit := stop + size, ends := 0, k := 0, levels := blank } : Cursor).put (before + extend b size)) (begin p.dc data before bit) := by
            rw [started]
            refine ⟨by simp [Cursor.put, blank], rfl, put_levels blank (fun _ => 0) 0 _ (by simp [blank]) ?_⟩
            intro i hi
            simp [blank, hi]
          have result := run_same [p] p.ac data ac 63 64 _ last _ same
            (.inr ⟨by rw [started]; exact ⟨rfl, rfl, rfl, by simp [Cursor.put], by simp [Cursor.put]⟩, by simp [Cursor.put]⟩) (by omega) ha
          subst h
          refine ⟨result.1, result.2.1.bit, result.2.1.levels, ?_⟩
          rw [result.2.2, started]
          simpa [set] using ok
      · simp [ok] at h

/-- info: 'Kotsubu.Spec.Jpeg.Places.squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms squares

/- ---- Examples ---- -/

/-- Bytes that look like random ones. Half of the bits are more often zeros, so that codes are short. -/
def noise (seed size : Nat) : File :=
  let next (x : Nat) := (x * 48271) % 2147483647
  let numbers := (List.range (2 * size)).foldl (fun (all, x) _ => (x :: all, next x)) (([] : List Nat), next (next (seed + 1))) |>.1
  ⟨(numbers.take size).zip (numbers.drop size) |>.map (fun (a, b) => ((a / 256) % 256 &&& (if seed % 2 = 0 then 255 else (b / 256) % 256)).toUInt8) |>.toArray⟩

/-- A code with all lengths, whose last one ends a square, and a code with a single value -/
def odd : List Code := [
  { counts := .replicate 16 1, values := #[1, 2, 0x11, 3, 0x21, 4, 0xf0, 5, 0x81, 6, 0x12, 7, 8, 9, 10, 0] },
  { counts := 1 :: .replicate 15 0, values := #[3] }]

def tables : List Code := typical.map (·.2) ++ odd

#guard tables.all valid
#guard !valid { counts := 2 :: .replicate 15 0, values := #[0, 1] }

/-- Codes, for one place in the data: does this statement hold, and does the definition find a code? -/
def codeHolds (c : Code) (data : File) (i : Nat) : Bool × Bool :=
  match c.decode data i with
  | .ok (v, stop) => let n := length c (bitsAt data i 16); (n ≤ 16 && stop = i + n && v = value c (bitsAt data i 16) n, true)
  | .error _ => (true, false)

#guard tables.all fun c => (List.range 4).all fun seed =>
  let found := (List.range 330).map (codeHolds c (noise seed 40))
  found.all (·.1) && 90 < found.countP (·.2)

/-- Squares, in the same way. Also: does the square have its last level? -/
def squareHolds (dc ac : Code) (data : File) (before : Int) (bit : Nat) : Bool × Bool × Bool :=
  let p : Part := { across := 1, down := 1, dc, ac }
  match (sequential [p]).square p data before { bit, ends := 0, k := 0, levels := blank } with
  | .ok c =>
    let s := after dc ac data before bit 63
    (s.status = .complete && s.bit = c.bit && (List.range 64).all fun i => c.levels[i]? = some (s.levels i), true, c.levels[63]! ≠ 0)
  | .error _ => (true, false, false)

/-- For many places in the data: how many squares does the definition find, and how many with a last level? -/
def countSquares (dc ac : Code) (seed : Nat) : Option (Nat × Nat) :=
  let found := (List.range 300).map (squareHolds dc ac (noise seed 200) (-5))
  if found.all (·.1) then some (found.countP (·.2.1), found.countP (·.2.2)) else none

-- Most random bits are squares that end early. With the third code, squares are full, or have too many levels.
#guard ([(0, 2, 0), (1, 3, 1), (0, 4, 1), (1, 4, 3), (0, 4, 5)].map fun (dc, ac, seed) => countSquares tables[dc]! tables[ac]! seed) ==
  [some (300, 0), some (300, 0), some (285, 285), some (284, 284), some (282, 282)]

end Kotsubu.Spec.Jpeg.Places
