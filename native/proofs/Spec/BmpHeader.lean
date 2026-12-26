import Spec.BmpLevels

/-! # What a valid bitmap says about the header and the colors -/

namespace Kotsubu.Spec.Bmp.Places

theorem get_at {f : File} {i : Nat} (inside : i < f.size) : f.get! i = f[i] := by
  change f.data[i]! = _
  rw [getElem!_pos _ _ (by simpa using inside)]
  rfl

theorem bind_ok {m : Read α} {next : α → Read β} {b : β} :
    (m >>= next) = .ok b ↔ ∃ a, m = .ok a ∧ next a = .ok b := by
  cases m <;> simp [Bind.bind, Except.bind]

theorem rule_ok {name : String} {b : Bool} {next : Unit → Read α} {x : α} :
    (rule name b >>= next) = .ok x ↔ b ∧ next () = .ok x := by
  cases b <;> simp [rule, Bind.bind, Except.bind]

theorem supported_ok {name : String} {b : Bool} {next : Unit → Read α} {x : α} :
    (supported name b >>= next) = .ok x ↔ b ∧ next () = .ok x := by
  cases b <;> simp [supported, Bind.bind, Except.bind]

theorem pure_ok {a b : α} : (pure a : Read α) = .ok b ↔ a = b := by
  exact Except.ok.injEq a b |>.to_iff

theorem byte_ok {f : File} {i : Nat} {next : Nat → Read α} {x : α} :
    (byte f i >>= next) = .ok x ↔ i < f.size ∧ next (f.get! i).toNat = .ok x := by
  by_cases h : i < f.size
  · simp [byte, h, get_at h, Bind.bind, Except.bind]
  · simp [byte, h, Bind.bind, Except.bind]

theorem little_size (f : File) (i n : Nat) :
    (∃ v, little f i n = .ok v) ↔ i + n ≤ f.size ∨ n = 0 := by
  induction n generalizing i with
  | zero => simp [little]
  | succ n ih =>
    simp only [little, byte_ok]
    simp only [bind_ok, pure_ok]
    have := ih (i + 1)
    constructor
    · rintro ⟨_, here, v, found, _⟩
      have := this.mp ⟨v, found⟩
      omega
    · intro enough
      obtain ⟨v, found⟩ := this.mpr (by omega)
      exact ⟨_, by omega, v, found, rfl⟩

theorem word_ok {f : File} {i n : Nat} {next : Nat → Read α} {x : α} :
    (little f i n >>= next) = .ok x ↔ (i + n ≤ f.size ∨ n = 0) ∧ next (word f i n) = .ok x := by
  rw [← little_size]
  unfold word
  cases little f i n <;> simp [Bind.bind, Except.bind, Except.toOption]

structure Known (f : File) (h : Header) : Prop where
  first : 26 ≤ f.size
  kind : [12, 40, 52, 56, 108, 124].contains h.size
  size : 14 + h.size ≤ f.size
  width : 0 < h.w
  height : 0 < h.h
  bits : h.depths.contains h.bits
  direction : (!h.down || h.compression ≠ 1 && h.compression ≠ 2) = true

theorem known {f : File} {h : Header} (ok : header f = .ok h) : layout f = h ∧ Known f h := by
  by_cases old : word f 14 4 = 12
  all_goals
    simp only [header, rule_ok, supported_ok, word_ok, pure_bind, pure_ok, old, ite_true, ite_false,
      decide_eq_true_eq, Bool.and_eq_true] at ok
    unfold layout
    simp only [old, ite_true, ite_false]
    have eq : _ := ok
    repeat' first | rcases eq with ⟨_, eq⟩
    exact ⟨rfl, by constructor <;> solve | assumption | grind⟩

theorem sizes {f : File} {h : Header} (k : Known f h) (w : h.w ≤ 8192) (height : h.h ≤ 8192)
    (pixels : h.w * h.h ≤ 4194304) (fit : colorsFit f h) : accepts f h := by
  simp only [accepts, k.kind, k.bits, k.direction, fit, Bool.and_eq_true, decide_eq_true_eq]
  cases k
  grind

theorem depths {f : File} {h : Header} (k : Known f h) :
    (h.bits ≤ 8 ∨ h.bits = 16 ∨ h.bits = 24 ∨ h.bits = 32) ∧
    ((h.compression = 1 ∨ h.compression = 2) → h.bits = 4 ∨ h.bits = 8) := by
  have d := k.bits
  unfold Header.depths at d
  split at d
  · split at d <;> simp at d <;> omega
  all_goals simp at d <;> omega

theorem extracted {f : File} {i n k : Nat} (size : i + n ≤ f.size) (inside : k < n) :
    (f.extract i (i + n)).get! k = f.get! (i + k) := by
  have hk : k < (f.extract i (i + n)).size := by rw [ByteArray.size_extract]; omega
  rw [get_at hk, ByteArray.getElem_extract, get_at (show i + k < f.size by omega)]

theorem black_color : black.color = blackPixel := solid 0 0 0

/-- The first bytes of each entry are blue, green and red, in that order.
    Bytes behind the table never contribute a color. -/
theorem table {f : File} {h : Header} {a : Array Light} (small : h.bits ≤ 8)
    (ok : h.table f = .ok a) :
    colorsFit f h ∧ ∀ i, palette f h i = ((Colors.table a).light i).color := by
  unfold Header.table part at ok
  rw [rule_ok, bind_ok] at ok
  simp only [rule_ok, pure_ok, decide_eq_true_eq] at ok
  obtain ⟨positive, data, ⟨room, rfl⟩, rfl⟩ := ok
  change 14 + h.size + entries h * entry h ≤ f.size at room
  constructor
  · rw [colorsFit, ite_eq_left small, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨positive, room⟩
  intro i
  let bytes := f.extract (14 + h.size) (14 + h.size + entries h * entry h)
  let sample (j : Nat) : Rat := (bytes.get! j).toNat
  let colors := Array.ofFn fun c : Fin (entries h) =>
    Light.solid (sample (c * entry h + 2)) (sample (c * entry h + 1)) (sample (c * entry h))
  change palette f h i = (colors.getD i black).color
  simp only [palette, colors, sample, bytes, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  by_cases inside : i < entries h
  · rw [ite_eq_left inside, dite_eq_left inside, Option.getD_some]
    have big : 3 ≤ entry h := by unfold entry; split <;> decide
    have more : i * entry h + entry h ≤ entries h * entry h := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ inside
    rw [solid]
    have same (k : Nat) (hk : k < 3) := extracted room (show i * entry h + k < entries h * entry h by omega)
    have last := same 0 (by decide)
    simp only [Nat.add_zero] at last
    rw [same 2 (by decide), same 1 (by decide), last]
    simp only [Nat.add_assoc]
  · rw [ite_eq_right inside, dite_eq_right inside, Option.getD_none, black_color]

theorem mask {f : File} {h : Header} {k : Nat} {c : Channel} (packed : h.compression ≠ 0)
    (present : k ≠ 3 ∨ alphaMask h)
    (ok : (do channel ((← little f (54 + 4 * k) 4) % 2 ^ h.bits)) = .ok c) :
    54 + 4 * k + 4 ≤ f.size ∧ contiguous f h k ∧ field f h k = c := by
  simp only [word_ok, channel, rule_ok, decide_eq_true_eq, pure_ok] at ok
  have active : ¬(k = 3 ∧ (!alphaMask h) = true) := by grind
  rw [field, ite_eq_right packed, ite_eq_right active, contiguous, decide_eq_true_eq]
  exact ⟨by omega, ok.2⟩

/-- A successful channel has precisely the mask represented in BMP_FIELD:
    a low run of ones shifted to the first bit. -/
theorem mask_shape {m : Nat} {c : Channel} (fits : m < 2 ^ 32) (ok : channel m = .ok c) :
    c.low + c.bits ≤ 32 ∧ m = (2 ^ c.bits - 1) * 2 ^ c.low := by
  simp only [channel, rule_ok, decide_eq_true_eq, pure_ok] at ok
  obtain ⟨contiguous, rfl⟩ := ok
  let ones := (List.range 32).filter m.testBit
  let low := ones.headD 0
  change low + ones.length ≤ 32 ∧ m = (2 ^ ones.length - 1) * 2 ^ low
  change ones = List.range' low ones.length at contiguous
  have bits (i : Nat) : m.testBit i ↔ low ≤ i ∧ i < low + ones.length := by
    have mem : m.testBit i ↔ i ∈ ones := by
      by_cases h : i < 32
      · simp [ones, h]
      · have out := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide) (by omega : 32 ≤ i)))
        simp [ones, out]
    rw [mem, contiguous, List.mem_range', List.length_range']
    simp only [Nat.one_mul]
    constructor
    · rintro ⟨j, _, rfl⟩; omega
    · intro inside; exact ⟨i - low, by omega, by omega⟩
  constructor
  · by_cases empty : ones = []
    · simp [low, empty]
    have size : 0 < ones.length := by
      cases e : ones with
      | nil => exact False.elim (empty e)
      | cons => simp
    have last := (bits (low + ones.length - 1)).mpr (by omega)
    by_cases inside : low + ones.length ≤ 32
    · exact inside
    have out := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits (Nat.pow_le_pow_right (by decide)
      (by omega : 32 ≤ low + ones.length - 1)))
    simp [out] at last
  · rw [← Nat.shiftLeft_eq]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Bool.eq_iff_iff, bits, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
    omega

def SameColors (f : File) (h : Header) (colors : Colors) : Prop :=
  colorsFit f h ∧ ∀ v, (color f h v).same (colors.light v).color

theorem masks {f : File} {h : Header} {colors : Colors} (large : ¬h.bits ≤ 8)
    (packed : h.compression ≠ 0) (ok : h.masks f = .ok colors) : SameColors f h colors := by
  simp only [Header.masks, rule_ok] at ok
  obtain ⟨_, more⟩ := ok
  obtain ⟨r, red, more⟩ := bind_ok.mp more
  obtain ⟨g, green, more⟩ := bind_ok.mp more
  obtain ⟨b, blue, more⟩ := bind_ok.mp more
  obtain ⟨_, cr, rfl⟩ := mask (k := 0) packed (.inl (by decide)) red
  obtain ⟨_, cg, rfl⟩ := mask (k := 1) packed (.inl (by decide)) green
  obtain ⟨room, cb, rfl⟩ := mask (k := 2) packed (.inl (by decide)) blue
  by_cases alpha : alphaMask h = true
  · have yes : (h.compression = 6 || 56 ≤ h.size) = true := alpha
    simp only [yes, ↓reduceIte] at more
    obtain ⟨a, raw, more⟩ := bind_ok.mp more
    obtain ⟨endMask, ca, rfl⟩ := mask (k := 3) packed (.inr alpha) raw
    simp only [rule_ok, pure_ok, Bool.and_eq_true, decide_eq_true_eq] at more
    obtain ⟨⟨⟨hr, hg⟩, hb⟩, rfl⟩ := more
    constructor
    · simp [colorsFit, large, packed, alpha, cr, cg, cb, ca, hr, hg, hb]
      omega
    · intro v
      rw [color, ite_eq_right large]
      exact channels _ _ _ _ _ hr hg hb
  · have no : ¬(h.compression = 6 || 56 ≤ h.size) = true := alpha
    rw [ite_eq_right no, ite_eq_right (show ¬(3 : Nat) = 4 by decide), pure_bind, rule_ok, pure_ok] at more
    simp only [Bool.and_eq_true, decide_eq_true_eq] at more
    obtain ⟨⟨⟨hr, hg⟩, hb⟩, rfl⟩ := more
    constructor
    · simp [colorsFit, large, packed, alpha, cr, cg, cb, hr, hg, hb]
      omega
    · intro v
      have absent : field f h 3 = ⟨0, 0⟩ := by simp [field, packed, alpha]
      simp only [color, large, ite_false, absent]
      exact channels _ _ _ _ _ hr hg hb

theorem meaning {f : File} {h : Header} {colors : Colors} (ok : h.meaning f = .ok colors) :
    SameColors f h colors := by
  rw [Header.meaning, rule_ok] at ok
  obtain ⟨_, ok⟩ := ok
  by_cases small : h.bits ≤ 8
  · rw [ite_eq_left small, bind_ok] at ok
    obtain ⟨a, found, eq⟩ := ok
    obtain ⟨fit, same⟩ := table small found
    cases pure_ok.mp eq
    refine ⟨fit, fun v => ?_⟩
    simp [color, small, same, Color.same]
  rw [ite_eq_right small] at ok
  by_cases packed : h.compression ≠ 0
  · rw [ite_eq_left packed] at ok
    exact masks small packed ok
  rw [ite_eq_right packed] at ok
  have usual : h.compression = 0 := by grind
  refine ⟨by simp [colorsFit, small, usual], fun v => ?_⟩
  split at ok <;> rename_i depth <;> cases pure_ok.mp ok
  all_goals
    simp only [color, field, small, usual, depth, ↓reduceIte]
    exact channels _ _ _ _ _ (by decide) (by decide) (by decide)

end Kotsubu.Spec.Bmp.Places
