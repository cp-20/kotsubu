import Spec.WriterTop

/-! # The table of entries for writing

native/vp8l-any.c puts the codes for all items into one table. `FillEntries.run` and `FillRaw.run` are fill_entries() and fill_raw()
there. An entry has the bits of its code, or up to six bits as they are. -/

namespace Kotsubu.Spec.Writer.Followed

/-- A code with at most 15 bits gets an entry with these bits. -/
theorem entry_code {code : Nat} (few : code >>> 16 ≤ 15) (small : code &&& 65535 < 2 ^ (code >>> 16)) : Entry (entry code) (code >>> 16) (code &&& 65535).testBit := by
  have low : code >>> 16 &&& 15 = code >>> 16 := by
    rw [show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  have is := entry_of small few
  have same : entry code = if code >>> 16 = 0 then 0 else ((code &&& 65535) <<< (64 - code >>> 16)) % 2 ^ 64 ||| code >>> 16 := by
    simp only [entry, low, show (64 + (2 ^ 32 - code >>> 16)) % 2 ^ 32 = 64 - code >>> 16 by omega]
    by_cases none : code >>> 16 = 0
    · simp [none]
    · rw [if_neg none, if_pos (by simpa using none)]
  rw [same]; exact is

/-- fill_entries() fills the first n entries, and changes no others. -/
theorem FillEntries.filled {a : FillEntries.State} {n fuel : Nat} (number : a.n = n) (enough : n ≤ fuel) :
    ∀ j, (FillEntries.run fuel a).entries j = if j < n then entry (a.codes j) else a.entries j := by
  have all := loop_keeps (more := more1) (step := step1 fuel)
    (fun s => s.codes = a.codes ∧ s.n = n ∧ ∃ i : Nat, s.i = i ∧ i ≤ n ∧ ∀ j, s.entries j = if j < i then entry (a.codes j) else a.entries j) (fun s => (s.n - s.i).toNat) (by
    rintro s ⟨codes, n', i, now, less, done⟩ m
    simp only [more1, decide_eq_true_eq] at m
    refine ⟨⟨codes, n', i + 1, by show s.i + 1 = _; omega, by omega, fun j => ?_⟩, by show (s.n - (s.i + 1)).toNat < _; omega⟩
    show (if j = s.i.toNat then entry (s.codes s.i.toNat) else s.entries j) = _
    rw [show s.i.toNat = i by omega, codes, done j]
    by_cases e : j = i
    · subst e; rw [if_pos rfl, if_pos (by omega)]
    · by_cases l : j < i
      · rw [if_neg e, if_pos l, if_pos (by omega)]
      · rw [if_neg e, if_neg l, if_neg (by omega)])
    fuel { a with i := 0 } ⟨rfl, number, 0, rfl, Nat.zero_le _, fun j => by rw [if_neg (by omega)]⟩ (by show (a.n - 0).toNat ≤ _; omega)
  show ∀ j, (loop fuel more1 (step1 fuel) { a with i := 0 }).entries j = _
  generalize loop fuel more1 (step1 fuel) { a with i := 0 } = s at all
  obtain ⟨⟨-, n', i, now, less, done⟩, stop⟩ := all
  simp only [more1, decide_eq_false_iff_not] at stop
  obtain rfl : i = n := by omega
  exact done

/-- The code for the bits of the number y behind its highest one -/
def rawCode (y : Nat) : Nat := ((Nat.log2 y <<< 16) % 2 ^ 32) ||| ((y + (2 ^ 32 - ((1 <<< Nat.log2 y) % 2 ^ 32))) % 2 ^ 32)

theorem rawCode_is : ∀ y < 128, 1 ≤ y → rawCode y >>> 16 = Nat.log2 y ∧ rawCode y &&& 65535 = y - 2 ^ Nat.log2 y ∧ Nat.log2 y ≤ 6 ∧ y - 2 ^ Nat.log2 y < 2 ^ Nat.log2 y := by decide

theorem raw_place {x j : Nat} (e : j = 2112 + x) : j - 2112 = x := by omega

theorem FillRaw.step_is (fuel : Nat) (s : FillRaw.State) : (FillRaw.step1 fuel s).x = (s.x + 1) % 2 ^ 32 ∧ (FillRaw.step1 fuel s).table = fun j => if j = (2112 + s.x) % 2 ^ 32 then
    entry (((((31 - (31 - Nat.log2 s.x : Int)) % 2 ^ 32).toNat <<< 16) % 2 ^ 32) ||| ((s.x + (2 ^ 32 - ((1 <<< ((31 - (31 - Nat.log2 s.x : Int)) % 2 ^ 32).toNat) % 2 ^ 32))) % 2 ^ 32)) else s.table j := ⟨rfl, rfl⟩

/-- One entry more -/
theorem FillRaw.step_fills {fuel : Nat} {s : FillRaw.State} {first : Nat → Nat} (some : 1 ≤ s.x) (m : s.x < 128) (done : ∀ j, s.table j = if 2113 ≤ j ∧ j < 2112 + s.x then entry (rawCode (j - 2112)) else first j) :
    (FillRaw.step1 fuel s).x = s.x + 1 ∧ ∀ j, (FillRaw.step1 fuel s).table j = if 2113 ≤ j ∧ j < 2112 + (s.x + 1) then entry (rawCode (j - 2112)) else first j := by
  obtain ⟨h1, h2⟩ := FillRaw.step_is fuel s
  have few := (rawCode_is s.x m some).2.2.1
  have bits : ((31 - (31 - Nat.log2 s.x : Int)) % 2 ^ 32).toNat = Nat.log2 s.x := by omega
  rw [bits] at h2
  generalize FillRaw.step1 fuel s = t at h1 h2 ⊢
  refine ⟨by rw [h1]; omega, fun j => ?_⟩
  rw [h2]
  show (if j = (2112 + s.x) % 2 ^ 32 then entry (rawCode s.x) else s.table j) = _
  rw [show (2112 + s.x) % 2 ^ 32 = 2112 + s.x by omega, done j]
  by_cases e : j = 2112 + s.x
  · rw [if_pos e, if_pos (by omega), raw_place e]
  · by_cases l : 2113 ≤ j ∧ j < 2112 + s.x
    · rw [if_neg e, if_pos l, if_pos (by omega)]
    · rw [if_neg e, if_neg l, if_neg (by omega)]

theorem FillRaw.loop_fills {a d : FillRaw.State} {fuel : Nat} {first : Nat → Nat} (begin : a.x = 1) (table : a.table = first) (enough : 128 ≤ fuel) (is : loop fuel FillRaw.more1 (FillRaw.step1 fuel) a = d) :
    ∀ j, d.table j = if 2113 ≤ j ∧ j < 2240 then entry (rawCode (j - 2112)) else first j := by
  have all := loop_keeps (more := FillRaw.more1) (step := FillRaw.step1 fuel)
    (fun s => 1 ≤ s.x ∧ s.x ≤ 128 ∧ ∀ j, s.table j = if 2113 ≤ j ∧ j < 2112 + s.x then entry (rawCode (j - 2112)) else first j) (fun s => 128 - s.x) (by
    rintro s ⟨some, less, done⟩ m
    simp only [FillRaw.more1, decide_eq_true_eq] at m
    obtain ⟨h1, h2⟩ := FillRaw.step_fills (fuel := fuel) some m done
    generalize FillRaw.step1 fuel s = t at h1 h2 ⊢
    refine ⟨⟨by omega, by omega, fun j => ?_⟩, by omega⟩
    rw [h1]; exact h2 j)
    fuel a ⟨by omega, by omega, fun j => by rw [begin, table, if_neg (by omega)]⟩ (by omega)
  rw [is] at all
  obtain ⟨⟨some, less, done⟩, stop⟩ := all
  simp only [FillRaw.more1, decide_eq_false_iff_not] at stop
  have e : 2112 + d.x = 2240 := by omega
  intro j
  rw [done j, e]

/-- fill_raw() fills the entries for up to six bits as they are, and changes no others. -/
theorem FillRaw.filled {a : FillRaw.State} {fuel : Nat} (enough : 128 ≤ fuel) :
    ∀ j, (FillRaw.run fuel a).table j = if 2113 ≤ j ∧ j < 2240 then entry (rawCode (j - 2112)) else a.table j :=
  FillRaw.loop_fills (a := { a with bits := 0, x := 1 }) (d := loop fuel FillRaw.more1 (FillRaw.step1 fuel) { a with bits := 0, x := 1 }) rfl rfl enough rfl

/-- **The item for n bits as they are has an entry with exactly these bits.** -/
theorem raw_entry {n v : Nat} (few : n ≤ 6) (small : v < 2 ^ n) : Entry (entry (rawCode (2 ^ n + v))) n v.testBit := by
  have most : 2 ^ n ≤ 2 ^ 6 := Nat.pow_le_pow_right (by decide) few
  have some := Nat.two_pow_pos n
  have log : Nat.log2 (2 ^ n + v) = n := by
    rw [Nat.log2_eq_iff (by omega), Nat.pow_succ]; omega
  obtain ⟨h1, h2, h3, h4⟩ := rawCode_is (2 ^ n + v) (by omega) (by omega)
  rw [log] at h1 h2 h3 h4
  have := entry_code (code := rawCode (2 ^ n + v)) (by rw [h1]; omega) (by rw [h1, h2]; exact h4)
  rw [h1, h2, show 2 ^ n + v - 2 ^ n = v by omega] at this
  exact this

end Kotsubu.Spec.Writer.Followed
