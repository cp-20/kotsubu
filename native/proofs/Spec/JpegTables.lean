import Spec.Jpeg
import Spec.ReadFacts
import Spec.JpegTablesFollowed

/-! # A component of a JPEG file has the steps and bits that the file says

The proofs of the reader use a program of their own (native/proofs/memory/jpeg-tables.h), and
JpegTablesFollowed.lean is a translation of it. It follows any table, any level and any component.
Here, it has the numbers of the definition after each segment of a valid file, and never says that
such a file breaks a rule. -/

namespace Kotsubu.Spec.Jpeg.TablesSame

open TablesFollowed ReadFacts

/-- The bytes of a segment, as C reads them -/
def Reads (f : File) (data : Nat → Nat) : Prop := ∀ i, i < f.size → data i = (f.get! i).toNat

/- ---- DQT ---- -/

/-- The program knows step k of the last table with this number. -/
structure HasTable (number k : Nat) (steps : Steps) (s : SaidDqt) : Prop where
  fine : s.wrong = 0
  known : s.known = if (steps.lookup number).isSome then 1 else 0
  step : ∀ table, steps.lookup number = some table → s.step = (table[k]! : Nat)

/-- A file has no tables at first. -/
theorem file_right (any : Any) (s : TablesFollowed.State) (number k : Nat) : HasTable number k [] (jpegSaysFile any s).saidDqt := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [jpegSaysFile]

/-- The data of a TIFF file goes on with the tables of another one. CBMC proves that the reader has what the program knew there. -/
theorem again_right {any : Any} {s t : TablesFollowed.State} {number k : Nat} {all : Steps} (has : HasTable number k all s.saidDqt) :
    HasTable number k all (jpegSaysAgain any t s.saidDqt.known s.saidDqt.step).saidDqt := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [jpegSaysAgain, jpegSaysFile]
  · exact has.known
  · exact has.step

/-- What it does with a segment that has n bytes. It has fewer than n tables. -/
def tables (any : Any) (data : Nat → Nat) (n : Nat) : Nat → TablesFollowed.State → TablesFollowed.State
  | 0, s => s
  | most + 1, s => if s.saidDqt.at < n then tables any data n most (jpegSaysTable any s data n) else s

/-- The same for the component: nothing about it changes. -/
def SameComponent (s t : SaidDqt) : Prop := t.begun = s.begun ∧ t.kept = s.kept ∧ t.first = s.first ∧ t.low = s.low

theorem get_small (f : File) (i : Nat) : (f.get! i).toNat < 256 := UInt8.toNat_lt _

theorem big_one {f : File} {i x : Nat} (h : big f i 1 = .ok x) : i < f.size ∧ x = (f.get! i).toNat := by
  by_cases inside : i < f.size
  · simp [big, byte, inside, Bind.bind, Except.bind, pure, Except.pure] at h
    exact ⟨inside, by rw [get_at inside]; exact h.symm⟩
  · simp [big, byte, inside, Bind.bind, Except.bind] at h

theorem big_two {f : File} {i x : Nat} (h : big f i 2 = .ok x) : i + 1 < f.size ∧ x = (f.get! i).toNat * 256 + (f.get! (i + 1)).toNat := by
  by_cases inside : i + 1 < f.size
  · have before : i < f.size := by omega
    simp [big, byte, inside, before, Bind.bind, Except.bind, pure, Except.pure] at h
    exact ⟨inside, by rw [get_at inside, get_at before]; exact h.symm⟩
  · by_cases before : i < f.size <;> simp [big, byte, inside, before, Bind.bind, Except.bind, pure, Except.pure] at h

theorem size_bits : ∀ b, b < 256 → ((((b : Nat) : Int) >>> 4) % 2 ^ 32).toNat = b / 16 := by decide +kernel
theorem number_bits : ∀ b, b < 256 → ((Int.bmod ((((((b : Nat) : Int) % 2 ^ 32).toNat &&& 15) : Nat) : Int) (2 ^ 32)) % 2 ^ 32).toNat = b % 16 := by
  decide +kernel

/-- One table -/
theorem table_right {f : File} {data : Nat → Nat} {any : Any} {number k : Nat} {all : Steps} {s : TablesFollowed.State} {values : List Nat}
    (reads : Reads f data) (small : f.size < 2 ^ 31) (one : any.steps = number) (level : any.level = k) (four : number < 4) (inside : k < 64)
    (has : HasTable number k all s.saidDqt) (there : s.saidDqt.at < f.size)
    (bytes : (f.get! s.saidDqt.at).toNat / 16 + 1 ≤ 2) (numbers : (f.get! s.saidDqt.at).toNat % 16 ≤ 3)
    (length : values.length = 64)
    (each : ∀ j (h : j < 64), big f (s.saidDqt.at + 1 + ((f.get! s.saidDqt.at).toNat / 16 + 1) * j) ((f.get! s.saidDqt.at).toNat / 16 + 1) = .ok (values[j]'(by omega))) :
    HasTable number k (((f.get! s.saidDqt.at).toNat % 16, values.toArray) :: all) (jpegSaysTable any s data f.size).saidDqt ∧
    (jpegSaysTable any s data f.size).saidDqt.at = s.saidDqt.at + 1 + ((f.get! s.saidDqt.at).toNat / 16 + 1) * 64 ∧
    s.saidDqt.at + 1 + ((f.get! s.saidDqt.at).toNat / 16 + 1) * 64 ≤ f.size ∧
    SameComponent s.saidDqt (jpegSaysTable any s data f.size).saidDqt := by
  obtain ⟨fine, known, step⟩ := has
  have b := get_small f s.saidDqt.at
  have steps_cast : (any.steps % 2 ^ 32).toNat = number := by rw [one]; omega
  have level_cast : (any.level % 2 ^ 32).toNat = k := by rw [level]; omega
  have value : (values.toArray)[k]! = values[k] := by simp [getElem!_pos, length, inside]
  have last := each 63 (by omega)
  have mine := each k inside
  unfold jpegSaysTable
  rw [reads _ there, size_bits _ b, number_bits _ b, steps_cast, level_cast]
  generalize (f.get! s.saidDqt.at).toNat = head at *
  have begin : (s.saidDqt.at + 1) % 2 ^ 32 = s.saidDqt.at + 1 := by omega
  have left : (f.size + (2 ^ 32 - (s.saidDqt.at + 1))) % 2 ^ 32 = f.size - (s.saidDqt.at + 1) := by omega
  simp only [begin, left]
  have cases : head / 16 = 0 ∨ head / 16 = 1 := by omega
  rcases cases with wide | wide
  · rw [wide] at last mine ⊢
    obtain ⟨room, -⟩ := big_one last
    obtain ⟨here, is⟩ := big_one mine
    have place : (s.saidDqt.at + 1 + k) % 2 ^ 32 = s.saidDqt.at + 1 + (0 + 1) * k := by omega
    have enough : ¬f.size - (s.saidDqt.at + 1) < 64 := by omega
    have few : ¬3 < head % 16 := by omega
    have few' : ¬3 < number := by omega
    by_cases same : head % 16 = number
    · simp [fine, enough, few', same, inside, place, reads _ (show s.saidDqt.at + 1 + k < f.size by omega)]
      refine ⟨⟨?_, ?_, ?_⟩, by omega, by omega, rfl, rfl, rfl, rfl⟩
      · simp
      · simp
      · intro table found
        simp at found
        subst found
        simp [value, is]
    · have other : List.lookup number ((head % 16, values.toArray) :: all) = List.lookup number all := by
        have : (number == head % 16) = false := by simp; omega
        simp only [List.lookup_cons, this]
      simp [fine, enough, few, same]
      refine ⟨⟨?_, ?_, ?_⟩, by omega, by omega, rfl, rfl, rfl, rfl⟩
      · simp
      · simpa only [other] using known
      · intro table found
        exact step table (by simpa only [other] using found)
  · rw [wide] at last mine ⊢
    obtain ⟨room, -⟩ := big_two last
    obtain ⟨here, is⟩ := big_two mine
    have twice : (2 * k) % 2 ^ 32 = 2 * k := by omega
    have place : (s.saidDqt.at + 1 + 2 * k) % 2 ^ 32 = s.saidDqt.at + 1 + (1 + 1) * k := by omega
    have next : (s.saidDqt.at + 1 + (1 + 1) * k + 1) % 2 ^ 32 = s.saidDqt.at + 1 + (1 + 1) * k + 1 := by omega
    have enough : ¬f.size - (s.saidDqt.at + 1) < 128 := by omega
    have few : ¬3 < head % 16 := by omega
    have few' : ¬3 < number := by omega
    by_cases same : head % 16 = number
    · simp only [twice, place, next, reads _ here, reads _ (show s.saidDqt.at + 1 + (1 + 1) * k < f.size by omega)]
      simp [fine, enough, few', same, inside]
      refine ⟨⟨?_, ?_, ?_⟩, by omega, by omega, rfl, rfl, rfl, rfl⟩
      · rfl
      · simp
      · intro table found
        simp at found
        subst found
        simp [value, is]
    · have other : List.lookup number ((head % 16, values.toArray) :: all) = List.lookup number all := by
        have : (number == head % 16) = false := by simp; omega
        simp only [List.lookup_cons, this]
      simp [fine, enough, few, same]
      refine ⟨⟨?_, ?_, ?_⟩, by omega, by omega, rfl, rfl, rfl, rfl⟩
      · simp
      · simpa only [other] using known
      · intro table found
        exact step table (by simpa only [other] using found)

/-- All tables of a segment, from the one at `at` on. The program ends where the segment ends. -/
theorem tables_from {f : File} {data : Nat → Nat} {any : Any} {number k : Nat} (reads : Reads f data) (small : f.size < 2 ^ 31)
    (one : any.steps = number) (level : any.level = k) (four : number < 4) (inside : k < 64) :
    ∀ (most : Nat) (s : TablesFollowed.State) (all : Steps) {new : Steps}, s.saidDqt.at ≤ f.size → f.size - s.saidDqt.at ≤ most → HasTable number k all s.saidDqt →
      readSteps f s.saidDqt.at all most = .ok new →
      HasTable number k new (tables any data f.size most s).saidDqt ∧ (tables any data f.size most s).saidDqt.at = f.size ∧
        SameComponent s.saidDqt (tables any data f.size most s).saidDqt := by
  intro most
  induction most with
  | zero =>
    intro s all new fits enough has read
    simp only [readSteps, Except.ok.injEq] at read
    subst read
    exact ⟨has, by simp only [tables]; omega, rfl, rfl, rfl, rfl⟩
  | succ most ih =>
    intro s all new fits enough has read
    unfold readSteps at read
    by_cases ended : s.saidDqt.at = f.size
    · simp only [ended, ite_true, pure, Except.pure, Except.ok.injEq] at read
      subst read
      have stop : ¬s.saidDqt.at < f.size := by omega
      simp only [tables, stop, ite_false]
      exact ⟨has, ended, rfl, rfl, rfl, rfl⟩
    · have there : s.saidDqt.at < f.size := by omega
      simp only [ended, ite_false, byte_ok, rule_ok, there, true_and, decide_eq_true_eq] at read
      obtain ⟨bytes, numbers, read⟩ := read
      rw [bind_ok] at read
      obtain ⟨values, each, read⟩ := read
      rw [rule_ok] at read
      obtain ⟨-, read⟩ := read
      obtain ⟨length, each⟩ := list_each each
      simp only [List.length_range] at length each
      obtain ⟨now, next, room, same⟩ := table_right reads small one level four inside has there bytes numbers length
        (fun j h => by simpa using each j h (by omega))
      have later := ih (jpegSaysTable any s data f.size) _ (by omega) (by omega) now (by rw [next]; exact read)
      simp only [tables, there, ite_true]
      refine ⟨later.1, later.2.1, ?_⟩
      obtain ⟨a, b, c, d⟩ := later.2.2
      obtain ⟨a', b', c', d'⟩ := same
      exact ⟨a.trans a', b.trans b', c.trans c', d.trans d'⟩

/-- A segment with tables. Of two with the same number, the later one counts. -/
theorem segment_right {f : File} {data : Nat → Nat} {any : Any} {number k : Nat} (reads : Reads f data) (small : f.size < 2 ^ 31)
    (one : any.steps = number) (level : any.level = k) (four : number < 4) (inside : k < 64) {s : TablesFollowed.State} {all new : Steps}
    (has : HasTable number k all s.saidDqt) (read : readSteps f 0 all f.size = .ok new) :
    HasTable number k new (tables any data f.size f.size (jpegSaysTables any s)).saidDqt ∧
      SameComponent s.saidDqt (tables any data f.size f.size (jpegSaysTables any s)).saidDqt := by
  have right := tables_from reads small one level four inside f.size (jpegSaysTables any s) all (new := new) (by simp [jpegSaysTables]) (by simp [jpegSaysTables])
    ⟨has.fine, has.known, has.step⟩ read
  exact ⟨right.1, right.2.2⟩

/- ---- Components ---- -/

/-- -1 is for all bits. -/
def missing : Option Nat → Int
  | none => -1
  | some bits => bits

/-- The program knows what the scans so far have of the component: its step for level k, and the bits that are missing. -/
structure HasComponent (number k : Nat) (c : Channel) (s : SaidDqt) : Prop where
  begun : s.begun = if c.steps.isSome then 1 else 0
  kept : c.table = number → ∀ table, c.steps = some table → s.kept = (table[k]! : Nat)
  first : s.first = missing (c.low 0)
  low : s.low = missing (c.low k)

/-- A new component -/
theorem frame_right {any : Any} {number k : Nat} {all : Steps} {s : TablesFollowed.State} {c : Channel} (has : HasTable number k all s.saidDqt)
    (no : c.steps = none) (all_missing : ∀ k, c.low k = none) :
    HasTable number k all (jpegSaysFrame any s).saidDqt ∧ HasComponent number k c (jpegSaysFrame any s).saidDqt := by
  refine ⟨⟨has.fine, has.known, has.step⟩, ?_, ?_, ?_, ?_⟩ <;> simp [jpegSaysFrame, no, all_missing, missing]

/-- A scan with the component. After it, the component has the same steps as in the definition, and as many bits. -/
theorem component_right {any : Any} {number k : Nat} {all : Steps} {s : TablesFollowed.State} {c new : Channel} {band : Band} {baseline : Bool}
    (one : any.steps = number) (level : any.level = k) (inside : k < 64)
    (tables : HasTable number k all s.saidDqt) (has : HasComponent number k c s.saidDqt) (start : c.start all band baseline = .ok new) :
    HasTable number k all (jpegSaysComponent any s any.component c.table band.first band.last band.high band.low).saidDqt ∧
      HasComponent number k new (jpegSaysComponent any s any.component c.table band.first band.last band.high band.low).saidDqt := by
  obtain ⟨fine, known, step⟩ := tables
  obtain ⟨begun, kept, first, low⟩ := has
  unfold Channel.start at start
  split at start
  case h_2 => simp at start
  case h_1 steps found =>
  simp only [rule_ok, pure, Except.pure, Except.ok.injEq] at start
  obtain ⟨same, -, front, each, start⟩ := start
  subst start
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, decide_eq_true_eq] at each
  simp only [Bool.or_eq_true, decide_eq_true_eq] at front
  -- The missing bits of the first level, and of this one
  have of_level : band.first ≤ k ∧ k ≤ band.last → s.saidDqt.low = if (band.high : Int) ≠ 0 then (band.high : Int) else -1 := by
    intro inside'
    have := each k inside
    rcases this with (no | no) | is
    · exact absurd inside'.1 no
    · exact absurd inside'.2 no
    · rw [low, is]
      by_cases zero : band.high = 0 <;> simp [zero, missing]
  have of_first : band.first ≠ 0 → ¬s.saidDqt.first < 0 := by
    intro later
    rcases front with front | front
    · exact absurd front later
    · rw [first]
      cases is : c.low 0 with
      | none => simp [is] at front
      | some bits => simp [missing]
  -- The step of the table
  have right_table : c.table = number → s.saidDqt.known = 1 ∧ (s.saidDqt.begun ≠ 0 → s.saidDqt.kept = s.saidDqt.step) := by
    intro mine
    rw [mine] at found
    refine ⟨by rw [known, found]; rfl, fun again => ?_⟩
    cases had : c.steps with
    | none => simp [begun, had] at again
    | some old =>
      simp only [had, Option.all_some, beq_iff_eq] at same
      rw [kept mine _ had, step _ found, same]
  have run : (jpegSaysComponent any s any.component c.table band.first band.last band.high band.low).saidDqt = { s.saidDqt with
      begun := 1, kept := if c.table = number then s.saidDqt.step else s.saidDqt.kept
      first := if band.first = 0 then (band.low : Int) else s.saidDqt.first
      low := if band.first ≤ k ∧ k ≤ band.last then (band.low : Int) else s.saidDqt.low } := by
    have h1 : (s.saidDqt.wrong != 0 || any.component != any.component) = false := by simp [fine]
    have h4 : ((band.first : Int) != 0 && decide (s.saidDqt.first < 0)) = false := by
      by_cases zero : band.first = 0
      · simp [zero]
      · simp [of_first zero]
    have h2 : ((c.table : Int) == any.steps) = decide (c.table = number) := by
      rw [one]
      by_cases h : c.table = number
      · simp [h]
      · have : ¬(c.table : Int) = number := by omega
        simp [h, this]
    have h5 : (decide ((band.first : Int) ≤ any.level) && decide (any.level ≤ (band.last : Int))) = decide (band.first ≤ k ∧ k ≤ band.last) := by
      rw [level]; simp
    have h7 : (!((band.first : Int) != 0)) = decide (band.first = 0) := by by_cases h : band.first = 0 <;> simp [h]
    have h6 : band.first ≤ k ∧ k ≤ band.last → (s.saidDqt.low != (if ((band.high : Int) != 0) = true then (band.high : Int) else -1)) = false := by
      intro here
      rw [of_level here]
      by_cases zero : band.high = 0 <;> simp [zero]
    unfold jpegSaysComponent
    simp only [h1, h2, h4, h5, h7, Bool.false_eq_true, ite_false, decide_eq_true_eq]
    by_cases mine : c.table = number
    · obtain ⟨is_known, is_kept⟩ := right_table mine
      have h3 : (!(s.saidDqt.known != 0) || (s.saidDqt.begun != 0 && s.saidDqt.kept != s.saidDqt.step)) = false := by
        by_cases again : s.saidDqt.begun = 0
        · simp [is_known, again]
        · simp [is_known, is_kept again]
      simp only [mine, h3, ite_true, ite_false, Bool.false_eq_true]
      by_cases here : band.first ≤ k ∧ k ≤ band.last
      · simp only [here, h6 here, and_self, ite_true, ite_false, Bool.false_eq_true]
        by_cases zero : band.first = 0 <;> simp only [zero, ite_true, ite_false]
      · simp only [here, ite_false]
        by_cases zero : band.first = 0 <;> simp only [zero, ite_true, ite_false]
    · simp only [mine, ite_false]
      by_cases here : band.first ≤ k ∧ k ≤ band.last
      · simp only [here, h6 here, and_self, ite_true, ite_false, Bool.false_eq_true]
        by_cases zero : band.first = 0 <;> simp only [zero, ite_true, ite_false]
      · simp only [here, ite_false]
        by_cases zero : band.first = 0 <;> simp only [zero, ite_true, ite_false]
  rw [run]
  refine ⟨⟨fine, known, step⟩, by simp, fun mine table is => ?_, ?_, ?_⟩
  · simp only [Option.some.injEq] at is
    subst is
    have mine : c.table = number := mine
    simp only [mine, ite_true]
    rw [mine] at found
    exact step _ found
  · by_cases zero : band.first = 0 <;> simp [zero, first, missing]
  · by_cases here : band.first ≤ k ∧ k ≤ band.last
    · simp [here, missing]
    · have : ¬(band.first ≤ k ∧ k ≤ band.last) := here
      simp only [this, ite_false, low]
      simp only [Bool.and_eq_true, decide_eq_true_eq, this, ite_false]

/- ---- Refused scans ---- -/

/-- What CBMC proves about the program where the reader refuses component j of a scan. It names a table or a level, or -1. -/
def Reason (any : Any) (j table level : Int) (s : SaidDqt) : Prop :=
  s.wrong ≠ 0 ∨ any.component ≠ j ∨ (0 ≤ table ∧ table ≠ any.steps) ∨ (0 ≤ level ∧ level ≠ any.level)

/-- The program that follows this table, this level and this component -/
def following (number k : Nat) (j : Int) : Any := { (default : Any) with steps := number, level := k, component := j }

/-- That can't happen in a valid file. There, the program is never wrong, whatever it follows: see `component_right`. -/
theorem never_refused {j table level : Int} (tables : table < 4) (levels : level < 64) (state : Any → SaidDqt)
    (right : ∀ number k : Nat, number < 4 → k < 64 → (state (following number k j)).wrong = 0)
    (reason : ∀ number k : Nat, number < 4 → k < 64 → Reason (following number k j) j table level (state (following number k j))) : False := by
  have fine := right table.toNat level.toNat (by omega) (by omega)
  rcases reason table.toNat level.toNat (by omega) (by omega) with h | h | ⟨a, b⟩ | ⟨a, b⟩
  · exact h fine
  · exact h rfl
  · simp only [following] at b; omega
  · simp only [following] at b; omega

end Kotsubu.Spec.Jpeg.TablesSame
