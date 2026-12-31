import Spec.JpegIssued

/-! # The numbering loop for JPEG symbols

number_codes starts at zero, increments a 32-bit word once per
symbol and doubles it after each row. Follow the last write to
an arbitrary symbol byte. The low byte of each result gives the
length. Valid JPEG lengths leave room for the entire code above
that byte, even after all machine operations are accounted for. -/

namespace Kotsubu.Spec.Jpeg.Numbered
open Writer

def narrow (x : Nat) := x % 2 ^ 32

def next : Nat → Nat → Nat
  | x, 0 => narrow (2 * x)
  | x, i + 1 => next (narrow (x + 1)) i

def say (s n x : Nat) : List Nat → Option Nat → Option Nat
  | [], w => w
  | k :: ks, w => say s n (narrow (x + 1)) ks
      (if s = k then some (narrow (256 * x + n)) else w)

def run (s n x : Nat) : List (List Nat) → Option Nat → Option Nat
  | [], w => w
  | line :: more, w =>
      run s (n + 1) (next x line.length) more (say s n x line w)

def step (s : Nat) (prior : Option Nat) (e : Entry) : Option Nat :=
  let (key, w) := storeCode .jpeg e
  if s = key then some (stored .jpeg w) else prior

theorem increment (x : Nat) : narrow (narrow x + 1) = narrow (x + 1) := by
  exact Nat.mod_add_mod _ _ _

theorem shifted (x count : Nat) : next (narrow x) count = narrow (2 * (x + count)) := by
  induction count generalizing x with
  | zero =>
    change narrow (2 * narrow x) = narrow (2 * x)
    exact Nat.mul_mod_mod _ _ _
  | succ i ih =>
    rw [next, increment, ih, show x + 1 + i = x + (i + 1) by omega]

theorem packed (x n : Nat) :
    narrow (256 * narrow x + n) = narrow (256 * x + n) := by
  unfold narrow
  rw [← Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_add_mod]

theorem one_row (s n x : Nat) (line : List Nat) (w : Option Nat) :
    say s n (narrow x) line (w.map narrow) =
      ((consecutive n x line).foldl (step s) w).map narrow := by
  induction line generalizing x w with
  | nil => rfl
  | cons k ks ih =>
    rw [say, increment, packed, consecutive_cons, List.foldl_cons]
    by_cases eq : s = k
    · rw [ite_eq_left eq]
      exact ih _ (some (256 * x + n)) |>.trans (by simp [step, storeCode, stored, eq])
    · rw [ite_eq_right eq, ih]
      simp [step, storeCode, eq]

theorem together (s n x : Nat) (rs : List (List Nat)) (w : Option Nat) :
    run s n (narrow x) rs (w.map narrow) = ((Writer.series n x rs).foldl (step s) w).map narrow := by
  induction rs generalizing n x w with
  | nil => rfl
  | cons line rs ih =>
    rw [run, one_row, shifted, ih, Writer.series, List.foldl_append]

def entry (table : Table) (s : Nat) := run s 1 0 (rows table 1 16) none

theorem recorded {table : Table} (v : valid .jpeg 256 table) (s : Nat) :
    entry table s = (observe .jpeg s (visits .jpeg table)).map narrow := by
  have list : visits .jpeg table = Writer.series 1 0 (rows table 1 16) := by
    change (dht table).all = _
    rw [(valid_jpeg v).2.2, jpeg_all]
  rw [list]
  exact together s 1 0 _ none

theorem fits {table s w} (v : valid .jpeg 256 table)
    (has : (number .jpeg table).lookup s = some w) :
    s < 256 ∧ narrow (stored .jpeg w) = stored .jpeg w := by
  have named : s ∈ (number .jpeg table).map Prod.fst :=
    List.mem_map.mpr ⟨(s, w), mem_of_lookup has, rfl⟩
  rw [number_names] at named
  obtain ⟨p, member, same⟩ := List.mem_map.mp named
  obtain ⟨clean, _, limit⟩ := Issued.bounds v has
  have low : w.value < 2 ^ 16 := Nat.lt_of_lt_of_le clean (Nat.pow_le_pow_right (by decide) limit)
  refine ⟨same ▸ (valid_bounds v p member).1, Nat.mod_eq_of_lt ?_⟩
  change 256 * w.value + w.size < 2 ^ 32
  omega

/-- NUMBER_MATCH only specifies positions that were actually
    assigned. Unmentioned symbols may keep arbitrary contents. -/
def matchesTable (t : Table) (out : Nat → Nat) :=
  ∀ s, s < 256 → ∀ v, entry t s = some v → out s = v

theorem assigned {table out} (v : valid .jpeg 256 table) (kept : matchesTable table out) :
    Assigned .jpeg table out := by
  intro s w got
  have eq := got
  rw [observed_code v] at eq
  cases found : (number .jpeg table).lookup s with
  | none => simp [Kind.format, found] at eq
  | some code =>
    have fact : stored .jpeg code = w := by simpa [Kind.format, found] using eq
    obtain ⟨byte, exactValue⟩ := fits v found
    apply kept s byte
    rw [recorded v, got, Option.map_some, ← fact, exactValue]

/-- info: 'Kotsubu.Spec.Jpeg.Numbered.increment' depends on axioms: [propext] -/
#guard_msgs in #print axioms increment

/-- info: 'Kotsubu.Spec.Jpeg.Numbered.shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms shifted

/-- info: 'Kotsubu.Spec.Jpeg.Numbered.packed' depends on axioms: [propext] -/
#guard_msgs in #print axioms packed

/-- info: 'Kotsubu.Spec.Jpeg.Numbered.one_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one_row

/-- info: 'Kotsubu.Spec.Jpeg.Numbered.together' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms together

/-- info: 'Kotsubu.Spec.Jpeg.Numbered.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recorded

/-- info: 'Kotsubu.Spec.Jpeg.Numbered.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fits

/-- info: 'Kotsubu.Spec.Jpeg.Numbered.assigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms assigned

end Kotsubu.Spec.Jpeg.Numbered
