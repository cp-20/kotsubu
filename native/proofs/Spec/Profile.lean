import Spec.Files
import Spec.ProfileFollowed

/-! # Color profiles

The tag names, integer thresholds and table lookups used before
comparing the light of a sample. The comparisons themselves involve
rounded powers and sums. -/

namespace Kotsubu.Spec.Profile
open Followed

def name (text : String) : Nat := (ascii text).foldl (256 * · + ·) 0

def channels := ["r", "g", "b"]
def known := (channels.flatMap fun c => [c ++ "XYZ", c ++ "TRC"]) ++ harmlessTags

/-- The C table lists all three primaries before their curves. -/
def order : List Nat := [0, 3, 1, 4, 2, 5] ++ (List.range 15).map (6 + ·)

theorem names (any : Any) (s : State) :
    known.map name = order.map (profileTag any s) := by
  change known.map name = order.map (fun k => tags[k]!)
  decide

theorem indices : order.Pairwise (· ≠ ·) ∧ order.length = 21 ∧
    (∀ i ∈ order, i < 21) ∧ (List.range 21).all (fun i => order.contains i) := by decide

theorem recognized (any : Any) (s : State) (n : Nat) :
    known.any (name · = n) = true ↔ ∃ i < 21, profileTag any s i = n := by
  have eq : known.any (name · = n) = true ↔ n ∈ known.map name := by
    simp only [List.any_eq_true, decide_eq_true_eq, List.mem_map]
  rw [eq, names any s, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, indices.2.2.1 i hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    have yes := List.all_eq_true.mp indices.2.2.2 i (List.mem_range.mpr hi)
    exact ⟨i, by simpa using yes, rfl⟩

def d50 : List (List Nat) := [[28578, 14581, 912], [25241, 46981, 6362], [9376, 3972, 46799]]

theorem integers (any : Any) (s : State) :
    ((List.range 3).map fun c => (List.range 3).map fun i =>
      (profilePrimary any s c i).toNat) = d50 := by
  change ((List.range 3).map fun c => (List.range 3).map fun i =>
    (primaries[c]![i]!).toNat) = d50
  decide

/-- The primary colors are listed in units of 1/65536 in the same order. -/
theorem primary (any : Any) (s : State) :
    ((List.range 3).map fun c => (List.range 3).map fun i =>
      (profilePrimary any s c i).toNat.toFloat) = srgbPrimaries := by
  exact congrArg (List.map (List.map Nat.toFloat)) (integers any s)

/-- Only tables with at least two entries and the two supported
parametric forms pass. The count is read only for a table, the form
only for a formula. Both use the twelve-byte header. -/
theorem curve (any : Any) (s : State) (kind size n form : Nat) (fits : size ≤ 262144) :
    profileCurve any s kind size n form = 1 ↔
      (kind = name "curv" ∧ 2 ≤ n ∧ 12 + 2 * n ≤ size) ∨
      (kind = name "para" ∧ ((form = 3 ∧ 32 ≤ size) ∨ (form = 4 ∧ 40 ≤ size))) := by
  rw [show name "curv" = 1668641398 by decide, show name "para" = 1885434465 by decide]
  have one (b : Bool) : (b.toNat : Int) = 1 ↔ b = true := by cases b <;> decide
  rw [profileCurve, one]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  split <;> omega

theorem place (any : Any) (s : State) {v n : Nat} (sample : v ≤ 255) (enough : 2 ≤ n) (room : 12 + 2 * n ≤ 262144) :
    profilePlace any s v n = v * (n - 1) := by
  have bound := Nat.mul_le_mul sample (show n - 1 ≤ 131066 by omega)
  rw [profilePlace, show (n + (2 ^ 32 - 1)) % 2 ^ 32 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]

theorem numerator (any : Any) (s : State) {a b part : Nat}
    (left : a ≤ 65535) (right : b ≤ 65535) (inside : part < 255) :
    profileSum any s a b part = a * (255 - part) + b * part := by
  have x := Nat.mul_le_mul left (show 255 - part ≤ 255 by omega)
  have y := Nat.mul_le_mul right (show part ≤ 255 by omega)
  rw [profileSum, show (255 + (2 ^ 32 - part)) % 2 ^ 32 = 255 - part by omega,
    Nat.mod_eq_of_lt (show a * (255 - part) < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show b * part < 2 ^ 32 by omega), Nat.mod_eq_of_lt (by omega)]

theorem interval (any : Any) (s : State) {v n : Nat} (sample : v ≤ 255) (enough : 2 ≤ n) (room : 12 + 2 * n ≤ 262144) :
    let pos := profilePlace any s v n
    pos / 255 < n ∧ (pos % 255 ≠ 0 → pos / 255 + 1 < n) := by
  rw [place any s sample enough room]
  have bound := Nat.mul_le_mul_right (n - 1) sample
  dsimp only
  omega

def word (file : File) (pos i : Nat) : Option Nat := (big file (pos + 12 + 2 * i) 2).toOption

theorem short {file : File} {pos i x : Nat} (h : word file pos i = some x) : x ≤ 65535 := by
  unfold word at h
  generalize off : pos + 12 + 2 * i = j at h
  by_cases room : j + 1 < file.size
  · have start : j < file.size := by omega
    simp [big, byte, room, start, Bind.bind, Except.bind, pure, Except.pure, Except.toOption] at h
    have a := file[j].toNat_lt
    have b := file[j + 1].toNat_lt
    omega
  · by_cases start : j < file.size <;>
      simp [big, byte, room, start, Bind.bind, Except.bind, pure, Except.pure, Except.toOption] at h

def sample (any : Any) (s : State) (file : File) (pos n v : Nat) : Option Float := do
  let at' := profilePlace any s v n
  let i := at' / 255
  let part' := at' % 255
  let a ← word file pos i
  let b ← if part' = 0 then some a else word file pos (i + 1)
  return (profileSum any s a b part').toFloat / (255 * 65535)

theorem same_sample (any : Any) (s : State) (file : File) (pos n v : Nat)
    (hv : v ≤ 255) (enough : 2 ≤ n) (room : 12 + 2 * n ≤ 262144) :
    sample any s file pos n v = (do
      let p := v * (n - 1)
      let a ← word file pos (p / 255)
      let b ← if p % 255 = 0 then some a else word file pos (p / 255 + 1)
      return (a * (255 - p % 255) + b * (p % 255)).toFloat / (255 * 65535)) := by
  unfold sample
  rw [place any s hv enough room]
  generalize v * (n - 1) = p
  have part : p % 255 < 255 := Nat.mod_lt _ (by decide)
  dsimp only
  cases left : word file pos (p / 255) with
  | none => rfl
  | some a =>
    have le := short left
    by_cases exact' : p % 255 = 0
    · simp only [exact', ↓reduceIte, bind, Option.bind, numerator any s le le (show 0 < 255 by decide)]
    · simp only [exact', ↓reduceIte, bind, Option.bind]
      cases right : word file pos (p / 255 + 1) with
      | none => rfl
      | some b => simp only [numerator any s le (short right) part]

private theorem list_same {α : Type} (f g : Nat → Option α) (l : List Nat)
    (same : ∀ i ∈ l, f i = g i) : l.mapM f = l.mapM g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, List.mapM_cons, same x (by simp), ih (fun i h => same i (by simp [h]))]

theorem sample_count (any : Any) (s : State) : profileSamples any s = 256 := by
  change profileSamples {} {} = 256
  decide

/-- A table that fits its tag gives the very same list of light
values, even if the two ends of an interval coincide. -/
theorem table (any : Any) (s : State) {file : File} {pos n size : Nat}
    (kind : hasAt file pos (ascii "curv") = true) (count : (big file (pos + 8) 4).toOption = some n)
    (fits : size ≤ 262144) (accepted : profileCurve any s (name "curv") size n 0 = 1) :
    curveLights file pos size = (List.range (profileSamples any s)).mapM (sample any s file pos n) := by
  rw [sample_count]
  have diff : name "curv" ≠ name "para" := by decide
  have info := (curve any s _ _ _ _ fits).mp accepted
  simp only [diff, false_and, or_false, true_and] at info
  have valid : ¬size < 12 := by omega
  have enough : ¬n < 2 := by omega
  have inside : ¬size < 12 + 2 * n := by omega
  simp only [curveLights, valid, kind, count, enough, inside, decide_false, Bool.false_or, ↓reduceIte,
    Bool.false_eq_true, bind, Option.bind]
  symm
  apply list_same
  intro v member
  have hv := List.mem_range.mp member
  exact same_sample any s file pos n v (by omega) (by omega) (by omega)

/-- Form three provides the first five s15Fixed16 numbers and leaves
the two offsets at zero. Form four provides both offsets. -/
def power (file : File) (pos form : Nat) : Option (List Float) := do
  let number (i : Nat) := fixedAt file (pos + 12 + 4 * i)
  let g ← number 0
  let a ← number 1
  let b ← number 2
  let c ← number 3
  let d ← number 4
  let e ← if form = 3 then some 0 else number 5
  let f ← if form = 3 then some 0 else number 6
  return (List.range 256).map fun v =>
    let x := v.toFloat / 255
    let y := if x ≥ d then (a * x + b) ^ g + e else c * x + f
    if y < 0 then 0 else if y > 1 then 1 else y

theorem formula (any : Any) (s : State) {file : File} {pos size form : Nat}
    (other : hasAt file pos (ascii "curv") = false) (kind : hasAt file pos (ascii "para") = true)
    (read : (big file (pos + 8) 2).toOption = some form) (fits : size ≤ 262144) :
    curveLights file pos size =
      if profileCurve any s (name "para") size 0 form = 1 then power file pos form else none := by
  have diff : name "para" ≠ name "curv" := by decide
  simp only [curve any s _ _ _ _ fits]
  simp only [diff, false_and, false_or, true_and]
  by_cases short' : size < 12
  · have a : ¬32 ≤ size := by omega
    have b : ¬40 ≤ size := by omega
    simp [curveLights, short', a, b]
  by_cases three : form = 3
  · subst form
    by_cases small : size < 32
    · simp [curveLights, other, kind, read, short', small, Nat.not_le_of_lt small, bind, Option.bind]
    · simp [curveLights, power, other, kind, read, short', small, Nat.le_of_not_lt small, bind, Option.bind]
  by_cases four : form = 4
  · subst form
    by_cases small : size < 40
    · simp [curveLights, other, kind, read, short', small, Nat.not_le_of_lt small, bind, Option.bind]
    · simp [curveLights, power, other, kind, read, short', small, Nat.le_of_not_lt small, bind, Option.bind]
  simp [curveLights, other, kind, read, short', three, four, bind, Option.bind]

abbrev Entry := Nat × Nat × Nat

def field (file : File) (i : Nat) : Option Entry := do
  let off := 132 + 12 * i
  return (← (big file off 4).toOption, ← (big file (off + 4) 4).toOption, ← (big file (off + 8) 4).toOption)

def part (entries : List Entry) (text : String) : Option (Nat × Nat) :=
  (entries.find? (·.1 = name text)).map (·.2)

def matrix (file : File) (entries : List Entry) : Option (List (List Float)) :=
  channels.mapM fun c => do
    let (pos, size) ← part entries (c ++ "XYZ")
    if size < 20 || !hasAt file pos (ascii "XYZ ") then none
    [0, 1, 2].mapM fun i => fixedAt file (pos + 8 + 4 * i)

def curves (file : File) (entries : List Entry) : Option (List (List Float)) :=
  channels.mapM fun c => do
    let (pos, size) ← part entries (c ++ "TRC")
    curveLights file pos size

def agrees (colors lights : List (List Float)) : Bool :=
  let more := srgbAmounts.map fun amounts => (colors.zip srgbPrimaries).map fun (color, wanted) =>
    (amounts.zip (color.zip wanted)).foldl (fun sum (a, x, y) => sum + a * (x - y / 65536)) 0
  ((more.zip lights).zipIdx.all fun ((row, light), channel) =>
    let others := row.eraseIdx channel
    let least := others.foldl (fun sum x => sum + min x 0) 0
    let most := others.foldl (fun sum x => sum + max x 0) 0
    light.zipIdx.all fun (y, v) =>
      let y := y * (1 + row.getD channel 0)
      (v = 0 || y + least ≥ srgbLight (v - 1)) && (v = 255 || y + most ≤ srgbLight (v + 1)))

def test (file : File) : Option Bool := do
  let version ← (byte file 8).toOption
  let count ← (big file 128 4).toOption
  let entries ← (List.range count).mapM (field file)
  let colors ← matrix file entries
  let lights ← curves file entries
  return (version = 2 || version = 4) && hasAt file 20 (ascii "XYZ ") &&
    ["mntr", "scnr", "spac"].any (hasAt file 12 <| ascii ·) &&
    entries.all (fun (tag, pos, size) => known.any (name · = tag) && pos + size ≤ file.size) &&
    (entries.map (·.1)).Nodup && agrees colors lights

/-- A directory can be in any order. No entry occurs twice and each
one has a name in the C table. The six parts must give a matrix and
curves for which every sample passes the comparison. -/
theorem answer (any : Any) (s : State) (file : File) :
    saysSrgb file = true ↔
    ∃ version count entries colors lights,
      (byte file 8).toOption = some version ∧ (big file 128 4).toOption = some count ∧
      (List.range count).mapM (field file) = some entries ∧
      matrix file entries = some colors ∧ curves file entries = some lights ∧
      (version = 2 ∨ version = 4) ∧ hasAt file 20 (ascii "XYZ ") = true ∧
      ["mntr", "scnr", "spac"].any (hasAt file 12 <| ascii ·) = true ∧
      (∀ e ∈ entries, (∃ k < 21, profileTag any s k = e.1) ∧ e.2.1 + e.2.2 ≤ file.size) ∧
      (entries.map (·.1)).Nodup ∧ agrees colors lights = true := by
  have binds {α β : Type} (x : Option α) (f : α → Option β) (b : β) :
      x.bind f = some b ↔ ∃ a, x = some a ∧ f a = some b := by cases x <;> simp
  have returns (x : Option Bool) : x.getD false = true ↔ x = some true := by cases x <;> simp
  have same : saysSrgb file = (test file).getD false := by
    unfold saysSrgb test field matrix curves agrees part known channels name
    with_reducible exact Eq.refl _
  rw [same, returns]
  simp only [test, bind, binds, pure, Option.some.injEq, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.all_eq_true, recognized any s]
  simp only [and_assoc, exists_and_left]

/-- info: 'Kotsubu.Spec.Profile.answer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms answer

/-- info: 'Kotsubu.Spec.Profile.primary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms primary

/-- info: 'Kotsubu.Spec.Profile.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interval

/-- info: 'Kotsubu.Spec.Profile.table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms table

/-- info: 'Kotsubu.Spec.Profile.formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms formula
end Kotsubu.Spec.Profile
