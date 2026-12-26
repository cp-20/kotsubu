import Spec.PngPicture

/-! # A stream of rows, without the empty passes of the specification

The next task names its pass and its number within the pass. Each consumes
one filter and its payload. A pair of rows accounts for two tasks, and
reusing an identical row also accounts for a task. -/

namespace Kotsubu.Spec.Png.Places

abbrev Task := Pass × Nat
abbrev Produced := List (Task × File)

def todo (p : Pass) (j n : Nat) : List Task :=
  (List.range' j n).map fun i => (p, i)

def schedule (w h : Nat) (ps : List Pass) : List Task :=
  ps.flatMap fun p => todo p 0 (lines w h p)

def numbered (p : Pass) (j : Nat) (rs : List File) : Produced :=
  (rs.zipIdx j).map fun (r, i) => ((p, i), r)

def actual (found : Record) : Produced :=
  found.flatMap fun (p, rs) => numbered p 0 rs.toList

/-- The spare row at the start of a pass may contain anything. -/
def previous (size j : Nat) (saved : File) : File :=
  if j = 0 then ⟨.replicate (size - 1) 0⟩ else saved

def emit (w bits : Nat) : List Task → File → Parts → Option (Produced × Parts)
  | [], _, parts => some ([], parts)
  | (p, j) :: tasks, saved, parts => do
    let size := stride w bits p
    let (chunk, rest) := pull size parts
    guard (chunk.length = size)
    let filter :: bytes := chunk | none
    let row := unfilter filter.toNat ((bits + 7) / 8) ⟨bytes.toArray⟩ (previous size j saved)
    let (more, left) ← emit w bits tasks row rest
    return (((p, j), row) :: more, left)

theorem emit_pass {w bits n : Nat} {p : Pass} {parts rest left : Parts}
    {j : Nat} {saved : File} {rs : List File} {tasks : List Task} {more : Produced}
    (ok : decode (stride w bits p) ((bits + 7) / 8) n (previous (stride w bits p) j saved) parts = some (rs, rest))
    (thenDo : ∀ last, emit w bits tasks last rest = some (more, left)) :
    emit w bits (todo p j n ++ tasks) saved parts = some (numbered p j rs ++ more, left) := by
  induction n generalizing parts j saved rs with
  | zero =>
    simp [decode] at ok
    obtain ⟨rfl, rfl⟩ := ok
    simpa [todo, numbered] using thenDo saved
  | succ n ih =>
    let size := stride w bits p
    obtain ⟨chunk, tail, pulled⟩ : ∃ chunk tail, pull size parts = (chunk, tail) :=
      ⟨_, _, (Prod.eta _).symm⟩
    by_cases length : chunk.length = size
    · cases chunk with
      | nil => have : 0 = 1 + (across w p * bits + 7) / 8 := length; omega
      | cons filter bytes =>
        let row := unfilter filter.toNat ((bits + 7) / 8) ⟨bytes.toArray⟩ (previous size j saved)
        change decode size _ _ _ _ = _ at ok
        simp only [decode, pulled, length, guard, ite_true, pure_bind] at ok
        change (decode size ((bits + 7) / 8) n row tail >>= _) = _ at ok
        cases next : decode size ((bits + 7) / 8) n row tail with
        | none => rw [next] at ok; contradiction
        | some pair =>
          obtain ⟨rows, after⟩ := pair
          rw [next] at ok
          change some (row :: rows, after) = some (rs, rest) at ok
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)
          have follows := ih (j := j + 1) (saved := row) next
          rw [show todo p j (n + 1) = (p,j) :: todo p (j + 1) n by simp [todo, List.range'_succ],
            List.cons_append, emit]
          simp only [← show size = stride w bits p from rfl, pulled, length, guard, ite_true, pure_bind]
          simp only [row] at follows
          simp [follows, numbered, row]
    · change decode size _ _ _ _ = _ at ok
      simp only [decode, pulled, guard, length, ite_false] at ok
      contradiction

theorem calls {w h bits : Nat} {ps : List Pass} {parts rest : Parts} {found : Record}
    (ok : scan w h bits ps parts = some (found, rest)) (spare : File) :
    emit w bits (schedule w h ps) spare parts = some (actual found, rest) := by
  induction ps generalizing parts found spare with
  | nil =>
    simp [scan] at ok
    obtain ⟨rfl, rfl⟩ := ok
    rfl
  | cons p ps ih =>
    cases eq : decode (stride w bits p) ((bits + 7) / 8) (lines w h p)
        ⟨.replicate (stride w bits p - 1) 0⟩ parts with
    | none => simp [scan, eq] at ok
    | some rows =>
      obtain ⟨rs, tail⟩ := rows
      cases next : scan w h bits ps tail with
      | none => simp [scan, eq, next] at ok
      | some result =>
        obtain ⟨more, left⟩ := result
        simp [scan, eq, next] at ok
        obtain ⟨rfl, rfl⟩ := ok
        simp only [schedule, List.flatMap_cons, actual]
        exact emit_pass (saved := spare) (j := 0) (p := p) eq (ih next)

/-- Each pass with positive width contributes exactly its height in calls
    in increasing row order. This applies also when the last call to inflate
    leaves a suffix of the stream unread. -/
theorem stream {data : File} {w h bits : Nat} {interlaced : Bool} {parts : Parts} {found : Record}
    (before : parts.flatten <+: data.data.toList)
    (enough : used w h bits (passes interlaced) ≤ parts.flatten.length)
    (ok : allRows data w h bits (passes interlaced) 0 = .ok found) (spare : File) :
    ∃ rest, emit w bits (schedule w h (passes interlaced)) spare parts = some (actual found, rest) ∧
      rest.flatten = parts.flatten.drop (used w h bits (passes interlaced)) := by
  obtain ⟨rest, done, unused⟩ := prefix_bytes _ _ _ _ _ _ _ before enough ok
  exact ⟨rest, calls done spare, unused⟩

-- One actual row, six empty passes. A stale previous row would add 99.
#guard (schedule 1 1 (passes true)).length == 1
#guard (schedule 5 5 (passes true)).map Prod.snd == [0, 0, 0, 0, 1, 0, 0, 1, 2, 0, 1]
#guard (emit 1 8 (schedule 1 1 (passes true)) ⟨#[99]⟩ [[2], [], [1]]).map
    (fun (out, rest) => (out.map (·.2.data.toList), rest.flatten)) == some ([[1]], [])
#guard (emit 1 8 (schedule 1 1 (passes true)) ⟨#[99]⟩ [[2], []]).isNone

/-- info: 'Kotsubu.Spec.Png.Places.stream' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stream

end Kotsubu.Spec.Png.Places
