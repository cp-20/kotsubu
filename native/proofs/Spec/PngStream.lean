import Spec.PngCalls

/-! # Reading parts and producing rows can be interleaved

A reader can wait for a second row to arrive before restoring the first,
or stop to drain the ring. Only a part that has already arrived can be
used. The list of later parts and the rows sent so far are for the proof.
No step that restores a row gets to inspect the later parts. -/

namespace Kotsubu.Spec.Png.Places

structure Reader where
  jobs : List Task
  above : File
  ready : Parts
  later : Parts
  sent : Produced

namespace Reader

def start (jobs : List Task) (spare : File) (parts : Parts) : Reader := ⟨jobs, spare, [], parts, []⟩

def restore (w bits : Nat) (p : Pass) (j : Nat) (saved : File) (filter : UInt8) (bytes : List UInt8) :=
  unfilter filter.toNat ((bits + 7) / 8) ⟨bytes.toArray⟩ (previous (stride w bits p) j saved)

inductive Move (w bits : Nat) : Reader → Reader → Prop where
  | receive {jobs saved ready part later sent} :
    Move w bits ⟨jobs, saved, ready, part :: later, sent⟩ ⟨jobs, saved, ready ++ [part], later, sent⟩
  | row {p j jobs saved ready later sent filter bytes rest}
      (got : pull (stride w bits p) ready = (filter :: bytes, rest))
      (full : bytes.length + 1 = stride w bits p) :
    Move w bits ⟨(p,j) :: jobs, saved, ready, later, sent⟩
      ⟨jobs, restore w bits p j saved filter bytes, rest, later,
        sent ++ [((p,j), restore w bits p j saved filter bytes)]⟩

inductive Run (w bits : Nat) (first : Reader) : Reader → Prop where
  | start : Run w bits first first
  | step {r next} : Run w bits first r → Move w bits r next → Run w bits first next

variable {w bits : Nat} {r next : Reader} {all : Produced} {left : Parts}

def Correct (w bits : Nat) (all : Produced) (left : Parts) (r : Reader) :=
  ∃ more, emit w bits r.jobs r.above (r.ready ++ r.later) = some (more, left) ∧ r.sent ++ more = all

theorem change (ok : Correct w bits all left r) (move : Move w bits r next) :
    Correct w bits all left next := by
  obtain ⟨more, found, sent⟩ := ok
  cases move with
  | receive => exact ⟨more, by simpa using found, sent⟩
  | @row p j jobs saved ready later already filter bytes rest got full =>
    have together := pull_more (stride w bits p) ready later
    rw [got] at together
    simp only [List.length_cons, full, Nat.le_refl, ite_true] at together
    simp only [emit, together, List.length_cons, full, guard, ite_true, pure_bind] at found
    let value := restore w bits p j saved filter bytes
    change (emit w bits jobs value (rest ++ later) >>= _) = _ at found
    cases after : emit w bits jobs value (rest ++ later) with
    | none => rw [after] at found; contradiction
    | some pair =>
      obtain ⟨rows, unused⟩ := pair
      rw [after] at found
      change some (((p,j), value) :: rows, unused) = some (more, left) at found
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
      exact ⟨rows, after, by simpa [value] using sent⟩

/-- With the promised bytes, any unfinished state can continue. The two
    kinds of steps both decrease the same measure. -/
theorem progress (ok : Correct w bits all left r) (pending : r.jobs ≠ []) :
    ∃ next, Move w bits r next := by
  obtain ⟨jobs, saved, ready, later, sent⟩ := r
  cases later with
  | cons => exact ⟨_, .receive⟩
  | nil =>
    cases jobs with
    | nil => contradiction
    | cons task jobs =>
      obtain ⟨p, j⟩ := task
      obtain ⟨more, found, _⟩ := ok
      obtain ⟨chunk, rest, eq⟩ : ∃ chunk rest, pull (stride w bits p) ready = (chunk, rest) :=
        ⟨_, _, (Prod.eta _).symm⟩
      by_cases full : chunk.length = stride w bits p
      · cases chunk with
        | nil => have : 0 = 1 + (across w p * bits + 7) / 8 := full; omega
        | cons => exact ⟨_, .row eq full⟩
      · simp only [List.append_nil, emit, eq, guard, full, ite_false] at found
        contradiction

theorem decreases (move : Move w bits r next) :
    next.jobs.length + next.later.length < r.jobs.length + r.later.length := by
  cases move <;> simp <;> omega

/-- After *any* sequence of arrivals and restorations the rows already
    produced are exactly an initial segment of the specification. Once
    the schedule ends, the suffix is the only data left to account for. -/
theorem incremental {data : File} {w h bits : Nat} {interlaced : Bool} {parts : Parts} {found : Record}
    (before : parts.flatten <+: data.data.toList)
    (enough : used w h bits (passes interlaced) ≤ parts.flatten.length)
    (ok : allRows data w h bits (passes interlaced) 0 = .ok found) (spare : File)
    {r : Reader} (run : Run w bits (start (schedule w h (passes interlaced)) spare parts) r) :
    r.sent <+: actual found ∧ (r.jobs ≠ [] → ∃ next, Move w bits r next) ∧
      (r.jobs = [] → r.sent = actual found ∧
        (r.ready ++ r.later).flatten = parts.flatten.drop (used w h bits (passes interlaced))) := by
  obtain ⟨rest, done, unused⟩ := stream before enough ok spare
  have valid : Correct w bits (actual found) rest r := by
    induction run with
    | start => exact ⟨actual found, done, rfl⟩
    | step _ move ih => exact change ih move
  obtain ⟨more, found, sent⟩ := valid
  refine ⟨⟨more, sent⟩, progress ⟨more, found, sent⟩, ?_⟩
  intro no
  rw [no, emit] at found
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found)
  exact ⟨by simpa using sent, unused⟩

/-- info: 'Kotsubu.Spec.Png.Places.Reader.incremental' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms incremental

end Reader
end Kotsubu.Spec.Png.Places
