import Spec.JpegEntries

/-! # Reading JPEG tokens from their field schedule

The outer parser specifies a table (or a raw length) and how many
corrections follow the first field. It does not supply the symbol,
the suffix value or any code length. Join the decoded pieces, check
that no bits are skipped and recover the original payload of each
token, including refinements with the same symbol. -/

namespace Kotsubu.Spec.Jpeg.Schedule
open HeaderNames Writer Decoded

structure Action where
  step : Writer.Step
  corrections : Nat

def steps (a : Action) :=
  a.step :: if a.corrections = 0 then [] else [.plain a.corrections]

def action (t : Issued.Item) (corrections : Nat) : Action :=
  ⟨if t.meaning.code = 4 then .plain t.meaning.plain else .coded t.meaning.code, corrections⟩

inductive Plan (s : Scan) : List Input → List Action → Prop where
  | nil : Plan s [] []
  | cons {t : Input} {ts n rest} : Fields.Shape s.mode t.kind t.meaning n → Plan s ts rest →
      Plan s (t :: ts) (action (s.item t) n :: rest)

theorem available {s items} (record : Account s items) : ∃ plan, Plan s items plan := by
  have make (xs : List Input) (h : ∀ x ∈ xs, ∃ n, Fields.Shape s.mode x.kind x.meaning n) :
      ∃ plan, Plan s xs plan := by
    induction xs with
    | nil => exact ⟨[], .nil⟩
    | cons x xs ih =>
      obtain ⟨a, b⟩ := List.forall_mem_cons.mp h
      obtain ⟨n, shape⟩ := a
      obtain ⟨rest, tail⟩ := ih b
      exact ⟨_, .cons shape tail⟩
  exact make items (fun x hx => (record.input x hx).2)

theorem count {s : Scan} {t : Input} {n} (kind : Fields.Shape s.mode t.kind t.meaning n) :
    (Separated.rest s.mode (s.item t)).size = n := by
  have size := Fields.size kind
  change (Sharing.chosen s.dc s.ac t.meaning).plain -
    Fields.initial s.mode (Sharing.chosen s.dc s.ac t.meaning) = n
  rw [Fields.shared, (Sharing.fields _ _ _).2]
  omega

theorem single (mode : Nat) (t : Issued.Item) (n : Nat)
    (h : (Separated.rest mode t).size = n) :
    steps (action t n) = (Decoded.pieces mode t).map Token.step := by
  have one : (Separated.first mode t).step = (action t n).step := by
    by_cases raw : t.meaning.code = 4 <;>
      simp [action, Token.step, Separated.first, Issued.request, raw, Word.part, Separated.width,
        Fields.initial]
  have tail : (plain (Separated.rest mode t)).map Token.step =
      if n = 0 then [] else [Writer.Step.plain n] := by
    by_cases empty : n = 0 <;> simp [plain, Token.step, h, empty]
  rw [steps, Decoded.pieces, List.map_cons, one, tail]
  rfl

theorem program {s xs plan} (h : Plan s xs plan) :
    plan.flatMap steps = (tokens s xs).map Token.step := by
  induction h with
  | nil => rfl
  | cons kind _ ih =>
    rw [List.flatMap_cons, single _ _ _ (count kind), ih]
    simp only [Decoded.tokens, List.flatMap_cons, List.map_append]

/-- No trailing step is consumed for a zero-sized remainder. -/
def join (n : Nat) (first : Token) (tail : List Token) : Option (Token × List Token) :=
  if n = 0 then some (first, tail) else
    match tail with
    | ⟨none, w⟩ :: ts =>
      if w.size = n then some (⟨first.code, first.extra.join .jpeg w⟩, ts) else none
    | _ => none

def collect : List Action → List Token → Option (List Token)
  | [], [] => some []
  | [], _ :: _ => none
  | _ :: _, [] => none
  | a :: plan, t :: ts => do
    let (v, more) ← join a.corrections t ts
    return v :: (← collect plan more)

theorem joined {s : Scan} {t : Input} {n} (kind : Fields.Shape s.mode t.kind t.meaning n)
    (ok : Prepared s t) (ts : List Token) :
    join n (Separated.first s.mode (s.item t)) (plain (Separated.rest s.mode (s.item t)) ++ ts) =
      some (Issued.request (s.item t), ts) := by
  have back := Separated.rejoined ok.short ok.ready.1
  have same := count kind
  by_cases empty : n = 0
  · have no : Separated.rest s.mode (s.item t) = ⟨0, 0⟩ := by
      have small := (Separated.clean s.mode (s.item t)).2
      generalize Separated.rest s.mode (s.item t) = w at small same ⊢
      obtain ⟨k, v⟩ := w
      change k = n at same
      change v < 2 ^ k at small
      subst k
      subst n
      simp at small
      rw [small]
    rw [no] at back
    simp [Word.join] at back
    change (Separated.first s.mode (s.item t)).extra = Issued.field (s.item t) at back
    have eq : Separated.first s.mode (s.item t) = Issued.request (s.item t) := by
      rw [← show Token.mk (Issued.request (s.item t)).code (Separated.first s.mode (s.item t)).extra =
        Separated.first s.mode (s.item t) from rfl, back]
      rfl
    simp [join, empty, plain, no, eq]
  · unfold plain
    rw [same, ite_eq_right empty]
    simp only [join, ite_eq_right empty, List.cons_append, List.nil_append, same, ite_true, back]
    rfl

theorem recovered {s xs plan} (h : Plan s xs plan) (ok : ∀ t ∈ xs, Prepared s t) :
    collect plan (tokens s xs) = some (xs.map fun t => Issued.request (s.item t)) := by
  induction h with
  | nil => rfl
  | @cons t ts n rest shape _ ih =>
    obtain ⟨one, more⟩ := List.forall_mem_cons.mp ok
    have split : tokens s (t :: ts) = Separated.first s.mode (s.item t) ::
        (plain (Separated.rest s.mode (s.item t)) ++ tokens s ts) := rfl
    rw [split, collect]
    simp only [action, joined shape one, Option.bind_eq_bind, Option.bind_some, ih more,
      Option.pure_def, List.map_cons]

def decode (mode : Nat) (tables : Array Alphabet) (file : File) (start : Nat) (plan : List Action) :
    Read (List Token × Nat) := do
  let (parts, stop) ← read .jpeg (Separated.books mode tables) file start (plan.flatMap steps)
  let some result := collect plan parts | throw (.damaged "missing or extra JPEG fields")
  return (result, stop)

theorem scan {s xs plan} (record : Account s xs) (h : Plan s xs plan)
    (file : File) (start : Nat) (feed : Feeds .jpeg file start (s.stream xs)) :
    decode s.mode s.tables file start plan =
      .ok (xs.map (fun t => Issued.request (s.item t)), start + (s.stream xs).length) := by
  simp only [decode, program h, Decoded.recovered record file start feed,
    read_bind, recovered h (Decoded.checked record), read_pure]
/-- info: 'Kotsubu.Spec.Jpeg.Schedule.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms available

/-- info: 'Kotsubu.Spec.Jpeg.Schedule.count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms count

/-- info: 'Kotsubu.Spec.Jpeg.Schedule.single' depends on axioms: [propext] -/
#guard_msgs in #print axioms single

/-- info: 'Kotsubu.Spec.Jpeg.Schedule.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms program

/-- info: 'Kotsubu.Spec.Jpeg.Schedule.joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms joined

/-- info: 'Kotsubu.Spec.Jpeg.Schedule.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recovered

/-- info: 'Kotsubu.Spec.Jpeg.Schedule.scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan

end Kotsubu.Spec.Jpeg.Schedule
