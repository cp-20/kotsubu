import Spec.DeflatePlaces

/-! # A zlib stream that arrives in parts, and leaves in parts

DeflatePlaces.lean says what the program knows about a whole stream. A reader gets the stream in
parts, and is called several times. Each call appends some bytes to a window, which only has the
last ones of the earlier calls. `Calls` lists all that can happen. The proofs of the C code show
these conditions for each call of zlib_read(), and `Statement` says what follows from them: the
bytes of all calls together are the first ones of the data. -/

namespace Kotsubu.Spec.Streams
open Deflate

/-- Some steps for the same data. None of them needs more of it. -/
inductive Goes (f : File) (s : State) : State → Prop where
  | here : Goes f s s
  | step {t} (before : Goes f s t) (possible : (step f t).status ≠ .short) : Goes f s (step f t)

/-- What a call has written while the program went from s to t. The window begins with byte number
    `gone` of the output. Each new byte has the value that the program says, or that of the byte
    which it is a copy of. Both are in the window. -/
def Wrote (gone : Nat) (window : List UInt8) (s t : State) : Prop :=
  ∀ p, s.to ≤ p → p < t.to → match t.source p with
    | .byte value => (window.getD (p - gone) 0).toNat = value
    | .copy place => gone ≤ place ∧ place < p ∧ window.getD (p - gone) 0 = window.getD (place - gone) 0

/-- All calls up to now: the bytes of the stream that the reader has, where the program is, and
    what each call has appended.

    A call gets `more` behind the bytes that it has, which is nothing if it gets the same part once
    more. The window has everything from byte number `gone` on. This is what the caller has to do. -/
inductive Calls : File → State → List (List UInt8) → Prop where
  | none : Calls .empty {} []
  | call {got s parts t} (more : File) (gone : Nat) (part : List UInt8) (before : Calls got s parts)
      (kept : gone ≤ s.to) (goes : Goes (got ++ more) s t) (all : s.to + part.length = t.to)
      (wrote : Wrote gone (parts.flatten.drop gone ++ part) s t) :
    Calls (got ++ more) t (parts ++ [part])

/-- If the definition has data for the stream, the calls give its first bytes, in any parts. The
    program never says that the stream is wrong. If it is complete, all bytes are there. And if all
    of the stream has arrived, the next step is possible. So a reader that does the same doesn't
    fail, doesn't end early, and doesn't ask for more than there is. -/
def CallsStatement : Prop :=
  ∀ (got rest : File) (s : State) (parts : List (List UInt8)) (data : ByteArray) (stop : Nat),
    unchecked (got ++ rest) 0 = .ok (data, stop) → Calls got s parts →
      parts.flatten <+: data.data.toList ∧
      (s.status = .complete ∧ parts.flatten = data.data.toList ∨
        s.status = .running ∧ (rest = .empty → (step got s).status = .running ∨ (step got s).status = .complete))

/- ---- An example ---- -/

/-- A reader for examples: some steps with the data up to `have`. It takes the bytes for copies
    from a window with everything from number `gone` on, but this one has lost the first `lost`
    bytes of that. -/
private def writes (f : File) (have' m gone lost : Nat) (from' : State × List UInt8) : State × List UInt8 :=
  let t := steps (f.extract 0 have') m from'.1
  let window := (from'.2.drop gone).drop lost
  let new := (List.range' from'.1.to (t.to - from'.1.to)).foldl (init := window) fun window p =>
    match t.source p with
    | .byte value => window ++ [value.toUInt8]
    | .copy place => window ++ [window.getD (place - gone) 0]
  (t, from'.2 ++ new.drop window.length)

/-- "abcabcabcabc": three literals and a copy -/
private def stream : File := ⟨#[120, 1, 75, 76, 74, 78, 132, 33, 0, 29, 224, 4, 153]⟩

private def all := "abcabcabcabc".toUTF8.toList

-- The three literals with the first five bytes, and the rest with the others. That is right if the
-- window has the three bytes that the copy needs. If it lacks the first of them, the bytes are others.
private def cut (lost : Nat) : State × List UInt8 := writes stream 13 9 0 lost (writes stream 6 5 0 0 ({}, []))

#guard (writes stream 6 5 0 0 ({}, [])).2 == all.take 3
#guard (cut 0).1.status == .complete && (cut 0).2 == all
#guard (cut 1).1.status == .complete && (cut 1).2 != all
-- With all but the checksum it completes. Without the last bytes it says that something is missing.
#guard (steps (stream.extract 0 9) 9 {}).status == .complete && (steps (stream.extract 0 8) 9 {}).status == .short

/- ---- The state after some of the steps ---- -/

/-- Everything that the first state knows about the output is still there in the second one. -/
def Extends (s t : State) : Prop := s.to ≤ t.to ∧ ∀ p, p < s.to → t.source p = s.source p

theorem Extends.refl (s : State) : Extends s s := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Extends.trans {s t u : State} (a : Extends s t) (b : Extends t u) : Extends s u :=
  ⟨Nat.le_trans a.1 b.1, fun p h => (b.2 p (Nat.lt_of_lt_of_le h a.1)).trans (a.2 p h)⟩

theorem Extends.add {s t : State} (h : Extends s t) (n : Nat) (source : Nat → Source) : Extends s (t.add n source) :=
  h.trans ⟨Nat.le_add_right _ _, fun p hp => by simp only [State.add]; rw [ite_eq_right (by omega)]⟩

/-- If this gives a state, it extends s. -/
def Extending (s : State) (a : Try State) : Prop := ∀ t, a = .ok t → Extends s t

theorem Extending.pure {s t : State} (h : Extends s t) : Extending s (pure t) := by
  intro u eq; cases eq; exact h

theorem Extending.error {s : State} {e : Status} : Extending s (.error e) := by
  intro _ eq; cases eq

theorem Extending.bind {s : State} {a : Try α} {g : α → Try State} (each : ∀ v, Extending s (g v)) : Extending s (a >>= g) := by
  intro t eq
  cases a with
  | error _ => cases eq
  | ok v => exact each v t eq

theorem advance_extends (f : File) (s : State) : Extending s (advance f s) := by
  have same (t : State) (to : t.to = s.to) (source : t.source = s.source) : Extends s t :=
    ⟨by rw [to]; exact Nat.le_refl _, fun p _ => by rw [source]⟩
  unfold advance
  split
  · exact .bind fun _ => .bind fun _ => .bind fun _ => .pure (same _ rfl rfl)
  · unfold start
    refine .bind fun _ => .bind fun kind => ?_
    split
    · refine .bind fun _ => .bind fun _ => .bind fun _ => .pure ?_
      split <;> exact same _ rfl rfl
    · exact .pure (same _ rfl rfl)
    · exact .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .bind fun _ => .pure (same _ rfl rfl)
    · exact .error
  · refine .bind fun _ => .pure ?_
    split
    · exact ((same { s with bit := _, next := _ } rfl rfl).add 1 _).trans ⟨Nat.le_refl _, fun _ _ => rfl⟩
    · exact (same { s with bit := _, next := _ } rfl rfl).add 1 _
  · unfold length
    refine .bind fun _ => .bind fun _ => ?_
    split
    · exact .pure (same _ rfl rfl)
    · exact .bind fun _ => .bind fun _ => .bind fun _ => .pure (same _ rfl rfl)
  · unfold token
    refine .bind fun ⟨symbol, i⟩ => ?_
    dsimp only
    split
    · exact .pure ((same { s with bit := i } rfl rfl).add 1 _)
    · split
      · exact .pure (same _ rfl rfl)
      · exact .bind fun ⟨_, _⟩ => .bind fun ⟨_, _⟩ => .bind fun ⟨_, j⟩ => .bind fun _ => .pure ((same { s with bit := j } rfl rfl).add _ _)

theorem step_extends (f : File) (s : State) : Extends s (step f s) := by
  unfold step
  split
  · exact .refl s
  · split
    · next found => exact advance_extends f s _ found
    · exact ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem steps_extend (f : File) (m : Nat) (s : State) : Extends s (steps f m s) := by
  induction m generalizing s with
  | zero => exact .refl s
  | succ m ih => exact (step_extends f s).trans (ih _)

/-- A program that has ended stays as it is. -/
theorem steps_ended (f : File) (m : Nat) {s : State} (ended : s.status ≠ .running) : steps f m s = s := by
  induction m with
  | zero => rfl
  | succ m ih => rw [steps, step, ite_eq_left ended, ih]

/-- Any state in front of a complete one runs, or it is that one. -/
theorem before_complete {f : File} {k m : Nat} (complete : (steps f m {}).status = .complete) :
    Extends (steps f k {}) (steps f m {}) ∧
      ((steps f k {}).status = .running ∨ steps f k {} = steps f m {}) := by
  rcases Nat.le_total k m with le | le
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [← steps_steps] at complete ⊢
    refine ⟨steps_extend _ _ _, ?_⟩
    by_cases runs : (steps f k {}).status = .running
    · exact .inl runs
    · exact .inr (steps_ended f n runs).symm
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [← steps_steps, steps_ended f n (by rw [complete]; exact fun h => by cases h)]
    exact ⟨.refl _, .inr rfl⟩

/- ---- Parts of the stream ---- -/

/-- The same steps are possible when the whole stream is there. -/
theorem Goes.whole {f : File} {s t : State} (goes : Goes f s t) (more : File) : ∃ n, t = steps (f ++ more) n s := by
  induction goes with
  | here => exact ⟨0, rfl⟩
  | @step u _ possible ih =>
    obtain ⟨n, eq⟩ := ih
    refine ⟨n + 1, ?_⟩
    rw [← steps_steps, ← eq]
    exact (pieces f more u possible).symm

theorem Calls.whole {got : File} {s : State} {parts : List (List UInt8)} (calls : Calls got s parts) (rest : File) :
    ∃ n, s = steps (got ++ rest) n {} := by
  induction calls generalizing rest with
  | none => exact ⟨0, rfl⟩
  | call more _ _ _ _ goes _ _ ih =>
    obtain ⟨n, eq⟩ := ih (more ++ rest)
    obtain ⟨m, eq'⟩ := goes.whole rest
    rw [ByteArray.append_assoc] at eq' ⊢
    exact ⟨n + m, by rw [← steps_steps, ← eq]; exact eq'⟩

/- ---- The bytes ---- -/

theorem getD_append (a b : List UInt8) (p : Nat) :
    (a ++ b).getD p 0 = if p < a.length then a.getD p 0 else b.getD (p - a.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split <;> rfl

/-- A window has the bytes of the output. -/
theorem window_at {out part : List UInt8} {gone p : Nat} (from' : gone ≤ p) (kept : gone ≤ out.length) :
    (out.drop gone ++ part).getD (p - gone) 0 = (out ++ part).getD p 0 := by
  rw [← List.drop_append_of_le_length kept]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [Nat.add_sub_cancel' from']

theorem Calls.length {got : File} {s : State} {parts : List (List UInt8)} (calls : Calls got s parts) :
    parts.flatten.length = s.to := by
  induction calls with
  | none => rfl
  | call _ _ _ _ _ _ all _ ih => simp only [List.flatten_append, List.length_append, List.flatten_cons, List.flatten_nil, List.append_nil]; omega

/-- If the program for the whole stream knows the bytes of `data`, the calls have written the same. -/
theorem Calls.bytes {got : File} {s : State} {parts : List (List UInt8)} (calls : Calls got s parts)
    {data : ByteArray} {last : State} (ends : Extends s last) (shows : Shows data last) :
    ∀ p, p < s.to → parts.flatten.getD p 0 = data.get! p := by
  induction calls with
  | none => intro p h; exact absurd h (Nat.not_lt_zero p)
  | @call got s parts t more gone part before kept goes all wrote ih =>
    have old := ih (Extends.trans (by obtain ⟨n, eq⟩ := goes.whole .empty; rw [eq]; exact steps_extend _ _ _) ends)
    have size := before.length
    intro p
    induction p using Nat.strongRecOn with
    | ind p again =>
      intro h
      rw [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
      by_cases earlier : p < s.to
      · rw [getD_append, ite_eq_left (by omega)]; exact old p earlier
      · have here := wrote p (by omega) h
        have known := shows.2 p (Nat.lt_of_lt_of_le h ends.1)
        rw [ends.2 p h] at known
        cases source : t.source p with
        | byte v =>
          simp only [source] at here known
          rw [window_at (by omega) (by omega)] at here
          exact UInt8.toNat_inj.mp (by omega)
        | copy q =>
          simp only [source] at here known
          obtain ⟨from', less, same⟩ := here
          rw [window_at (by omega) (by omega), window_at from' (by omega)] at same
          have there := again q less (by omega)
          rw [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at there
          rw [same, there, known.2]

/-- The first bytes of the data, one by one -/
theorem prefix_of {out : List UInt8} {data : ByteArray} (size : out.length ≤ data.size)
    (same : ∀ p, p < out.length → out.getD p 0 = data.get! p) : out <+: data.data.toList := by
  rw [List.prefix_iff_eq_take]
  apply List.ext_getElem
  · rw [List.length_take, Array.length_toList]; exact (Nat.min_eq_left size).symm
  · intro p h _
    have here := same p h
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some] at here
    rw [here, List.getElem_take, Array.getElem_toList]
    exact getElem!_pos data.data p (Nat.lt_of_lt_of_le h size)

theorem calls_statement : CallsStatement := by
  intro got rest s parts data stop ok calls
  obtain ⟨m, complete, shows, _⟩ := shown _ data stop ok
  obtain ⟨n, eq⟩ := calls.whole rest
  obtain ⟨ends, status⟩ := before_complete (k := n) complete
  rw [← eq] at ends status
  have size := calls.length
  have first := prefix_of (by rw [size, ← shows.1]; exact ends.1) (by rw [size]; exact calls.bytes ends shows)
  refine ⟨first, ?_⟩
  rcases status with runs | last
  · refine .inr ⟨runs, fun nothing => ?_⟩
    obtain ⟨_, next⟩ := before_complete (k := n + 1) complete
    rw [← steps_steps, ← eq, nothing, ByteArray.append_empty] at next
    rcases next with next | next
    · exact .inl next
    · right
      change (steps got 1 s).status = _
      rw [next]
      rw [nothing, ByteArray.append_empty] at complete
      exact complete
  · refine .inl ⟨by rw [last]; exact complete, ?_⟩
    refine first.eq_of_length ?_
    rw [size, last, shows.1, Array.length_toList]
    rfl

/-- info: 'Kotsubu.Spec.Streams.calls_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms calls_statement

end Kotsubu.Spec.Streams
