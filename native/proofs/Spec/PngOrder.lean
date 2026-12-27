import Spec.PngSame

/-! # Which rows have left the machine, and their filters

The machine of PngReading.lean goes through the passes one after the other. So the rows that have left it are those of the
passes before, and the first ones of this pass. Each row that comes next has one of the five filters. -/

namespace Kotsubu.Spec.Png.Places

open ReadFacts

variable {w h bits : Nat} {plain direct : Bool} {ps : List Pass} {parts : Parts} {m : Machine}

namespace Machine

/-- With a ring, nothing is left of a pass when the next one begins. -/
theorem all_sent (run : Run w h bits false direct ps parts m) (over : m.left = 0) (empty : m.ring.waiting = 0 ∧ m.ring.again = 0) :
    m.ring.sent = lines w h m.pass := by
  obtain ⟨_, _, _, _, _, expected, g⟩ := good run
  have holds : Ring.Holds expected m.ring := by simpa [Storage] using g.storage
  have left := g.left
  rw [over] at left
  have := (Nat.mul_eq_zero.mp left.symm).resolve_right (Nat.ne_of_gt (stride_pos w bits m.pass))
  have := holds.count; have := g.inside
  omega

/-- The rows that are out are those of the passes `before`, and the first `sent` ones of this pass. With a ring, these are all. -/
def Sorted (w h : Nat) (plain : Bool) (ps : List Pass) (pass : Pass) (later : List Pass) (out : Produced) (sent : Nat) : Prop :=
  ∃ before, ps = before ++ pass :: later ∧ (∀ r ∈ out, r.1.1 = pass ∧ r.1.2 < sent ∨ r.1.1 ∈ before) ∧
    (plain = false → (∀ q ∈ before, ∀ j, j < lines w h q → ∃ row, ((q, j), row) ∈ out) ∧ ∀ j, j < sent → ∃ row, ((pass, j), row) ∈ out)

/-- A step that takes nothing out of the ring keeps all of this. -/
def Keeps (m m' : Machine) : Prop := m'.pass = m.pass ∧ m'.later = m.later ∧ m'.out = m.out ∧ m'.ring.sent = m.ring.sent

theorem receive_keeps {part : List UInt8} : ∀ m : Machine, Keeps m (m.receive part)
  | ⟨pass, later, _, _, _, ⟨_, _, _, _, _, sent⟩, out⟩ => ⟨(rfl : pass = pass), (rfl : later = later), (rfl : out = out), (rfl : sent = sent)⟩

theorem slide_keeps : ∀ m : Machine, Keeps m m.slide
  | ⟨pass, later, _, _, _, ⟨_, _, _, _, _, sent⟩, out⟩ => ⟨(rfl : pass = pass), (rfl : later = later), (rfl : out = out), (rfl : sent = sent)⟩

theorem decode_keeps {direct : Bool} {n : Nat} : ∀ m : Machine, Keeps m (m.decode w bits direct n)
  | ⟨pass, later, _, _, _, ⟨_, _, _, _, _, sent⟩, out⟩ => ⟨(rfl : pass = pass), (rfl : later = later), (rfl : out = out), (rfl : sent = sent)⟩

theorem copy_keeps : ∀ m : Machine, Keeps m (m.copy w bits)
  | ⟨pass, later, _, _, _, ⟨_, _, _, _, _, sent⟩, out⟩ => ⟨(rfl : pass = pass), (rfl : later = later), (rfl : out = out), (rfl : sent = sent)⟩

theorem Sorted.keep {m m' : Machine} (sorted : Sorted w h plain ps m.pass m.later m.out m.ring.sent) (keeps : Keeps m m') :
    Sorted w h plain ps m'.pass m'.later m'.out m'.ring.sent := by
  obtain ⟨a, b, c, d⟩ := keeps
  rw [a, b, c, d]; exact sorted

theorem order (run : Run w h bits plain direct ps parts m) : Sorted w h plain ps m.pass m.later m.out m.ring.sent := by
  induction run with
  | begin spare storage all some =>
    exact ⟨[], all, fun r hr => (List.not_mem_nil hr).elim, fun _ => ⟨fun q hq => (List.not_mem_nil hq).elim, fun j hj => absurd hj (Nat.not_lt_zero j)⟩⟩
  | receive _ _ ih => exact ih.keep (receive_keeps _)
  | slide _ ih => exact ih.keep (slide_keeps _)
  | decode _ _ _ _ ih => exact ih.keep (decode_keeps _)
  | copy _ _ _ _ _ ih => exact ih.keep (copy_keeps _)
  | @take parts m run ring ih =>
    subst ring
    obtain ⟨before, all, out, there⟩ := ih
    obtain ⟨_, _, _, _, _, expected, g⟩ := good run
    have holds : Ring.Holds expected m.ring := by simpa [Storage] using g.storage
    have count := holds.count
    refine ⟨before, all, fun r hr => ?_, fun _ => ⟨fun q hq j hj => ?_, fun j hj => ?_⟩⟩
    · rcases List.mem_append.mp hr with old | new
      · refine (out r old).imp (fun ⟨a, b⟩ => ⟨a, ?_⟩) id
        change r.1.2 < m.ring.y; omega
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp new
        have := List.mem_range.mp hi
        refine .inl ⟨rfl, ?_⟩
        change m.ring.sent + i < m.ring.y; omega
    · obtain ⟨row, h⟩ := (there rfl).1 q hq j hj
      exact ⟨row, List.mem_append_left _ h⟩
    · change j < m.ring.y at hj
      by_cases old : j < m.ring.sent
      · obtain ⟨row, h⟩ := (there rfl).2 j old
        exact ⟨row, List.mem_append_left _ h⟩
      · refine ⟨m.ring.supply (j - m.ring.sent), List.mem_append_right _ (List.mem_map.mpr ⟨j - m.ring.sent, List.mem_range.mpr (by omega), ?_⟩)⟩
        rw [show m.ring.sent + (j - m.ring.sent) = j by omega]; rfl
  | @next parts m p later skipped run ring over empty order none some ih =>
    subst ring
    obtain ⟨before, all, out, there⟩ := ih
    have sent := all_sent run over empty
    refine ⟨before ++ m.pass :: skipped, by rw [all, order]; simp [next], fun r hr => ?_, fun _ => ⟨fun q hq j hj => ?_, fun j hj => ?_⟩⟩
    · refine .inr ?_
      rcases out r hr with ⟨eq, _⟩ | old
      · simp [eq]
      · simp [old]
    · rcases List.mem_append.mp hq with old | hq
      · exact (there rfl).1 q old j hj
      · rcases List.mem_cons.mp hq with rfl | empty
        · exact (there rfl).2 j (by omega)
        · rw [none q empty] at hj; omega
    · exact absurd hj (Nat.not_lt_zero j)

end Machine

/- ---- Filters ---- -/

/-- Each of these rows begins with one of the five filters. The first one is at place i of the data. -/
def Filters (w bits : Nat) (data : List UInt8) : List Task → Nat → Prop
  | [], _ => True
  | t :: more, i => (data.getD i 0).toNat ≤ 4 ∧ Filters w bits data more (i + stride w bits t.1)

theorem filters_behind {data : List UInt8} : ∀ (first : List Task) {more : List Task} {i : Nat}, Filters w bits data (first ++ more) i →
    Filters w bits data more (i + Window.remaining w bits first)
  | [], _, i, ok => by simpa [Window.remaining] using ok
  | t :: first, more, i, ok => by
    have := filters_behind first ok.2
    simpa [Window.remaining, Nat.add_assoc] using this

theorem filters_rows {data : File} {p : Pass} {more : List Task} {bytes step : Nat} (size : bytes = stride w bits p - 1) : ∀ {n i j : Nat} {above : File} {rs : List File},
    rows data bytes step n i above = .ok rs → Filters w bits data.data.toList more (i + n * stride w bits p) →
      Filters w bits data.data.toList (todo p j n ++ more) i
  | 0, i, j, above, rs, _, rest => by simpa [todo] using rest
  | n + 1, i, j, above, rs, ok, rest => by
    rw [rows, byte_ok] at ok
    obtain ⟨inside, ok⟩ := ok
    rw [rule_ok] at ok
    obtain ⟨known, ok⟩ := ok
    rw [part_ok] at ok
    obtain ⟨_, ok⟩ := ok
    obtain ⟨more', next, _⟩ := bind_ok.mp ok
    have pos := Machine.stride_pos w bits p
    rw [show todo p j (n + 1) = (p, j) :: todo p (j + 1) n by simp [todo, List.range'_succ], List.cons_append]
    refine ⟨?_, ?_⟩
    · have same : data.data.toList.getD i 0 = data.get! i := by
        rw [get_at inside, List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getElem?_eq_getElem inside]; rfl
      rw [same]; simpa using known
    · rw [show i + 1 + bytes = i + stride w bits p by omega] at next
      refine filters_rows size next ?_
      rw [Nat.succ_mul] at rest
      rwa [show i + stride w bits p + n * stride w bits p = i + (n * stride w bits p + stride w bits p) by omega]

theorem filters_all {data : File} : ∀ {ps : List Pass} {i : Nat} {found : Record}, allRows data w h bits ps i = .ok found →
    Filters w bits data.data.toList (schedule w h ps) i
  | [], _, _, _ => trivial
  | p :: ps, i, found, ok => by
    obtain ⟨_, rs, more, one, next, _⟩ := all_cons ok
    exact filters_rows rfl one (filters_all next)

/-- The tasks that are done, and those that follow, are all of them. -/
theorem tasks {first r : Reader} (run : Reader.Run w bits first r) : r.sent.map Prod.fst ++ r.jobs = first.sent.map Prod.fst ++ first.jobs := by
  induction run with
  | start => rfl
  | step _ move ih => rw [← ih]; cases move <;> simp

/-- The next rows of the machine have filters that the definition knows. -/
theorem Machine.filters {data : File} {found : Record} (run : Run w h bits plain direct ps parts m) (before : parts.flatten <+: data.data.toList)
    (ok : allRows data w h bits ps 0 = .ok found) {n : Nat} (there : n * stride w bits m.pass ≤ m.pending.length)
    (due : n * stride w bits m.pass ≤ m.left) : ∀ i, i < n → ((m.pending.drop (i * stride w bits m.pass)).headD 0).toNat ≤ 4 := by
  obtain ⟨spare, r, done, gone, earlier, expected, g⟩ := good run
  have pending : m.pending = r.ready.flatten := by rw [Machine.pending, g.window]; exact Window.available ..
  obtain ⟨_, before', gone', le, size, joined, _⟩ := Window.tracked g.run
  rw [g.arrived, List.flatten_nil, List.append_nil] at joined
  have known := filters_all (w := w) (h := h) ok
  have all := tasks g.run
  change _ = [] ++ schedule w h ps at all
  rw [List.nil_append] at all
  rw [← all] at known
  have known := filters_behind _ known
  have cost : Window.remaining w bits (r.sent.map Prod.fst) = before'.length := by
    rw [size]; simp [Window.remaining, Window.through, List.map_map, Function.comp_def]
  rw [cost, Nat.zero_add, g.jobs] at known
  have some : n ≤ lines w h m.pass - m.ring.y := by
    rw [g.left] at due
    exact Nat.le_of_mul_le_mul_right due (stride_pos w bits m.pass)
  generalize lines w h m.pass - m.ring.y = height at some known
  intro i less
  have split : todo m.pass m.ring.y height = todo m.pass m.ring.y i ++ (m.pass, m.ring.y + i) :: todo m.pass (m.ring.y + i + 1) (height - i - 1) := by
    unfold todo
    rw [show height = i + ((height - i - 1) + 1) by omega, ← List.range'_append_1, List.range'_succ]
    simp
  rw [split, List.append_assoc] at known
  have here := (filters_behind _ known).1
  have cost : Window.remaining w bits (todo m.pass m.ring.y i) = i * stride w bits m.pass := by
    simp only [Window.remaining, todo, List.map_map, Function.comp_def, List.map_const', List.sum_replicate_nat, List.length_range']
  rw [cost] at here
  have inside : i * stride w bits m.pass < r.ready.flatten.length := by
    rw [pending] at there
    have := Nat.mul_le_mul_right (stride w bits m.pass) (show i + 1 ≤ n by omega)
    have := stride_pos w bits m.pass
    rw [Nat.succ_mul] at *; omega
  obtain ⟨tail, eq⟩ := before
  rw [← eq, ← joined] at here
  rw [pending, List.headD_eq_head?_getD, List.head?_drop]
  rw [List.getD_eq_getElem?_getD, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left inside] at here
  exact here

/-- info: 'Kotsubu.Spec.Png.Places.Machine.filters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Machine.filters

end Kotsubu.Spec.Png.Places
