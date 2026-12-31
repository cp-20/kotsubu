import Spec.JpegHeaderNames

/-! # The sum for one JPEG symbol

Several kinds can name the same symbol, including after a trial
to share a table. A token can contribute only once to a given
sum. Bound the wide accumulator in use_code before narrowing it
to a 32-bit frequency. -/

namespace Kotsubu.Spec.Jpeg.Weights
open KindsFollowed HeaderNames Writer

/-- The actions of TALLY_NEXT on one watched kind, in token order. -/
inductive Hits (k : Nat) : List Nat → Nat → Prop where
  | empty : Hits k [] 0
  | add {xs n x} : Hits k xs n → Hits k (xs ++ [x]) (n + if k = x then 1 else 0)

theorem hits {k xs n} (h : Hits k xs n) : n = xs.count k := by
  induction h with
  | empty => simp
  | @add xs n x prev ih =>
    by_cases eq : k = x
    · simp [List.count_append, ih, eq]
    · simp [List.count_append, ih, eq, Ne.symm eq]

/-- In addition to the final position, keep the relation to
    the unsigned counter at the end of TALLY_LOOP. -/
inductive Counted : List Nat → Tally.Counts → Prop where
  | empty : Counted [] (fun _ => 0)
  | add {earlier batch before after} :
      Counted earlier before → Tally.counted before after batch →
      (∀ k, k < 512 → ∃ n, Hits k batch n ∧ after k = (before k + n) % 2 ^ 32) →
      Counted (earlier ++ batch) after

theorem batches {ks count} (h : Counted ks count) : Tally.Batches ks count := by
  induction h with
  | empty => exact .empty
  | add _ observed _ ih => exact .add ih observed

theorem frequency {ks count} (h : Counted ks count) (room : ks.length < 2 ^ 32)
    (k : Nat) (small : k < 512) : count k = ks.count k := by
  induction h with
  | empty => simp
  | @add earlier batch before after counted seen more ih =>
    rw [List.length_append] at room
    obtain ⟨n, found, result⟩ := more k small
    rw [result, hits found, ih (by omega), List.count_append]
    have e : earlier.count k ≤ earlier.length := List.count_le_length
    have b : batch.count k ≤ batch.length := List.count_le_length
    exact Nat.mod_eq_of_lt (by omega)

/-- Select any subset of slots. The proof of distinctness works
    for the separate tables and for either renaming. -/
def selected (n : Nat) (kind : Nat → Nat) (take : Nat → Bool) :=
  ((List.range n).filter take).map kind

theorem unique {mode n count kind value}
    (listed : Kinds.enumerated mode n count kind value) (take : Nat → Bool) :
    (selected n kind take).Nodup := by
  have aux (js : List Nat) (once : js.Nodup) (inside : ∀ j ∈ js, j < n) :
      (js.map kind).Nodup := by
    induction js with
    | nil => simp
    | cons i js ih =>
      obtain ⟨missing, tail⟩ := List.nodup_cons.mp once
      have hi := inside i (by simp)
      obtain ⟨small, used, _⟩ := Kinds.used listed i hi
      obtain ⟨p, _, _, _, only⟩ := (Kinds.lookup listed _ small).1 (Nat.ne_of_gt used)
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih tail fun j hj => inside j (List.mem_cons_of_mem _ hj)⟩
      intro found
      obtain ⟨j, inTail, same⟩ := List.mem_map.mp found
      have eq := (only j (inside j (List.mem_cons_of_mem _ inTail)) same).trans (only i hi rfl).symm
      exact missing (eq ▸ inTail)
  exact aux _ (List.nodup_range.filter _) fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1

/-- The wide sum in the second loop of use_code, restricted to
    the kinds of the watched symbol. -/
def total (count : Tally.Counts) : List Nat → Nat
  | [] => 0
  | k :: ks => count k + total count ks

theorem one (x : Nat) (xs ks : List Nat) (once : ks.Nodup) :
    total (fun k => (x :: xs).count k) ks =
      total (fun k => xs.count k) ks + if x ∈ ks then 1 else 0 := by
  induction ks with
  | nil => simp [total]
  | cons k ks ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp once
    rw [total, total, ih tail, List.count_cons]
    by_cases eq : x = k
    · subst x
      simp [absent]
      omega
    · simp [eq]
      omega

theorem bounded (xs ks : List Nat) (once : ks.Nodup) :
    total (fun k => xs.count k) ks ≤ xs.length := by
  induction xs with
  | nil => induction ks <;> simp_all [total]
  | cons x xs ih =>
    rw [one x xs ks once, List.length_cons]
    split <;> omega

theorem weight {mode n count kind value tokens}
    (h : Counted tokens count) (room : tokens.length < 2 ^ 32)
    (listed : Kinds.enumerated mode n count kind value) (take : Nat → Bool) :
    total count (selected n kind take) ≤ tokens.length := by
  have eq (ks : List Nat) (bound : ∀ k ∈ ks, k < 512) :
      total count ks = total (fun k => tokens.count k) ks := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      rw [total, total, frequency h room k (bound k (by simp)),
        ih fun i hi => bound i (List.mem_cons_of_mem _ hi)]
  rw [eq]
  · exact bounded tokens _ (unique listed take)
  · intro k member
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    exact (Kinds.used listed i (List.mem_range.mp (List.mem_filter.mp hi).1)).1

def current (s : Scan) (i : Nat) := Sharing.chosen s.dc s.ac (s.value i)

def contributes (s : Scan) (m : Meaning) (i : Nat) : Bool :=
  (current s i).code == m.code && (current s i).symbol == m.symbol

theorem same_symbol (s : Scan) (m : Meaning) (i : Nat) :
    contributes s m i = true ↔
      (Sharing.chosen s.dc s.ac (s.value i)).code = m.code ∧ (s.value i).symbol = m.symbol := by
  simp [contributes, current, (Sharing.fields s.dc s.ac (s.value i)).1]

def amount (s : Scan) (m : Meaning) :=
  total s.count (selected s.n s.kind (contributes s m))

theorem enough (s : Scan) (i : Nat) (inside : i < s.n) :
    s.count (s.kind i) ≤ amount s (current s i) := by
  have lower (ks : List Nat) (used : s.kind i ∈ ks) :
      s.count (s.kind i) ≤ total s.count ks := by
    induction ks with
    | nil => simp at used
    | cons k ks ih =>
      rw [total]
      rcases List.mem_cons.mp used with eq | present
      · rw [eq]
        omega
      · have := ih present
        omega
  exact lower _ (List.mem_map.mpr ⟨i, List.mem_filter.mpr
    ⟨List.mem_range.mpr inside, by simp [contributes]⟩, rfl⟩)

/-- The header observations without a bound on the sum, or
    a lower bound in terms of an individual kind's frequency. -/
def observed (s : Scan) (m : Meaning) : Prop :=
  if m.code = 4 then m.plain ≤ 16 else
    m.code < 4 ∧ m.symbol < 256 ∧ m.plain ≤ 14 ∧
    ∃ rows a, s.tables[m.code]? = some a ∧
      rows.Nodup ∧ (∀ x ∈ rows, x < 256) ∧
      (amount s m % 2 ^ 32 ≠ 0 → m.symbol ∈ rows ∨ rows.length = 256) ∧
      tracked rows (a.table.map Prod.fst) ∧ valid .jpeg a.size a.table ∧
      Assigned .jpeg a.table (s.output m.code)

theorem header {s : Scan} {tokens i}
    (h : Counted tokens s.count) (room : tokens.length < 2 ^ 32)
    (listed : Kinds.enumerated s.mode s.n s.count s.kind s.value)
    (inside : i < s.n) (obs : observed s (current s i)) :
    prepared s.tables s.output (current s i) (s.count (s.kind i)) := by
  unfold observed at obs
  unfold prepared
  split at obs
  next raw => simp [raw, obs]
  next coded =>
    rw [ite_eq_right coded]
    obtain ⟨number, byte, width, rows, a, table, once, bytes, listedName, names, v, assigned⟩ := obs
    exact ⟨number, byte, width, rows, amount s (current s i), a, table,
      ⟨once, bytes, enough s i inside, listedName⟩,
      Nat.lt_of_le_of_lt (weight h room listed _) room, names, v, assigned⟩

theorem checked {s : Scan} {items : List Input}
    (h : Counted (items.map Input.kind) s.count) (room : items.length < 2 ^ 32)
    (listed : Kinds.enumerated s.mode s.n s.count s.kind s.value)
    (codes : ∀ i, i < s.n → observed s (current s i))
    (layout : ∀ t ∈ items, t.kind < 512 ∧ t.meaning.code < 5 ∧
      t.meaning.plain ≤ Passes.shift s.mode ∧ t.payload < 2 ^ t.meaning.plain ∧
      Kinds.means s.mode t.kind t.meaning.code t.meaning.symbol t.meaning.plain) :
    s.checked items := by
  have len : (items.map Input.kind).length < 2 ^ 32 := by simpa
  refine ⟨batches h, room, listed, ?_⟩
  intro t member
  obtain ⟨small, number, width, payload, shape⟩ := layout _ member
  have used := (Tally.present (batches h) len _ small).2.mpr (List.mem_map.mpr ⟨t, member, rfl⟩)
  obtain ⟨i, inside, index, meaning, _⟩ := (Kinds.lookup listed _ small).1 used
  have same : s.value i = t.meaning := (shape _).mp meaning
  have table := header h len listed inside (codes i inside)
  rw [current, same, index] at table
  exact ⟨small, number, width, payload, shape, table⟩

/-- info: 'Kotsubu.Spec.Jpeg.Weights.hits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hits

/-- info: 'Kotsubu.Spec.Jpeg.Weights.batches' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms batches

/-- info: 'Kotsubu.Spec.Jpeg.Weights.frequency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms frequency

/-- info: 'Kotsubu.Spec.Jpeg.Weights.unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unique

/-- info: 'Kotsubu.Spec.Jpeg.Weights.one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms one

/-- info: 'Kotsubu.Spec.Jpeg.Weights.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bounded

/-- info: 'Kotsubu.Spec.Jpeg.Weights.weight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms weight

/-- info: 'Kotsubu.Spec.Jpeg.Weights.same_symbol' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms same_symbol

/-- info: 'Kotsubu.Spec.Jpeg.Weights.enough' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms enough

/-- info: 'Kotsubu.Spec.Jpeg.Weights.header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms header

/-- info: 'Kotsubu.Spec.Jpeg.Weights.checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms checked

end Kotsubu.Spec.Jpeg.Weights
