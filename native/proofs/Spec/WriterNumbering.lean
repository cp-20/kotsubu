import Spec.WriterRecover

/-! # Watching one assignment to the table of codes

The observer in memory/writer.h follows the order of the C calls. The
tables of deflate and WebP use one counter per length. The mask visits the
symbols in rows of lengths 1 to 10. JPEG walks HUFFVAL in the order given.
The observer keeps the latest assignment to an arbitrary output slot.

For valid input there is exactly one such assignment to each named slot.
The result has the actual representation stored in the C array. An absent
symbol does not constrain the array. The single WebP symbol is handled
before the calls to number_codes or order_codes. -/

namespace Kotsubu.Spec.Writer

/-- The stored value. For the mask and deflate the length lives in a
    separate array. For WebP and JPEG both fields occupy the same word. -/
def stored (k : Kind) (w : Word) : Nat :=
  match k with
  | .webp | .webpLengths => 65536 * w.size + w.value
  | .jpeg => 256 * w.value + w.size
  | _ => w.value

def visits (k : Kind) (table : Table) : List Entry :=
  if k.format = .webp && table.length = 1 then table.map fun (s, _) => (0, 0, s)
  else match k with
    | .jpeg => (dht table).all
    | .mask | .maskLengths => series 1 0 (rows table 1 10)
    | _ => assign (first table) table

/-- number_says: keep the previous result unless this assignment is to
    the selected slot. The absence of a value means it hasn't been seen. -/
def observe (k : Kind) (s : Nat) (entries : List Entry) : Option Nat :=
  entries.foldl (init := none) fun previous e =>
    let (symbol, w) := storeCode k.format e
    if s = symbol then some (stored k w) else previous

private theorem observe_last (k : Kind) (s : Nat) (es : List Entry) :
    observe k s es = (((es.map (storeCode k.format)).reverse).lookup s).map (stored k) := by
  suffices ∀ xs : List Entry, observe k s xs.reverse =
      ((xs.map (storeCode k.format)).lookup s).map (stored k) by
    simpa [List.map_reverse] using this es.reverse
  intro xs
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    unfold observe at ih ⊢
    rw [List.reverse_cons, List.foldl_append, ih, List.map_cons]
    obtain ⟨n, v, a⟩ := e
    by_cases h : s = a
    · simp [storeCode, h]
    · simp [storeCode, List.lookup_cons, h, beq_eq_false_iff_ne.mpr h]

private theorem assignments {k size table} (v : valid k size table) :
    ((visits k table).map (storeCode k.format)).Perm (number k.format table) := by
  unfold visits
  split
  · rename_i h
    obtain ⟨f, one⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨⟨s, n⟩, rfl⟩ := List.length_eq_one_iff.mp (of_decide_eq_true one)
    rw [of_decide_eq_true f]
    exact .refl _
  · rename_i h
    have ordinary : number k.format table = (assign (first table) table).map (storeCode k.format) := by
      unfold number
      split
      · rename_i eq _
        simp_all
      · rfl
    rw [ordinary]
    apply List.Perm.map
    cases k with
    | jpeg =>
      obtain ⟨inside, _, header⟩ := valid_jpeg v
      simp only [header, jpeg_all]
      exact (assign_perm inside).symm
    | mask | maskLengths =>
      apply List.Perm.symm
      apply assign_perm
      intro p hp
      have b := (valid_bounds v p hp).2
      simp only [Kind.limit] at b
      omega
    | _ => exact .refl _

private theorem lookup_perm {l r : Book} (u : (r.map Prod.fst).Nodup)
    (p : l.Perm r) (s : Nat) : l.lookup s = r.lookup s := by
  have left := (p.map Prod.fst).symm.nodup u
  cases e : l.lookup s with
  | some w => exact (lookup_of_mem u (p.mem_iff.mp (mem_of_lookup e))).symm
  | none =>
    cases f : r.lookup s with
    | none => rfl
    | some w =>
      have h := lookup_of_mem left (p.mem_iff.mpr (mem_of_lookup f))
      simp [e] at h

theorem observed_code {k size table} (v : valid k size table) (s : Nat) :
    observe k s (visits k table) = ((number k.format table).lookup s).map (stored k) := by
  have u : ((number k.format table).map Prod.fst).Nodup := by
    rw [number_names]
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at v
    exact v.1.2
  rw [observe_last, lookup_perm u ((List.reverse_perm _).trans (assignments v))]

/-- What NUMBER_MATCH gives for each slot that the observer visited. -/
def Assigned (k : Kind) (table : Table) (output : Nat → Nat) : Prop :=
  ∀ s value, observe k s (visits k table) = some value → output s = value

theorem stored_code {k size table output} {s : Nat} {w : Word} (v : valid k size table)
    (same : Assigned k table output) (has : (number k.format table).lookup s = some w) :
    output s = stored k w := by
  apply same
  rw [observed_code v, has]
  rfl

end Kotsubu.Spec.Writer
