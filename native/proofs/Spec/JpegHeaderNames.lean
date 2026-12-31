import Spec.JpegSharing
import Spec.JpegFrequencies

/-! # From the weighted JPEG list to the words of a scan

Track the name of each weighted symbol through the insertions and
the final reversal in make_code. The order can change. The number
of names and the presence of each original name suffice, since
the list built by use_code has no repeated names. -/

namespace Kotsubu.Spec.Jpeg.HeaderNames
open Writer KindsFollowed

def tracked (rows names : List Nat) : Prop :=
  names.length = rows.length ∧
  ∀ i s : Nat, rows[i]? = some s → ∃ j : Nat, names[j]? = some s

private theorem all_names (names rows : List Nat) (distinct : rows.Nodup)
    (length : names.length = rows.length) (covers : ∀ s ∈ rows, s ∈ names) : names.Perm rows := by
  induction rows generalizing names with
  | nil =>
    have : names = [] := List.eq_nil_of_length_eq_zero length
    rw [this]
  | cons s ss ih =>
    obtain ⟨left, right, rfl⟩ := List.append_of_mem (covers s (by simp))
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp distinct
    have same : (left ++ right).length = ss.length := by
      simp only [List.length_append, List.length_cons] at length ⊢
      omega
    have keep : ∀ t ∈ ss, t ∈ left ++ right := by
      intro t ht
      have other : t ≠ s := by rintro rfl; exact absent ht
      simpa [other] using covers t (List.mem_cons_of_mem _ ht)
    exact List.perm_middle.trans (List.Perm.cons s (ih _ tail same keep))

theorem permutation {rows names} (distinct : rows.Nodup) (kept : tracked rows names) :
    names.Perm rows := by
  apply all_names _ _ distinct kept.1
  intro s present
  obtain ⟨i, prior⟩ := List.mem_iff_getElem?.mp present
  exact List.mem_iff_getElem?.mpr (kept.2 i s prior)

/-- The observed symbol sum, positions in the final header and
    the numbered output of the selected table. Raw fields bypass
    the table, and retain their own length. -/
def prepared (tables : Array Alphabet) (out : Passes.Codes) (m : Meaning) (count : Nat) : Prop :=
  if m.code = 4 then m.plain ≤ 16 else
    m.code < 4 ∧ m.symbol < 256 ∧ m.plain ≤ 14 ∧
    ∃ rows sum a, tables[m.code]? = some a ∧ Frequencies.included rows m.symbol count sum ∧
      sum < 2 ^ 32 ∧ tracked rows (a.table.map Prod.fst) ∧ valid .jpeg a.size a.table ∧
      Assigned .jpeg a.table (out m.code)

theorem available {tables out m count payload} (present : 0 < count)
    (header : prepared tables out m count) (clean : payload < 2 ^ m.plain) :
    Issued.ready tables out ⟨m, payload⟩ := by
  unfold prepared at header
  split at header
  next raw =>
    refine ⟨clean, ?_⟩
    simp [raw, header]
  next coded =>
    obtain ⟨number, byte, width, rows, sum, a, here, kept, room, trackedNames, v, assigned⟩ := header
    exact Frequencies.ready kept byte present room (permutation kept.1 trackedNames)
      number width clean here v assigned

/-- The physical token names one kind. Its meaning is specified
    separately, before the choices of shared tables. -/
structure Input where
  kind : Nat
  meaning : Meaning
  payload : Nat

structure Scan where
  mode : Nat
  count : Tally.Counts
  n : Nat
  kind : Nat → Nat
  value : Nat → Meaning
  apart : Passes.Codes
  together : Passes.Codes
  initial : Passes.Words
  dc : Bool
  ac : Bool
  tables : Array Alphabet

def Scan.item (s : Scan) (t : Input) : Issued.Item :=
  ⟨Sharing.chosen s.dc s.ac t.meaning, t.payload⟩

def Scan.output (s : Scan) := Sharing.selected s.dc s.ac s.apart s.together

def Scan.bits (s : Scan) :=
  Sharing.trials s.n s.kind s.value s.apart s.together s.initial s.dc s.ac

def Scan.packed (s : Scan) (t : Input) :=
  Passes.load s.bits s.mode (t.kind * 2 ^ Passes.shift s.mode + t.payload)

def Scan.legal (s : Scan) (t : Input) : Prop :=
  t.kind < 512 ∧ t.meaning.code < 5 ∧ t.meaning.plain ≤ Passes.shift s.mode ∧
  t.payload < 2 ^ t.meaning.plain ∧
  Kinds.means s.mode t.kind t.meaning.code t.meaning.symbol t.meaning.plain ∧
  prepared s.tables s.output (s.item t).meaning (s.count t.kind)

def Scan.checked (s : Scan) (items : List Input) : Prop :=
  Tally.Batches (items.map Input.kind) s.count ∧ items.length < 2 ^ 32 ∧
  Kinds.enumerated s.mode s.n s.count s.kind s.value ∧
  ∀ t ∈ items, s.legal t

private theorem loaded (out : Passes.Codes) (m : Meaning) (payload : Nat) :
    Sent.sent (Passes.entry out m) payload = Issued.word out ⟨m, payload⟩ := rfl

theorem stored {s : Scan} {items t} (h : s.checked items) (member : t ∈ items) :
    Issued.ready s.tables s.output (s.item t) ∧
    s.packed t = Issued.word s.output (s.item t) := by
  obtain ⟨seen, len, listed, legal⟩ := h
  obtain ⟨small, valid, width, payload, shape, preparedHeader⟩ := legal t member
  have count := Tally.present seen (by simpa using len) _ small
  have used := count.2.mpr (List.mem_map.mpr ⟨t, member, rfl⟩)
  have clean : t.payload < 2 ^ (s.item t).meaning.plain := by
    change t.payload < 2 ^ (Sharing.chosen _ _ _).plain
    rw [(Sharing.fields _ _ _).2]
    exact payload
  refine ⟨available (Nat.pos_of_ne_zero used) preparedHeader clean, ?_⟩
  obtain ⟨i, inside, index, meaning, unique⟩ := (Kinds.lookup listed _ small).1 used
  have same : s.value i = t.meaning := (shape _).mp meaning
  have low : t.payload < 2 ^ Passes.shift s.mode :=
    Nat.lt_of_lt_of_le payload (Nat.pow_le_pow_right (by decide) width)
  rw [Scan.packed, Passes.load, Nat.mul_comm t.kind, Nat.mul_add_div (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt low, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt low, Scan.bits,
    Sharing.result _ _ _ _ _ _ inside index unique (by rwa [same]), same, loaded,
    Scan.output, Scan.item]

def Scan.stream (s : Scan) (items : List Input) : List Bool :=
  (items.map s.packed).flatMap (·.bits .jpeg)

theorem recovered {s : Scan} {items} (h : s.checked items)
    (books : s.tables.all fun a => a.kind.format = .jpeg && valid a.kind a.size a.table)
    (fields : ((items.map s.item).map Issued.request).all (·.fits s.tables))
    (file : File) (start : Nat) (feed : Feeds .jpeg file start (s.stream items)) :
    let requests := (items.map s.item).map Issued.request
    read .jpeg s.tables file start (requests.map Token.step) =
      .ok (requests, start + (s.stream items).length) := by
  have same : s.stream items = Issued.stream s.output (items.map s.item) := by
    unfold Scan.stream Issued.stream
    rw [List.map_map]
    exact congrArg (fun ws : List Word => ws.flatMap (·.bits .jpeg))
      (List.map_congr_left fun t ht => (stored h ht).2)
  rw [same] at feed ⊢
  apply Issued.recovered _ books fields file start feed
  intro q hq
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
  exact (stored h ht).1

/-- info: 'Kotsubu.Spec.Jpeg.HeaderNames.permutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms permutation

/-- info: 'Kotsubu.Spec.Jpeg.HeaderNames.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms available

/-- info: 'Kotsubu.Spec.Jpeg.HeaderNames.stored' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stored

/-- info: 'Kotsubu.Spec.Jpeg.HeaderNames.recovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms recovered

end Kotsubu.Spec.Jpeg.HeaderNames
