import Spec.JpegTally
import Spec.JpegIssued

/-! # A JPEG token from its count to its table entry

Each pass through the used list fills one table. A final pass
places the uncoded fields in the same array. The length and symbol
belong to a slot even when some other slot shares its symbol. -/

namespace Kotsubu.Spec.Jpeg.Passes
open Writer KindsFollowed

abbrev Words := Nat → Nat
abbrev Codes := Nat → Words

/-- The suffix of an item does not enter the table. -/
def entry (output : Codes) (m : Meaning) :=
  Issued.liftCode (Issued.prefixOf output ⟨m, 0⟩) m.plain

/-- Even when a kind is reused with another payload the stored
    word has the same prefix, shift and total size. -/
private theorem same_entry (out : Codes) (m : Meaning) (payload : Nat) :
    entry out m = Issued.liftCode (Issued.prefixOf out ⟨m, payload⟩) m.plain := by
  simp only [entry, Issued.prefixOf, Issued.liftCode] <;> omega

def put (kind : Nat → Nat) (value : Nat → Meaning) (out : Codes) (table : Nat)
    (bits : Words) (i : Nat) : Words :=
  fun k => if (value i).code = table ∧ kind i = k then entry out (value i) else bits k

def pass (n : Nat) (kind : Nat → Nat) (value : Nat → Meaning) (out : Codes)
    (bits : Words) (table : Nat) :=
  (List.range n).foldl (put kind value out table) bits

def fill (n : Nat) (kind : Nat → Nat) (value : Nat → Meaning) (out : Codes)
    (bits : Words) :=
  (List.range 5).foldl (pass n kind value out) bits

private theorem through_slots {kind : Nat → Nat} (value : Nat → Meaning) (out : Codes)
    (table k i : Nat) (index : kind i = k) (slots : List Nat)
    (unique : ∀ j ∈ slots, kind j = k → j = i) (bits : Words) :
    slots.foldl (put kind value out table) bits k =
      if (value i).code = table ∧ i ∈ slots then entry out (value i) else bits k := by
  induction slots generalizing bits with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons, ih (fun a ha => unique a (List.mem_cons_of_mem _ ha))]
    by_cases eq : kind j = k
    · have same := unique j (by simp) eq
      subst j
      by_cases code : (value i).code = table <;> simp [put, index, code]
    · have diff : i ≠ j := by rintro rfl; exact eq index
      simp [put, eq, diff]

theorem installed {n k i : Nat} {kind : Nat → Nat} (value : Nat → Meaning)
    (out : Codes) (bits : Words) (inside : i < n) (index : kind i = k)
    (unique : ∀ j, j < n → kind j = k → j = i) (valid : (value i).code < 5) :
    fill n kind value out bits k = entry out (value i) := by
  have visit (tables : List Nat) (initial : Words) :
      tables.foldl (pass n kind value out) initial k =
        if (value i).code ∈ tables then entry out (value i) else initial k := by
    induction tables generalizing initial with
    | nil => simp
    | cons t ts ih =>
      rw [List.foldl_cons, ih, pass, through_slots value out t k i index _
        (fun j hj => unique j (List.mem_range.mp hj))]
      by_cases found : (value i).code ∈ ts <;> simp [inside, found]
  unfold fill
  rw [visit]
  simp [valid]

/-- Number of low bits under the kind, including unused space in
    a 32-bit token. -/
def shift (scan : Nat) := if scan = 0 then 11 else if scan = 1 then 8 else if scan = 2 then 23 else 7

theorem layouts : shift 0 = 11 ∧ shift 1 = 8 ∧ shift 2 = 23 ∧ shift 3 = 7 := by decide

def load (bits : Words) (scan token : Nat) : Word :=
  Sent.sent (bits (token / 2 ^ shift scan)) (token % 2 ^ shift scan)

theorem token {scan n k table symbol plain payload : Nat} {kind : Nat → Nat} {value : Nat → Meaning}
    {ks count tables out} (bits : Words)
    (seen : Tally.Batches ks count) (length : ks.length < 2 ^ 32)
    (listed : Kinds.enumerated scan n count kind value)
    (small : k < 512) (used : k ∈ ks)
    (layout : Kinds.means scan k table symbol plain)
    (ready : Issued.ready tables out ⟨⟨table, symbol, plain⟩, payload⟩)
    (room : plain ≤ shift scan) :
    let t : Issued.Item := ⟨⟨table, symbol, plain⟩, payload⟩
    let packed := load (fill n kind value out bits) scan (k * 2 ^ shift scan + payload)
    packed = Issued.word out t ∧ packed.Clean ∧ packed.size ≤ 30 ∧
    emit .jpeg (tables.map fun a => number .jpeg a.table) (Issued.request t) =
      some (packed.bits .jpeg) := by
  obtain ⟨i, inside, index, meaning, unique⟩ := (Tally.registered seen length listed).1 k small used
  have same := (layout _).mp meaning
  have valid : (value i).code < 5 := by
    rw [same]
    change table < 5
    have h := ready.2
    dsimp only at h
    split at h
    · omega
    · exact Nat.lt_trans h.1 (by decide)
  have low : payload < 2 ^ shift scan :=
    Nat.lt_of_lt_of_le (show payload < 2 ^ plain from ready.1)
      (Nat.pow_le_pow_right (by decide) room)
  dsimp only
  rw [load, Nat.mul_comm k, Nat.mul_add_div (by exact Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt low, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt low,
    installed value out bits inside index unique valid, same, same_entry out _ payload]
  exact ⟨rfl, Issued.named ready⟩

/-- info: 'Kotsubu.Spec.Jpeg.Passes.installed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms installed

/-- info: 'Kotsubu.Spec.Jpeg.Passes.layouts' does not depend on any axioms -/
#guard_msgs in #print axioms layouts

/-- info: 'Kotsubu.Spec.Jpeg.Passes.token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms token

end Kotsubu.Spec.Jpeg.Passes
