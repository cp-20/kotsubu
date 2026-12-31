import Spec.JpegACCorrections

/-! # A JPEG block's end from the two physical lists

For a marked slot take the pending count from blocks_of and the
string from put_last_bits. For an ordinary slot use the token left
by last_ends. In either case the chosen words have the right
numbers and payloads for the same sequence of corrections. -/

namespace Kotsubu.Spec.Jpeg.ACRebuild
open ACNotes ACRecord ACRunUpdate ACUpdates ACCorrections

def rebuilt (v : Cell) (k : Nat) (records rawWords : List Nat) :=
  let after := visit (change 2) k v records
  emitted after (query k records).1 rawWords

def physical (t : Nat → Nat) (first last : Nat) :=
  (List.range ((last - first + 15) / 16)).map t

def source (t string : Nat → Nat) (first last : Nat) (bs : List Bool) :=
  RawCorrections.written t (last - first) ((last - first + 15) / 16) ∧
  (∀ i, first ≤ i → i < last →
    Last.checked t first last i = (string (i / 16)).testBit (15 - i % 16)) ∧
  RawCorrections.source string first last = bs

theorem part {t string first last bs} (h : source t string first last bs) :
    physical t first last = raw bs ∧ bs.length = last - first := by
  obtain ⟨encoded, bit, rfl⟩ := h
  exact ⟨(ACRaw.values encoded bit).symm, by simp [RawCorrections.source]⟩

theorem decided {s : ACNotes.State} {v : Cell} {bs : List Bool}
    (valid : ACNotes.ok s) (right : consistent v bs) (bound : s.pending ≤ 32767) :
    (choice s v.odd = .packed → s.pending = 1 ∧ bs.length ≤ 13) ∧
    (choice s v.odd = .covered ↔ s.pending = 0) ∧
    (∀ n, choice s v.odd = .run n → n = s.pending ∧ 0 < n ∧ n ≤ 32767) := by
  unfold choice
  split
  next =>
    by_cases none : s.pending = 0
    · simp [none]
    · simp [none]
      omega
  next plain =>
    have keep : v.odd = false ∧ needed s = false := by simpa using plain
    have one := omitted valid keep.2
    simp [one, (right keep.1).1]

def attached (v : Cell) (k : Nat) (records : List Nat)
    (t string : Nat → Nat) (first last : Nat) (bs : List Bool) :=
  (visit (change 2) k v records).odd = true → source t string first last bs

theorem rebuild {v : Cell} {bs : List Bool} {t string first last k records}
    (observed : attached v k records t string first last bs) :
    rebuilt v k records (physical t first last) = rebuilt v k records (raw bs) := by
  unfold attached at observed
  by_cases marked : (visit (change 2) k v records).odd = true
  · rw [(part (observed marked)).1]
  · simp [rebuilt, emitted, marked]

theorem values {v : Cell} {bs : List Bool} {t string first last}
    (ok : consistent v bs) (run : Nat) (left : List Block) (b : Block) (right : List Block)
    (has : 0 < b.signs) (few : (left ++ b :: right).length ≤ 32)
    (fit : ∀ a ∈ left ++ b :: right, a.signs ≤ 63) (start : run ≤ 32735)
    (present : attached v (walk (beginAt run) left).index (notes (beginAt run) (left ++ b :: right))
      t string first last bs) :
    let s := walk (beginAt run) left
    let records := notes (beginAt run) (left ++ b :: right)
    rebuilt v s.index records (physical t first last) =
      (RefineEnd.words 2 (choice s v.odd) bs).map (TokenBuffer.value 2) := by
  have small : left.length < 32 := by simp only [List.length_append, List.length_cons] at few; omega
  have prior : ∀ a ∈ left, a.signs ≤ 63 := fun a ha => fit a (by simp [ha])
  have bound := (room small prior start has).2.1
  have changed := agrees (change 2) v run left b right has few fit start
  have found := (lookup run left b has right few fit start).2
  dsimp only at changed found ⊢
  rw [rebuild present]
  unfold rebuilt
  rw [changed, found]
  exact selected ok bound

def validAt (scan : Scan) (c : Cursor) (s : ACNotes.State) :=
  if s.pending = 0 then scan.last < c.k ∨ 0 < c.ends else c.k ≤ scan.last ∧ c.ends = 0

theorem allowed {scan : Scan} {c : Cursor} {s : ACNotes.State} {v : Cell} {bs : List Bool}
    (valid : ACNotes.ok s) (right : consistent v bs) (bound : s.pending ≤ 32767)
    (pos : validAt scan c s) :
    RefineEnd.allowed scan c (choice s v.odd) bs := by
  obtain ⟨packed, covered, run⟩ := decided valid right bound
  unfold validAt at pos
  cases h : choice s v.odd with
  | covered =>
    rw [ite_eq_left (covered.mp h)] at pos
    exact pos
  | packed =>
    obtain ⟨one, short⟩ := packed h
    rw [ite_eq_right (by omega)] at pos
    exact ⟨pos.1, pos.2, short⟩
  | run n =>
    have count := run n h
    rw [ite_eq_right (by omega)] at pos
    exact ⟨pos.1, pos.2, count.2⟩

/-- info: 'Kotsubu.Spec.Jpeg.ACRebuild.part' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms part

/-- info: 'Kotsubu.Spec.Jpeg.ACRebuild.decided' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decided

/-- info: 'Kotsubu.Spec.Jpeg.ACRebuild.rebuild' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rebuild

/-- info: 'Kotsubu.Spec.Jpeg.ACRebuild.values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms values

/-- info: 'Kotsubu.Spec.Jpeg.ACRebuild.allowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms allowed

end Kotsubu.Spec.Jpeg.ACRebuild
