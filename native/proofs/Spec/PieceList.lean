import Spec.OutputRead

/-! # Reading a file through its links

Name each piece by its word index in the heap and the bytes that belong
to the output. Its data need not be adjacent to its header or to any
other part of the file. Even a piece with no bytes has a next field.
An internal list after output_rewind can have a tail of inactive pieces.
Only a list ending in a null link is ready to send to the caller. -/

namespace Kotsubu.Spec.Output

structure Piece where
  index : Nat
  data : Bytes

/-- Fields next, data and size are the first three wasm32 words of Piece. -/
structure Matches (h : Heap) (p : Piece) (next : Nat) : Prop where
  valid : p.index ≠ 0
  link : h.word p.index = 4 * next
  count : h.word (p.index + 2) = p.data.length
  readable : h.word (p.index + 1) + p.data.length ≤ h.bytes.length
  bytes : (h.bytes.drop (h.word (p.index + 1))).take p.data.length = p.data

def head (stop : Nat) : List Piece → Nat
  | [] => stop
  | p :: _ => p.index

def Chain (h : Heap) (stop : Nat) : List Piece → Prop
  | [] => True
  | p :: ps => Matches h p (head stop ps) ∧ Chain h stop ps

def file (ps : List Piece) : Bytes := ps.flatMap Piece.data

/-- Result.w, h, source_w, source_h, frames and general follow status.
    The consumer skips the address of the last piece. -/
structure Ready (h : Heap) (i : Nat) (ps : List Piece) : Prop where
  success : h.word i = 0
  first : h.word (i + 7) = 4 * head 0 ps
  size : h.word (i + 9) = (file ps).length
  links : Chain h 0 ps

variable {h h' : Heap} {i next fuel stop : Nat} {p : Piece} {ps qs : List Piece}

@[simp] theorem file_nil : file [] = [] := rfl
@[simp] theorem file_cons : file (p :: ps) = p.data ++ file ps := by
  simp [file]

theorem copied (link : Matches h p next) (past rest : Bytes) :
    step h ⟨p.index, past.length, past ++ List.replicate (p.data.length + rest.length) 0⟩ =
      some ⟨next, (past ++ p.data).length, past ++ p.data ++ List.replicate rest.length 0⟩ := by
  have bound : past.length + p.data.length ≤ past.length + (p.data.length + rest.length) := by omega
  simp only [step, link.count, link.link, link.bytes, link.readable, List.length_append,
    List.length_replicate, bound, and_self, ite_true, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  rw [List.take_left, ← List.drop_drop, List.drop_left]
  simp [List.drop_replicate]

/-- Every iteration consumes one link, even when its length is zero.
    Each store starts right behind the preceding data. -/
theorem collected (links : Chain h 0 ps) (enough : ps.length < fuel) (past : Bytes) :
    collect h fuel ⟨head 0 ps, past.length, past ++ List.replicate (file ps).length 0⟩ =
      some ⟨0, (past ++ file ps).length, past ++ file ps⟩ := by
  induction ps generalizing past fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ fuel => simp [collect, head]
  | cons p ps ih =>
    simp only [List.length_cons] at enough
    obtain ⟨link, tail⟩ := links
    cases fuel with
    | zero => omega
    | succ fuel =>
      simp only [collect, head, link.valid, ite_false, file_cons, List.length_append]
      rw [copied link past (file ps)]
      simpa [List.append_assoc, Nat.add_assoc] using ih tail (by omega : ps.length < fuel) (past ++ p.data)

/-- result() returns exactly file ps and fills the allocated array.
    In particular, a trailing empty piece neither skips nor adds a byte. -/
theorem delivered (ready : Ready h i ps) (enough : ps.length < fuel) :
    result h (4 * i) fuel = some ⟨0, (file ps).length, file ps⟩ := by
  simp only [result, beginRead, Nat.mul_div_cancel_left _ (by decide : 0 < 4),
    ready.success, ready.first, ready.size, ite_true]
  simpa using collected ready.links enough []

/-- A failed call does not consult a piece, including a piece that
    belonged to an earlier successful conversion. -/
theorem refused (failed : h.word i ≠ 0) :
    result h (4 * i) fuel = none := by
  simp [result, failed]

/-- Splitting a list at a link records exactly where the first traversal
    stops. No length or ordering assumption about the data blocks is needed. -/
theorem split (h : Heap) (stop : Nat) (ps qs : List Piece) :
    Chain h stop (ps ++ qs) ↔ Chain h (head stop qs) ps ∧ Chain h stop qs := by
  induction ps with
  | nil => simp [Chain]
  | cons p ps ih =>
    have atRest : head stop (ps ++ qs) = head (head stop qs) ps := by cases ps <;> rfl
    simp only [List.cons_append, Chain, atRest, ih, and_assoc]

/-- None of the header fields or used bytes of the earlier pieces was
    changed by an operation at the end. -/
def Same (h h' : Heap) (ps : List Piece) : Prop :=
  ∀ p ∈ ps, h'.word p.index = h.word p.index ∧
    h'.word (p.index + 1) = h.word (p.index + 1) ∧
    h'.word (p.index + 2) = h.word (p.index + 2) ∧
    h'.word (p.index + 1) + p.data.length ≤ h'.bytes.length ∧
    (h'.bytes.drop (h'.word (p.index + 1))).take p.data.length =
      (h.bytes.drop (h.word (p.index + 1))).take p.data.length

theorem Chain.kept (before : Chain h stop ps) (same : Same h h' ps) : Chain h' stop ps := by
  induction ps with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨link, tail⟩ := before
    obtain ⟨next, _, count, bound, data⟩ := same p (by simp)
    exact ⟨⟨link.valid, next.trans link.link, count.trans link.count, bound, data.trans link.bytes⟩,
      ih tail (fun q mem => same q (by simp [mem]))⟩

/-- append puts a piece immediately after the last used one. A skipped
    empty piece would still change its successor link. -/
theorem append_piece {new : Piece} (before : Chain h 0 (ps ++ [p])) (same : Same h h' ps)
    (last : Matches h' p new.index) (added : Matches h' new 0) :
    Chain h' 0 (ps ++ [p, new]) ∧ file (ps ++ [p, new]) = file (ps ++ [p]) ++ new.data := by
  refine ⟨(split ..).mpr ⟨((split ..).mp before).1.kept same, last, added, trivial⟩, ?_⟩
  simp [file, List.append_assoc]

/-- output_used keeps the previous contents of the last piece before
    the bytes just supplied by the writer. -/
theorem used {extra : Bytes} (before : Chain h 0 (ps ++ [p])) (same : Same h h' ps)
    (last : Matches h' { p with data := p.data ++ extra } 0) :
    let now := ps ++ [{ p with data := p.data ++ extra }]
    Chain h' 0 now ∧ file now = file (ps ++ [p]) ++ extra := by
  refine ⟨(split ..).mpr ⟨((split ..).mp before).1.kept same, last, trivial⟩, ?_⟩
  simp [file, List.append_assoc]

/-- output_cut restores a previously saved cursor within the piece.
    All pieces after that cursor are absent, even when no bytes of the
    cursor's own piece remain. -/
theorem cut {saved : Nat} (before : Chain h 0 (ps ++ p :: qs)) (same : Same h h' ps)
    (inside : saved ≤ p.data.length) (last : Matches h' { p with data := p.data.take saved } 0) :
    let now := ps ++ [{ p with data := p.data.take saved }]
    let size := (file ps).length + saved
    Chain h' 0 now ∧ (file now).length = size ∧ file now = (file (ps ++ p :: qs)).take size := by
  refine ⟨(split ..).mpr ⟨((split ..).mp before).1.kept same, last, trivial⟩, ?_, ?_⟩
  · simp [file, Nat.min_eq_left inside]
  · have suffix : (p.data ++ file qs).take saved = p.data.take saved :=
      List.take_append_of_le_length inside
    simp only [file, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at suffix ⊢
    symm
    rw [List.take_append, List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left, suffix]

/-- output_replace can replace the entire first piece. Its empty
    remainder stays linked to the following pieces. -/
theorem replace {new : Piece} {n : Nat} (before : Chain h 0 (p :: ps)) (same : Same h h' ps)
    (inside : n ≤ p.data.length) (fresh : Matches h' new p.index)
    (trim : Matches h' { p with data := p.data.drop n } (head 0 ps)) :
    let now := new :: { p with data := p.data.drop n } :: ps
    Chain h' 0 now ∧ file now = new.data ++ (file (p :: ps)).drop n := by
  refine ⟨⟨fresh, trim, before.2.kept same⟩, ?_⟩
  simp only [file_cons, List.drop_append_of_le_length inside]

/-- info: 'Kotsubu.Spec.Output.delivered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms delivered

end Kotsubu.Spec.Output
