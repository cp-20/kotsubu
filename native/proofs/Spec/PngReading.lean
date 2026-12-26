import Spec.PngDelivered
import Spec.PngRepeat

/-! # The steps of png-reader.c, from the first decompressed byte to the last row

The machine below has the numbers of the C reader, and one step for each
thing that this does with them. CBMC proves the conditions of the steps
where the C code takes them, for the macros of the same names in
memory/png-rows.h:

  receive   PNG_INFLATE   zlib_read() appends bytes to the window
  slide     PNG_HISTORY   keep_history() makes room, but keeps all bytes that are still needed
  decode    PNG_DECODE    decode_rows() restores one row, or two at the same time
  copy      PNG_REPEATS   the same row once more
  take      PNG_TAKE      take_rows() empties the ring
  next      PNG_ADVANCE   next_pass() goes on with the next pass that has pixels

They can come in any order that their conditions allow. That is more than
what the reader does. Each of them is a move of `Reader` or none, so the
rows that leave the machine are those of the definition. -/

namespace Kotsubu.Spec.Png.Places

/-! ## Bytes

CBMC looks at one byte, which can be any. These three theorems make a
statement about the whole window of it. -/

/-- PNG_RETAINED: a window that keeps its last bytes has lost the first ones. -/
theorem retained {old new : List UInt8} (shorter : new.length ≤ old.length)
    (same : ∀ i, old.length - new.length ≤ i → i < old.length →
      new[i - (old.length - new.length)]? = old[i]?) :
    new = old.drop (old.length - new.length) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop]
  by_cases h : i < new.length
  · have eq := same (old.length - new.length + i) (by omega) (by omega)
    rwa [Nat.add_sub_cancel_left] at eq
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- PNG_STREAM: byte number i of the stream is `gone` places further to the
    front in the window. Then this is the end of what has arrived. -/
theorem followed {stream data : List UInt8} {gone : Nat} (size : gone + data.length = stream.length)
    (same : ∀ i, gone ≤ i → i < gone + data.length → data[i - gone]? = stream[i]?) :
    data = stream.drop gone := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop]
  by_cases h : i < data.length
  · have eq := same (gone + i) (by omega) (by omega)
    rwa [Nat.add_sub_cancel_left] at eq
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- PNG_CHUNK_IS: with that, the next bytes behind the row cursor are the
    next ones of the stream. -/
theorem chunk_is {stream : List UInt8} {gone row used : Nat} (here : used = gone + row) (n : Nat) :
    ((stream.drop gone).drop row).take n = (stream.drop used).take n := by
  rw [List.drop_drop, here]

/-! ## The machine -/

/-- A filter and its payload become a row. -/
def restored (w bits : Nat) (p : Pass) (j : Nat) (saved : File) (chunk : List UInt8) : File :=
  Reader.restore w bits p j saved (chunk.headD 0) chunk.tail

/-- The next n rows, each of them with the one before it above -/
def following (w bits : Nat) (p : Pass) : Nat → Nat → File → List UInt8 → List File
  | 0, _, _, _ => []
  | n + 1, j, saved, bytes =>
    let row := restored w bits p j saved (bytes.take (stride w bits p))
    row :: following w bits p n (j + 1) row (bytes.drop (stride w bits p))

/-- `left` has the bytes for the rest of this pass. `out` are the rows that
    have left the ring. The reader has `y` in the ring here. -/
structure Machine where
  pass : Pass
  later : List Pass
  left : Nat
  window : Window
  above : File
  ring : Ring File
  out : Produced

namespace Machine

def pending (m : Machine) : List UInt8 := m.window.data.drop m.window.row

def begin (w h bits : Nat) (p : Pass) (later : List Pass) (spare : File) (storage : Nat → File) (last : Nat) : Machine :=
  ⟨p, later, lines w h p * stride w bits p, ⟨[], 0⟩, spare, Ring.start storage last, []⟩

def receive (m : Machine) (part : List UInt8) : Machine := { m with window := m.window.feed part }

def slide (m : Machine) : Machine := { m with window := m.window.slide m.window.skip }

def decode (w bits : Nat) (direct : Bool) (m : Machine) (n : Nat) : Machine :=
  let rows := following w bits m.pass n m.ring.y m.above m.pending
  { m with
    left := m.left - n * stride w bits m.pass
    window := m.window.consume (n * stride w bits m.pass)
    above := rows.getLastD m.above
    ring := m.ring.push direct n fun i => rows.getD (i - m.ring.y) .empty }

def copy (w bits : Nat) (m : Machine) : Machine :=
  { m with
    left := m.left - stride w bits m.pass
    window := m.window.consume (stride w bits m.pass)
    ring := m.ring.copy }

def take (m : Machine) : Machine :=
  { m with
    out := m.out ++ (List.range (m.ring.waiting + m.ring.again)).map fun i => ((m.pass, m.ring.sent + i), m.ring.supply i)
    ring := m.ring.drain }

def next (w h bits : Nat) (m : Machine) (p : Pass) (later : List Pass) : Machine :=
  { m with
    pass := p
    later := later
    left := lines w h p * stride w bits p
    ring := Ring.start m.ring.slot m.ring.newest }

/-- PNG_REPEAT: filter Up with zeros, or the same bytes as in the row above
    with a filter that doesn't look at that. They have to be in the window. -/
def same (w bits : Nat) (m : Machine) : Prop :=
  let size := stride w bits m.pass
  let chunk := m.pending.take size
  0 < m.ring.y ∧ ((chunk.headD 0 = 2 ∧ chunk.tail = List.replicate (size - 1) 0) ∨
    ((chunk.headD 0).toNat ≤ 1 ∧ size ≤ m.window.row ∧
      chunk = (m.window.data.drop (m.window.row - size)).take size))

/-- PNG_ROOM_FOR. A canvas (`plain`) has a place for every row. -/
def room (plain direct : Bool) (r : Ring File) (n : Nat) : Prop :=
  r.again = 0 ∧ (n = 1 ∨ n = 2 ∧ direct) ∧ (plain = false → r.waiting ≠ 0 → r.newest + n < 8)

/-- All that the reader can do with a picture. The list has what the
    decompressor has appended up to now, in any pieces. -/
inductive Run (w h bits : Nat) (plain direct : Bool) (ps : List Pass) : Parts → Machine → Prop where
  | begin {p later} (spare : File) (storage : Nat → File) (all : ps = p :: later) (some : 0 < lines w h p) :
    Run w h bits plain direct ps [] (begin w h bits p later spare storage 7)
  | receive {parts m} (part : List UInt8) (run : Run w h bits plain direct ps parts m) :
    Run w h bits plain direct ps (parts ++ [part]) (m.receive part)
  | slide {parts m} (run : Run w h bits plain direct ps parts m) :
    Run w h bits plain direct ps parts m.slide
  | decode {parts m n} (run : Run w h bits plain direct ps parts m) (fits : room plain direct m.ring n)
      (there : n * stride w bits m.pass ≤ m.pending.length) (due : n * stride w bits m.pass ≤ m.left) :
    Run w h bits plain direct ps parts (m.decode w bits direct n)
  | copy {parts m} (run : Run w h bits plain direct ps parts m) (ring : plain = false)
      (there : stride w bits m.pass ≤ m.pending.length) (due : stride w bits m.pass ≤ m.left)
      (same : m.same w bits) :
    Run w h bits plain direct ps parts (m.copy w bits)
  | take {parts m} (run : Run w h bits plain direct ps parts m) (ring : plain = false) :
    Run w h bits plain direct ps parts m.take
  | next {parts m p later} (skipped : List Pass) (run : Run w h bits plain direct ps parts m) (ring : plain = false)
      (over : m.left = 0) (empty : m.ring.waiting = 0 ∧ m.ring.again = 0)
      (order : m.later = skipped ++ p :: later) (none : ∀ q ∈ skipped, lines w h q = 0) (some : 0 < lines w h p) :
    Run w h bits plain direct ps parts (m.next w h bits p later)

/-- PNG_DELIVERED, when no further row is left: there is no other pass with
    pixels, and the ring is empty. -/
def finished (w h bits : Nat) (plain : Bool) (m : Machine) : Prop :=
  m.left < stride w bits m.pass ∧ (∀ q ∈ m.later, lines w h q = 0) ∧ (plain = false → m.ring.waiting = 0 ∧ m.ring.again = 0)

/-- What there is then: the rows on the canvas, or those that the ring has delivered -/
def result (plain : Bool) (m : Machine) : Produced :=
  if plain then (List.range m.ring.y).map fun i => ((m.pass, i), m.ring.slot i) else m.out

/- A filter that arrives alone, a slide, and then the samples: the row is the
   one from the file. If the window loses the last byte that it had before the
   samples, it's another one. -/
private def split (lose : Nat) : Machine :=
  let m := begin 1 1 24 ⟨0, 0, 1, 1⟩ [] .empty (fun _ => .empty) 7 |>.receive [2] |>.slide
  { m with window.data := m.window.data.drop lose } |>.receive [5, 6, 7, 9] |>.decode 1 24 true 1 |>.take

#guard (split 0).result false |>.map (·.2.data.toList) |> (· == [[5, 6, 7]])
#guard (split 1).result false |>.map (·.2.data.toList) |> (· == [[6, 7, 9]])
#guard (split 0).left == 0 && (split 0).pending == [9]

/-! ## The rows are those of `Reader` -/

variable {w h bits : Nat} {plain direct : Bool} {ps : List Pass} {parts : Parts} {m : Machine}

theorem extend {jobs : List Task} {spare : File} {r : Reader} (more : Parts)
    (run : Reader.Run w bits (Reader.start jobs spare parts) r) :
    Reader.Run w bits (Reader.start jobs spare (parts ++ more)) { r with later := r.later ++ more } := by
  induction run with
  | start => exact .start
  | step _ move ih =>
    refine .step ih ?_
    cases move with
    | receive => exact .receive
    | row got full => exact .row got full

theorem steps {a b c : Reader} (first : Reader.Run w bits a b) (then_ : Reader.Run w bits b c) :
    Reader.Run w bits a c := by
  induction then_ with
  | start => exact first
  | step _ move ih => exact .step ih move

/-- One row, as in decode_rows() and for a copy -/
theorem one {r : Reader} {p : Pass} {j : Nat} {jobs : List Task} (task : r.jobs = (p, j) :: jobs)
    (there : stride w bits p ≤ r.ready.flatten.length) :
    let row := restored w bits p j r.above (r.ready.flatten.take (stride w bits p))
    ∃ rest, Reader.Move w bits r ⟨jobs, row, rest, r.later, r.sent ++ [((p, j), row)]⟩ ∧
      rest.flatten = r.ready.flatten.drop (stride w bits p) := by
  obtain ⟨_, above, ready, later, sent⟩ := r
  subst task
  obtain ⟨chunk, rest, eq⟩ : ∃ chunk rest, pull (stride w bits p) ready = (chunk, rest) :=
    ⟨_, _, (Prod.eta _).symm⟩
  have flat := pull_flat (stride w bits p) ready
  rw [eq] at flat
  obtain ⟨rfl, left⟩ := flat
  have full : (ready.flatten.take (stride w bits p)).length = stride w bits p := by
    rw [List.length_take]; exact Nat.min_eq_left there
  refine ⟨rest, ?_, left⟩
  cases first : ready.flatten.take (stride w bits p) with
  | nil => rw [first] at full; have : 0 = 1 + (across w p * bits + 7) / 8 := full; omega
  | cons filter bytes =>
    rw [first] at eq full
    exact .row eq full

theorem stride_pos (w bits : Nat) (p : Pass) : 0 < stride w bits p := by unfold stride; omega

theorem following_length (p : Pass) (n j : Nat) (saved : File) (bytes : List UInt8) :
    (following w bits p n j saved bytes).length = n := by
  induction n generalizing j saved bytes with
  | zero => rfl
  | succ n ih => simp [following, ih]

/-- The last filter and payload that were used, and the row above the next one -/
def Last (w bits : Nat) (p : Pass) (y : Nat) (done : List UInt8) (above : File) : Prop :=
  0 < y → ∃ front bytes saved, done = front ++ bytes ∧ bytes.length = stride w bits p ∧
    above = restored w bits p (y - 1) saved bytes

theorem several {p : Pass} (n : Nat) {r : Reader} {j height : Nat} {jobs : List Task} {done : List UInt8}
    (task : r.jobs = todo p j height ++ jobs) (some : n ≤ height)
    (there : n * stride w bits p ≤ r.ready.flatten.length) (last : Last w bits p j done r.above) :
    let rows := following w bits p n j r.above r.ready.flatten
    ∃ next, Reader.Run w bits r next ∧ next.later = r.later ∧
      next.jobs = todo p (j + n) (height - n) ++ jobs ∧ next.above = rows.getLastD r.above ∧
      next.ready.flatten = r.ready.flatten.drop (n * stride w bits p) ∧
      next.sent = r.sent ++ numbered p j rows ∧
      Last w bits p (j + n) (done ++ r.ready.flatten.take (n * stride w bits p)) next.above := by
  induction n generalizing r j height done with
  | zero => exact ⟨r, .start, rfl, by simpa using task, rfl, by simp, by simp [following, numbered], by simpa using last⟩
  | succ n ih =>
    obtain ⟨height, rfl⟩ : ∃ k, height = k + 1 := ⟨height - 1, by omega⟩
    have h := there
    rw [Nat.succ_mul] at h
    rw [show todo p j (height + 1) = (p, j) :: todo p (j + 1) height by simp [todo, List.range'_succ], List.cons_append] at task
    obtain ⟨rest, move, flat⟩ := one (w := w) (bits := bits) task (by omega)
    let bytes := r.ready.flatten.take (stride w bits p)
    let row := restored w bits p j r.above bytes
    have size : bytes.length = stride w bits p := by
      simp only [bytes, List.length_take]; exact Nat.min_eq_left (by omega)
    obtain ⟨next, run, later, jobs', above, ready, sent, last'⟩ :=
      ih (r := ⟨todo p (j + 1) height ++ jobs, row, rest, r.later, r.sent ++ [((p, j), row)]⟩) (j := j + 1)
        (height := height) (done := done ++ bytes) rfl (by omega) (by simp only [flat, List.length_drop]; omega)
        (fun _ => ⟨done, bytes, r.above, rfl, size, rfl⟩)
    simp only at above ready sent last'
    rw [flat] at above ready sent last'
    refine ⟨next, steps (.step .start move) run, later, ?_, ?_, ?_, ?_, ?_⟩
    · rw [jobs', show j + 1 + n = j + (n + 1) by omega, show height + 1 - (n + 1) = height - n by omega]
    · rw [above]
      simp only [following]
      cases following w bits p n (j + 1) row (r.ready.flatten.drop (stride w bits p)) with
      | nil => rfl
      | cons a as => simp [List.getLastD]
    · rw [ready, List.drop_drop, Nat.succ_mul, Nat.add_comm]
    · rw [sent]
      simp [following, numbered, List.zipIdx_cons, row, bytes]
    · rw [show j + (n + 1) = j + 1 + n by omega, Nat.succ_mul, Nat.add_comm (n * _), List.take_add, ← List.append_assoc]
      exact last'

/-! ## Copies -/

/-- With these bytes, the filter gives the row above once more. -/
theorem repeated {done : List UInt8} {gone : Nat} {r : Reader} (inside : gone ≤ done.length)
    (window : m.window = Window.view done r.ready.flatten gone) (above : r.above = m.above)
    (last : Last w bits m.pass m.ring.y done m.above) (there : stride w bits m.pass ≤ r.ready.flatten.length)
    (same : m.same w bits) :
    restored w bits m.pass m.ring.y r.above (r.ready.flatten.take (stride w bits m.pass)) = m.above := by
  obtain ⟨after, choice⟩ := same
  obtain ⟨front, bytes, saved, rfl, size, eq⟩ := last after
  have pending : m.pending = r.ready.flatten := by rw [pending, window]; exact Window.available ..
  rw [pending] at choice
  generalize chunkEq : r.ready.flatten.take (stride w bits m.pass) = chunk at choice ⊢
  have length : chunk.length = stride w bits m.pass := by
    rw [← chunkEq, List.length_take]; exact Nat.min_eq_left there
  have positive := stride_pos w bits m.pass
  have ne : m.ring.y ≠ 0 := by omega
  obtain ⟨filter, payload, rfl⟩ : ∃ a b, chunk = a :: b := List.exists_cons_of_length_pos (by omega)
  obtain ⟨prior, before, rfl⟩ : ∃ a b, bytes = a :: b := List.exists_cons_of_length_pos (by omega)
  simp only [List.length_cons] at length size
  rw [above]
  simp only [restored, Reader.restore, List.headD_cons, List.tail_cons, previous, ne, ite_false] at choice eq ⊢
  have sizes : ByteArray.size ⟨payload.toArray⟩ = ByteArray.size ⟨before.toArray⟩ := by
    change payload.toArray.size = before.toArray.size
    simp only [List.size_toArray]; omega
  rw [eq]
  refine repeat_result _ filter.toNat prior.toNat ⟨payload.toArray⟩ ⟨before.toArray⟩ _ sizes ?_
  rcases choice with ⟨rfl, zeros⟩ | ⟨small, kept, equal⟩
  · refine .inl ⟨rfl, ?_⟩
    apply ByteArray.ext
    apply Array.toList_inj.mp
    change payload.toArray.toList = (Array.replicate payload.toArray.size 0).toList
    rw [Array.toList_replicate, List.size_toArray, List.toList_toArray, zeros, List.length_replicate]
  · have here := Window.preceding front (prior :: before) r.ready.flatten gone
      (by rw [← window, List.length_cons, size]; exact kept) (by simp)
    simp only [List.length_cons, size] at here
    rw [← window] at here
    rw [here] at equal
    cases equal
    exact .inr ⟨small, rfl, rfl⟩

/-! ## The invariant -/

/-- In the ring, `Holds`. On the canvas, row y is in place y. -/
def Storage (plain : Bool) (expected : Nat → File) (r : Ring File) : Prop :=
  if plain then (r.onCanvas ∧ r.sent = 0) ∧ ∀ i, i < r.y → r.slot i = expected i else Ring.Holds expected r

theorem Storage.change {a b : Nat → File} {r : Ring File} (ok : Storage plain a r) (same : ∀ i, i < r.y → a i = b i) :
    Storage plain b r := by
  cases plain with
  | true =>
    simp only [Storage, ite_true] at ok ⊢
    exact ⟨ok.1, fun i hi => (ok.2 i hi).trans (same i hi)⟩
  | false =>
    simp only [Storage, Bool.false_eq_true, ite_false] at ok ⊢
    have count := ok.count
    exact ⟨ok.bound, ok.room, count, fun i hi => (ok.live i hi).trans (same _ (by omega)),
      fun i hi => (ok.copies i hi).trans (same _ (by omega)), fun hy => (ok.above hy).trans (same _ (by omega))⟩

theorem Storage.push {expected : Nat → File} {r : Ring File} {n : Nat} (ok : Storage plain expected r)
    (fits : room plain direct r n) : Storage plain expected (r.push direct n expected) := by
  have some : 0 < n := by rcases fits.2.1 with h | h <;> omega
  cases plain with
  | true =>
    simp only [Storage, ite_true] at ok ⊢
    obtain ⟨place, canvas⟩ := Ring.canvas_step ok.1.1 direct some expected
    refine ⟨⟨canvas, ok.1.2⟩, fun i hi => ?_⟩
    change i < r.y + n at hi
    simp only [Ring.push, place]
    split
    · congr 1; omega
    · exact ok.2 i (by omega)
  | false =>
    simp only [Storage, Bool.false_eq_true, ite_false] at ok ⊢
    exact Ring.pushed ok ⟨fits.1, fits.2.1, fits.2.2 rfl⟩

theorem Storage.sent {expected : Nat → File} {r : Ring File} (ok : Storage plain expected r) : r.sent ≤ r.y := by
  unfold Storage at ok
  split at ok
  · have := ok.1.2; omega
  · have := ok.count; omega

theorem last_of (rows : List File) (n : Nat) (count : rows.length = n) (some : 0 < n) (above : File) :
    rows.getD (n - 1) .empty = rows.getLastD above := by
  subst count
  cases rows with
  | nil => exact absurd some (Nat.lt_irrefl _)
  | cons a as =>
    simp only [List.getLastD, List.getD, List.length_cons, Nat.add_sub_cancel]
    rw [List.getLast_eq_getElem]
    simp

structure Good (w h bits : Nat) (plain : Bool) (ps : List Pass) (spare : File) (parts : Parts) (m : Machine)
    (r : Reader) (done : List UInt8) (gone : Nat) (earlier : Produced) (expected : Nat → File) : Prop where
  run : Reader.Run w bits (Reader.start (schedule w h ps) spare parts) r
  arrived : r.later = []
  inside : m.ring.y ≤ lines w h m.pass
  jobs : r.jobs = todo m.pass m.ring.y (lines w h m.pass - m.ring.y) ++ schedule w h m.later
  left : m.left = (lines w h m.pass - m.ring.y) * stride w bits m.pass
  above : r.above = m.above
  kept : gone ≤ done.length
  window : m.window = Window.view done r.ready.flatten gone
  last : Last w bits m.pass m.ring.y done m.above
  sent : r.sent = earlier ++ (List.range m.ring.y).map fun i => ((m.pass, i), expected i)
  storage : Storage plain expected m.ring
  prior : 0 < m.ring.y → expected (m.ring.y - 1) = m.above
  single : plain = true → earlier = []
  out : m.out = earlier ++ (List.range m.ring.sent).map fun i => ((m.pass, i), expected i)

/-- A slide by any distance up to the next row. How far it goes, only
    matters to the decompressor, see `Window.history`. -/
theorem Good.slid {spare : File} {r : Reader} {done : List UInt8} {gone : Nat} {earlier : Produced} {expected : Nat → File}
    (g : Good w h bits plain ps spare parts m r done gone earlier expected) (n : Nat) (bound : n ≤ done.length - gone) :
    Good w h bits plain ps spare parts { m with window := m.window.slide n } r done (gone + n) earlier expected :=
  { g with
    kept := by have := g.kept; omega
    window := by
      change m.window.slide n = _
      rw [g.window]; exact Window.move done r.ready.flatten gone n bound }

theorem numbered_eq (p : Pass) (j : Nat) (rows : List File) :
    numbered p j rows = (List.range rows.length).map fun i => ((p, j + i), rows.getD i .empty) := by
  apply List.ext_getElem?
  intro i
  simp only [numbered, List.getElem?_map, List.getElem?_zipIdx]
  by_cases h : i < rows.length
  · simp [h, List.getD]
  · simp [h]

theorem no_rows {qs : List Pass} (none : ∀ q ∈ qs, lines w h q = 0) (more : List Pass) :
    schedule w h (qs ++ more) = schedule w h more := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    have zero : todo q 0 (lines w h q) = [] := by simp [none q (by simp), todo]
    change todo q 0 (lines w h q) ++ schedule w h (qs ++ more) = _
    rw [zero, List.nil_append, ih fun q hq => none q (by simp [hq])]

theorem good (run : Run w h bits plain direct ps parts m) :
    ∃ spare r done gone earlier expected, Good w h bits plain ps spare parts m r done gone earlier expected := by
  induction run with
  | @begin p later spare storage all some =>
    subst all
    refine ⟨spare, Reader.start (schedule w h (p :: later)) spare [], [], 0, [], fun _ => .empty, ?_⟩
    refine ⟨.start, rfl, Nat.zero_le _, ?_, ?_, rfl, Nat.le_refl _, ?_, fun h => absurd h (Nat.lt_irrefl _), ?_, ?_,
      fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl, ?_⟩
    · simp [Reader.start, Machine.begin, Ring.start, schedule]
    · simp [Machine.begin, Ring.start]
    · simp [Machine.begin, Window.view, Reader.start]
    · simp [Reader.start, Machine.begin, Ring.start]
    · unfold Storage
      split
      · exact ⟨⟨Ring.canvas_start storage, rfl⟩, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      · exact Ring.initial storage (by omega)
    · simp [Machine.begin, Ring.start]
  | @receive parts m part _ ih =>
    obtain ⟨spare, r, done, gone, earlier, expected, g⟩ := ih
    obtain ⟨jobs, above, ready, later, sent⟩ := r
    have arrived := g.arrived
    subst arrived
    refine ⟨spare, ⟨jobs, above, ready ++ [part], [], sent⟩, done, gone, earlier, expected, ?_⟩
    exact { g with
      run := .step (extend [part] g.run) .receive
      arrived := rfl
      window := by
        change m.window.feed part = _
        rw [g.window, Window.input]; simp }
  | @slide parts m _ ih =>
    obtain ⟨spare, r, done, gone, earlier, expected, g⟩ := ih
    have bound : m.window.skip ≤ done.length - gone := by
      have row : m.window.row = done.length - gone := by rw [g.window]; rfl
      rw [← row]; exact Nat.min_le_right _ _
    exact ⟨spare, r, done, gone + m.window.skip, earlier, expected, g.slid _ bound⟩
  | @decode parts m n _ fits there due ih =>
    obtain ⟨spare, r, done, gone, earlier, expected, g⟩ := ih
    have pending : m.pending = r.ready.flatten := by rw [Machine.pending, g.window]; exact Window.available ..
    rw [pending] at there
    have some : n ≤ lines w h m.pass - m.ring.y := by
      rw [g.left] at due
      exact Nat.le_of_mul_le_mul_right due (stride_pos w bits m.pass)
    let size := stride w bits m.pass
    let rows := following w bits m.pass n m.ring.y m.above r.ready.flatten
    have count : rows.length = n := following_length ..
    let expected' := fun i => if i < m.ring.y then expected i else rows.getD (i - m.ring.y) .empty
    obtain ⟨next, moves, later, jobs, above, ready, sent, last⟩ :=
      several n g.jobs some there (by rw [g.above]; exact g.last)
    rw [g.above] at above sent
    have taken : (r.ready.flatten.take (n * size)).length = n * size := by
      rw [List.length_take]; exact Nat.min_eq_left there
    have inside := g.inside
    have storage : Storage plain expected' (m.ring.push direct n expected') :=
      (g.storage.change (fun i hi => by simp [expected', hi])).push fits
    have ringEq : m.ring.push direct n (fun i => rows.getD (i - m.ring.y) .empty) = m.ring.push direct n expected' := by
      simp only [Ring.push, Ring.mk.injEq, and_true]
      funext k
      split
      · have : ¬m.ring.y + (k - m.ring.next direct) < m.ring.y := by omega
        simp [expected', this]
      · rfl
    have machine : m.decode w bits direct n =
        { m with left := m.left - n * size, window := m.window.consume (n * size), above := rows.getLastD m.above,
                 ring := m.ring.push direct n expected' } := by
      rw [← ringEq]; simp only [Machine.decode, pending, rows, size]
    rw [machine]
    refine ⟨spare, next, done ++ r.ready.flatten.take (n * size), gone, earlier, expected', ?_⟩
    refine ⟨steps g.run moves, later.trans g.arrived, ?_, ?_, ?_, above, ?_, ?_, ?_, ?_, storage, ?_, g.single, ?_⟩
    · change m.ring.y + n ≤ lines w h m.pass; omega
    · change next.jobs = todo m.pass (m.ring.y + n) (_ - (m.ring.y + n)) ++ _
      rw [jobs, Nat.sub_sub]
    · change m.left - n * size = (_ - (m.ring.y + n)) * size
      rw [g.left, ← Nat.sub_mul, Nat.sub_sub]
    · have := g.kept; simp only [List.length_append]; omega
    · change m.window.consume (n * size) = _
      rw [ready, g.window]
      have step := Window.advance done (r.ready.flatten.take (n * size)) (r.ready.flatten.drop (n * size)) g.kept
      rwa [List.take_append_drop, taken] at step
    · rw [above] at last; exact last
    · change next.sent = earlier ++ (List.range (m.ring.y + n)).map _
      rw [sent, g.sent, numbered_eq, count, List.range_add, List.map_append, List.map_map, List.append_assoc]
      congr 1
      congr 1
      · apply List.map_congr_left
        intro i hi
        simp [expected', List.mem_range.mp hi]
      · apply List.map_congr_left
        intro i _
        have : ¬m.ring.y + i < m.ring.y := by omega
        simp [expected', rows, this]
    · intro _
      have positive : 0 < n := by rcases fits.2.1 with h | h <;> omega
      change expected' (m.ring.y + n - 1) = rows.getLastD m.above
      have : ¬m.ring.y + n - 1 < m.ring.y := by omega
      simp only [expected', this, ite_false, show m.ring.y + n - 1 - m.ring.y = n - 1 by omega]
      exact last_of rows n count positive m.above
    · change m.out = earlier ++ (List.range m.ring.sent).map fun i => ((m.pass, i), expected' i)
      rw [g.out]
      have sent := g.storage.sent
      congr 1
      apply List.map_congr_left
      intro i hi
      have : i < m.ring.y := by have := List.mem_range.mp hi; omega
      simp [expected', this]
  | @copy parts m _ ring there due same ih =>
    obtain ⟨spare, r, done, gone, earlier, expected, g⟩ := ih
    have pending : m.pending = r.ready.flatten := by rw [Machine.pending, g.window]; exact Window.available ..
    rw [pending] at there
    have holds : Ring.Holds expected m.ring := by have h := g.storage; simpa [Storage, ring] using h
    have after : 0 < m.ring.y := same.1
    let size := stride w bits m.pass
    have some : 1 ≤ lines w h m.pass - m.ring.y := by
      rw [g.left] at due
      exact Nat.le_of_mul_le_mul_right (by simpa using due) (stride_pos w bits m.pass)
    have jobs := g.jobs
    obtain ⟨k, more⟩ : ∃ k, lines w h m.pass - m.ring.y = k + 1 := ⟨_, (Nat.sub_add_cancel some).symm⟩
    rw [more, show todo m.pass m.ring.y (k + 1) = (m.pass, m.ring.y) :: todo m.pass (m.ring.y + 1) k by
      simp [todo, List.range'_succ], List.cons_append] at jobs
    obtain ⟨rest, move, flat⟩ := one (w := w) (bits := bits) jobs there
    generalize nextEq : Reader.mk _ _ rest _ _ = next at move
    have equal := repeated g.kept g.window g.above g.last there same
    let bytes := r.ready.flatten.take size
    have taken : bytes.length = size := by simp only [bytes, List.length_take]; exact Nat.min_eq_left there
    let expected' := fun i => if i < m.ring.y then expected i else m.above
    have old : ∀ i, i < m.ring.y → expected i = expected' i := fun i hi => by simp [expected', hi]
    have holds' : Ring.Holds expected' m.ring := by
      have h := g.storage.change old; simpa [Storage, ring] using h
    refine ⟨spare, next, done ++ bytes, gone, earlier, expected', ?_⟩
    subst nextEq
    refine ⟨.step g.run move, g.arrived, ?_, ?_, ?_, equal, ?_, ?_, ?_, ?_, ?_, ?_, g.single, ?_⟩
    · change m.ring.y + 1 ≤ lines w h m.pass; omega
    · change _ = todo m.pass (m.ring.y + 1) (lines w h m.pass - (m.ring.y + 1)) ++ _
      rw [show lines w h m.pass - (m.ring.y + 1) = k by omega]
      rfl
    · change m.left - size = (lines w h m.pass - (m.ring.y + 1)) * size
      rw [g.left, ← Nat.sub_sub, more, Nat.add_sub_cancel, Nat.succ_mul, Nat.add_sub_cancel]
    · have := g.kept; simp only [List.length_append]; omega
    · change m.window.consume size = Window.view (done ++ bytes) rest.flatten gone
      rw [flat, g.window]
      have step := Window.advance done bytes (r.ready.flatten.drop size) g.kept
      rwa [List.take_append_drop, taken] at step
    · intro _
      exact ⟨done, bytes, r.above, rfl, taken, equal.symm⟩
    · change r.sent ++ [_] = earlier ++ (List.range (m.ring.y + 1)).map fun i => ((m.pass, i), expected' i)
      rw [equal, g.sent, List.range_succ, List.map_append, List.append_assoc]
      congr 1
      congr 1
      · apply List.map_congr_left
        intro i hi
        rw [old i (List.mem_range.mp hi)]
      · simp [expected']
    · have here : expected' m.ring.y = expected' (m.ring.y - 1) := by
        have : m.ring.y - 1 < m.ring.y := by omega
        rw [← old _ this, g.prior after]; simp [expected']
      have := Ring.copied holds' after here
      change Storage plain expected' m.ring.copy
      simpa [Storage, ring] using this
    · intro _
      change expected' (m.ring.y + 1 - 1) = m.above
      simp [expected']
    · change m.out = earlier ++ (List.range m.ring.sent).map fun i => ((m.pass, i), expected' i)
      rw [g.out]
      have sent := g.storage.sent
      congr 1
      apply List.map_congr_left
      intro i hi
      rw [old i (by have := List.mem_range.mp hi; omega)]
  | @take parts m _ ring ih =>
    obtain ⟨spare, r, done, gone, earlier, expected, g⟩ := ih
    have holds : Ring.Holds expected m.ring := by have h := g.storage; simpa [Storage, ring] using h
    refine ⟨spare, r, done, gone, earlier, expected, ?_⟩
    exact { g with
      storage := by simpa [Storage, ring] using show Ring.Holds expected m.take.ring from (Ring.drained holds).1
      prior := g.prior
      out := by
        change m.out ++ _ = earlier ++ (List.range m.ring.y).map _
        rw [g.out, holds.count, Nat.add_assoc, List.range_add (n := m.ring.sent), List.map_append, List.map_map,
          List.append_assoc]
        congr 2
        apply List.map_congr_left
        intro i hi
        simp only [Function.comp]
        rw [Ring.supplied holds i (List.mem_range.mp hi)]
        rfl }
  | @next parts m p later skipped _ ring over empty order none some ih =>
    obtain ⟨spare, r, done, gone, earlier, expected, g⟩ := ih
    have holds : Ring.Holds expected m.ring := by have h := g.storage; simpa [Storage, ring] using h
    have complete : lines w h m.pass - m.ring.y = 0 := by
      have h := g.left
      rw [over] at h
      exact (Nat.mul_eq_zero.mp h.symm).resolve_right (Nat.ne_of_gt (stride_pos w bits m.pass))
    have all : m.ring.sent = m.ring.y := by have := holds.count; omega
    refine ⟨spare, r, done, gone, m.out, fun _ => .empty, ?_⟩
    refine ⟨g.run, g.arrived, Nat.zero_le _, ?_, ?_, g.above, g.kept, g.window, fun h => absurd h (Nat.lt_irrefl _),
      ?_, ?_, fun h => absurd h (Nat.lt_irrefl _), fun h => by simp [ring] at h, ?_⟩
    · change r.jobs = todo p 0 (lines w h p - 0) ++ schedule w h later
      rw [g.jobs, complete, order, no_rows none]
      simp [todo, schedule]
    · simp [Machine.next, Ring.start]
    · change r.sent = m.out ++ _
      rw [g.sent, g.out, all]; simp [Machine.next, Ring.start]
    · have := Ring.initial (expected := fun _ => (.empty : File)) m.ring.slot holds.bound
      change Storage plain _ (Ring.start m.ring.slot m.ring.newest)
      simpa [Storage, ring] using this
    · simp [Machine.next, Ring.start]

/-! ## What follows for a file -/

/-- If the stream has the bytes for all rows, those that are missing in the
    window have not arrived yet. So a reader that has got everything never
    waits for a row, or for the second one of a pair (PNG_AWAIT). -/
theorem never_waits (run : Run w h bits plain direct ps parts m)
    (enough : used w h bits ps ≤ parts.flatten.length) : m.left ≤ m.pending.length := by
  obtain ⟨spare, r, done, gone, earlier, expected, g⟩ := good run
  have pending : m.pending = r.ready.flatten := by rw [Machine.pending, g.window]; exact Window.available ..
  obtain ⟨_, before, _, _, size, joined, _⟩ := Window.tracked g.run
  have count := Window.conserved g.run
  change _ + _ = 0 + Window.remaining w bits (schedule w h ps) at count
  have here : m.left ≤ Window.remaining w bits r.jobs := by
    rw [g.jobs, g.left, Window.remaining, List.map_append, List.sum_append]
    have cost (n j : Nat) : ((todo m.pass j n).map fun t => stride w bits t.1).sum = n * stride w bits m.pass := by
      simp only [todo, List.map_map]
      rw [show ((fun t : Task => stride w bits t.1) ∘ fun i => (m.pass, i)) = fun _ => stride w bits m.pass from rfl,
        List.map_const', List.sum_replicate_nat, List.length_range']
    rw [cost]; omega
  rw [Window.scheduled] at count
  have total := congrArg List.length joined
  rw [g.arrived] at total
  simp only [List.length_append, List.flatten_nil, List.length_nil] at total
  rw [pending]; omega

theorem all_rows (run : Run w h bits plain direct ps parts m) (done : m.finished w h bits plain) :
    ∃ spare r, Reader.Run w bits (Reader.start (schedule w h ps) spare parts) r ∧ r.jobs = [] ∧ r.sent = m.result plain := by
  obtain ⟨spare, r, _, _, earlier, expected, g⟩ := good run
  obtain ⟨over, none, empty⟩ := done
  have complete : lines w h m.pass - m.ring.y = 0 := by
    rw [g.left] at over
    exact Nat.lt_one_iff.mp (Nat.lt_of_mul_lt_mul_right (by simpa using over : _ * stride w bits m.pass < 1 * stride w bits m.pass))
  refine ⟨spare, r, g.run, ?_, ?_⟩
  · have rest := no_rows none []
    rw [List.append_nil] at rest
    rw [g.jobs, complete, rest]; rfl
  · rw [g.sent, result]
    cases plain with
    | true =>
      have storage := g.storage
      simp only [Storage, ite_true] at storage
      rw [g.single rfl, List.nil_append]
      simp only [ite_true]
      apply List.map_congr_left
      intro i hi
      rw [storage.2 i (List.mem_range.mp hi)]
    | false =>
      have holds : Ring.Holds expected m.ring := by simpa [Storage] using g.storage
      have zero := empty rfl
      have all : m.ring.sent = m.ring.y := by have := holds.count; omega
      simp only [Bool.false_eq_true, ite_false]
      rw [g.out, all]

/-- For every valid PNG image, in whatever pieces its data arrives and in
    whatever order the steps are taken: once the reader has finished, exactly
    one row that it has delivered has each pixel, and the pixels are those
    of the definition. -/
theorem complete {l : Look} {w h : Nat} {compressed data : File} {stop : Nat} {image : Image} (resizing : Bool)
    (inflated : inflate compressed 0 = .ok (data, stop)) (before : parts.flatten <+: data.data.toList)
    (ok : l.image w h compressed = .ok image)
    (run : Run w h (l.header.type.samples * l.header.depth) plain direct (passes l.header.interlaced) parts m)
    (done : m.finished w h (l.header.type.samples * l.header.depth) plain) :
    let s : Layout := ⟨w, h, l.header.interlaced, resizing⟩
    (∀ x y, x < w → y < h → ((m.result plain).filter (writesAt s x y)).length = 1) ∧
      display s l (m.result plain) = image := by
  obtain ⟨_, r, reads, jobs, sent⟩ := all_rows run done
  rw [← sent]
  exact delivered resizing inflated before ok reads jobs

/-- info: 'Kotsubu.Spec.Png.Places.Machine.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms complete
/-- info: 'Kotsubu.Spec.Png.Places.Machine.never_waits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms never_waits

end Machine
end Kotsubu.Spec.Png.Places
