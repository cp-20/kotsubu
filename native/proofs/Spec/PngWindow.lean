import Spec.PngStream

/-! # The sliding window between inflate and the PNG row reader

The processed bytes are for the proof. Only a suffix of them and all
pending data remain in memory. Neither a slide nor a pass change inserts
a gap between the history and the bytes still to be used. -/

namespace Kotsubu.Spec.Png.Places

structure Window where
  data : List UInt8
  row : Nat

namespace Window

abbrev Bytes := List UInt8

def view (done pending : Bytes) (gone : Nat) : Window :=
  ⟨done.drop gone ++ pending, done.length - gone⟩

def feed (b : Window) (part : Bytes) : Window := { b with data := b.data ++ part }

def consume (b : Window) (n : Nat) : Window := { b with row := b.row + n }

def slide (b : Window) (n : Nat) : Window := ⟨b.data.drop n, b.row - n⟩

def skip (b : Window) : Nat := min (b.data.length - 32768) b.row

theorem input (done pending part : Bytes) (gone : Nat) :
    (view done pending gone).feed part = view done (pending ++ part) gone := by
  simp [view, feed, List.append_assoc]

theorem available (done pending : Bytes) (gone : Nat) :
    let b := view done pending gone
    b.data.drop b.row = pending := by
  simp only [view]
  rw [← List.length_drop, List.drop_left]

theorem advance (done payload rest : Bytes) {gone : Nat} (before : gone ≤ done.length) :
    (view done (payload ++ rest) gone).consume payload.length = view (done ++ payload) rest gone := by
  simp only [view, consume, List.drop_append_of_le_length before, List.length_append,
    List.append_assoc, mk.injEq, true_and]
  omega

theorem move (done pending : Bytes) (gone n : Nat) (ok : n ≤ (view done pending gone).row) :
    (view done pending gone).slide n = view done pending (gone + n) := by
  have h : n ≤ (done.drop gone).length := by simpa [view] using ok
  simp only [slide, view, List.drop_append_of_le_length h, List.drop_drop, Nat.sub_sub]

/-- The last 32768 bytes (or everything, if less) and all the bytes of
    the pending row stay. Their offsets relative to the row do not change. -/
theorem history (done pending : Bytes) (gone : Nat) :
    let b := view done pending gone
    b.slide b.skip = view done pending (gone + b.skip) ∧
      (b.slide b.skip).data.length ≥ min 32768 b.data.length ∧
      (b.slide b.skip).data.length ≥ pending.length := by
  dsimp only
  refine ⟨move done pending gone _ (Nat.min_le_right _ _), ?_⟩
  simp only [slide, skip, view, List.length_drop, List.length_append]
  omega

/-- Even after a slide, the bytes compared by repeats with a None or
    Sub row are the actual previous filter and payload. If any of them
    have been discarded, the comparison is disabled. -/
theorem preceding (done frame pending : Bytes) (gone : Nat)
    (kept : frame.length ≤ (view (done ++ frame) pending gone).row) (nonempty : 0 < frame.length) :
    let b := view (done ++ frame) pending gone
    (b.data.drop (b.row - frame.length)).take frame.length = frame := by
  simp only [view, List.length_append] at kept ⊢
  have h : gone ≤ done.length := by omega
  rw [List.drop_append_of_le_length h, List.append_assoc,
    show done.length + frame.length - gone - frame.length = (done.drop gone).length by
      rw [List.length_drop]; omega, List.drop_left, List.take_left]

/-- Count one filter and the payload for each restoration, including
    those that turn out to be copies. -/
def through (w bits : Nat) (sent : Produced) :=
  (sent.map fun row => stride w bits row.1.1).sum

/-- The bytes on the two sides of the row cursor and those which have
    yet to arrive are three consecutive pieces of the same stream. -/
def Tracks (w bits : Nat) (parts : Parts) (r : Reader) (b : Window) :=
  ∃ done gone, gone ≤ done.length ∧ done.length = through w bits r.sent ∧
    done ++ r.ready.flatten ++ r.later.flatten = parts.flatten ∧ b = view done r.ready.flatten gone

variable {w bits : Nat} {parts : Parts} {r next : Reader} {b : Window}

theorem initial (jobs : List Task) (spare : File) :
    Tracks w bits parts (Reader.start jobs spare parts) ⟨[], 0⟩ :=
  ⟨[], 0, Nat.le_refl _, rfl, rfl, rfl⟩

theorem shifted (ok : Tracks w bits parts r b) :
    Tracks w bits parts r (b.slide b.skip) := by
  obtain ⟨done, gone, le, size, stream, rfl⟩ := ok
  have bound : (view done r.ready.flatten gone).skip ≤ done.length - gone := Nat.min_le_right _ _
  exact ⟨done, _, by omega, size, stream, (history done r.ready.flatten gone).1⟩

theorem pending (ok : Tracks w bits parts r b) :
    b.data.drop b.row = r.ready.flatten ∧
      r.ready.flatten ++ r.later.flatten = parts.flatten.drop (through w bits r.sent) := by
  obtain ⟨done, gone, _, size, stream, rfl⟩ := ok
  exact ⟨available .., by rw [← size, ← stream, List.append_assoc, List.drop_left]⟩

/-- Receiving a part appends only that part. Restoring a row advances
    the cursor by exactly its stride. -/
def update (w bits : Nat) (r next : Reader) (b : Window) : Window :=
  if r.later.length = next.later.length then b.consume (through w bits next.sent - through w bits r.sent)
  else b.feed (r.later.headD [])

theorem updated (ok : Tracks w bits parts r b) (move : Reader.Move w bits r next) :
    Tracks w bits parts next (update w bits r next b) := by
  obtain ⟨done, gone, le, size, stream, rfl⟩ := ok
  cases move with
  | @receive jobs saved ready part later sent =>
    refine ⟨done, gone, le, size, ?_, ?_⟩
    · simpa [List.append_assoc] using stream
    · simp [update, input]
  | @row p j jobs saved ready later sent filter bytes rest got full =>
    let frame := filter :: bytes
    have n : frame.length = stride w bits p := full
    have split : ready.flatten = frame ++ rest.flatten := by
      have h := pull_flat (stride w bits p) ready
      rw [got] at h
      change frame = ready.flatten.take _ ∧ rest.flatten = ready.flatten.drop _ at h
      rw [h.1, h.2, List.take_append_drop]
    refine ⟨done ++ frame, gone, by simp; omega, ?_, ?_, ?_⟩
    · simp [through, n, size]
    · simp only [split] at stream
      simpa [List.append_assoc] using stream
    · simp only [update, ite_true, through, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_sub_cancel_left]
      rw [split, ← n, advance done frame rest.flatten le]

theorem tracked {jobs : List Task} {spare : File}
    (run : Reader.Run w bits (Reader.start jobs spare parts) r) :
    ∃ b, Tracks w bits parts r b := by
  induction run with
  | start => exact ⟨_, initial jobs spare⟩
  | step _ move ih =>
    obtain ⟨_, ok⟩ := ih
    exact ⟨_, updated ok move⟩

def remaining (w bits : Nat) (jobs : List Task) := (jobs.map fun t => stride w bits t.1).sum

theorem scheduled (w h bits : Nat) (ps : List Pass) :
    remaining w bits (schedule w h ps) = used w h bits ps := by
  have cost (p : Pass) (n j : Nat) : remaining w bits (todo p j n) = n * stride w bits p := by
    induction n generalizing j with
    | zero => simp [todo, remaining]
    | succ n ih =>
      rw [show todo p j (n + 1) = (p,j) :: todo p (j + 1) n by simp [todo, List.range'_succ]]
      change stride w bits p + remaining w bits (todo p (j + 1) n) = _
      rw [ih, Nat.succ_mul, Nat.add_comm]
  induction ps with
  | nil => simp [remaining, schedule, used]
  | cons p ps ih =>
    rw [used_cons, ← ih, ← cost p (lines w h p) 0]
    simp [remaining, schedule]

theorem conserved {first : Reader} (run : Reader.Run w bits first r) :
    through w bits r.sent + remaining w bits r.jobs =
      through w bits first.sent + remaining w bits first.jobs := by
  induction run with
  | start => rfl
  | step _ move ih =>
    rw [← ih]
    cases move <;> simp [remaining, through, Nat.add_assoc]

/-- A completed run itself witnesses that the received prefix was long
    enough. In particular, inflate is not required to produce a suffix
    that the specification ignores. -/
theorem completed {data : File} {h : Nat} {interlaced : Bool} {found : Record} {spare : File}
    (before : parts.flatten <+: data.data.toList)
    (ok : allRows data w h bits (passes interlaced) 0 = .ok found)
    (run : Reader.Run w bits (Reader.start (schedule w h (passes interlaced)) spare parts) r)
    (finished : r.jobs = []) :
    used w h bits (passes interlaced) ≤ parts.flatten.length ∧ r.sent = actual found ∧
      (r.ready ++ r.later).flatten = parts.flatten.drop (used w h bits (passes interlaced)) := by
  obtain ⟨_, done, _, _, size, joined, _⟩ := tracked run
  have count := conserved run
  rw [finished] at count
  change through w bits r.sent + 0 = 0 + remaining w bits (schedule w h (passes interlaced)) at count
  rw [Nat.add_zero, Nat.zero_add, scheduled] at count
  have length : used w h bits (passes interlaced) ≤ parts.flatten.length := by
    rw [← joined, ← count, ← size, List.length_append, List.length_append]
    omega
  exact ⟨length, (Reader.incremental before length ok spare run).2.2 finished⟩

/-- info: 'Kotsubu.Spec.Png.Places.Window.history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms history
/-- info: 'Kotsubu.Spec.Png.Places.Window.updated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms updated
/-- info: 'Kotsubu.Spec.Png.Places.Window.completed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms completed

end Window
end Kotsubu.Spec.Png.Places
