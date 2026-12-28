import Spec.PngRunsSteps

/-! # The calls of the decompressor in a run

A call keeps what is true about the rows, and the bytes of all calls are the first ones of the data. While a row waits
for bytes, there is always a call that can be made, and it gives some of them or uses up the chunk. -/

namespace Kotsubu.Spec.Png.Runs

open Places Followed Same ReadFacts

/- ---- What the decompressor has ---- -/

/-- The next step needs bytes that aren't there yet. Steps in front of that can give nothing. Or the data has more bytes. -/
def Short (cs : List Chunk) (n : Now) : Prop := n.got.size < (join cs "IDAT").size ∨ ∃ back, let t := Streams.steps n.got back n.stream
  t.to = n.stream.to ∧ t.status = .running ∧ (Streams.step n.got t).status = .short

/-- While rows are missing: the decompressor waits for bytes, and has all of those that the reader has gone through, or it is in
    the middle of the data of this chunk. -/
def Fed (f : File) (cs : List Chunk) (done : List Chunk) (c : Chunk) (n : Now) : Prop :=
  n.waits = true ∧ n.fed ≤ c.data.size ∧ (c.type ≠ "IDAT" → n.fed = 0) ∧ n.got = join done "IDAT" ++ f.extract (n.at' + 8) (n.at' + 8 + n.fed) ∧ Short cs n ∨
    n.waits = false ∧ c.type = "IDAT" ∧ n.fed < c.data.size ∧ n.got = join done "IDAT" ++ c.data

/-- Everything that is true between two steps behind the start of the image data -/
structure Going (f : File) (cs : List Chunk) (p : Plan) (n : Now) (m : Machine) (parts : Parts) : Prop where
  core : Core p n m parts
  calls : Streams.Calls n.got n.stream parts
  inside : ∃ rest, n.got ++ rest = join cs "IDAT"
  place : ∃ done c more, Place f cs n.at' done (c :: more) ∧ Joined (c :: more) ∧ (n.done p none = false → Fed f cs done c n)

variable {p : Plan} {n n' : Now} {m : Machine} {parts : Parts} {f : File} {cs : List Chunk}

theorem Core.length (c : Core p n m parts) : parts.flatten.length = n.numbers.gone + n.numbers.out := by
  have agree := c.agree
  have gone := agree.gone
  have : m.window.data.length = parts.flatten.length - n.numbers.gone := by rw [agree.data, List.length_drop]
  rw [agree.out]; omega

/-- The rest of the state doesn't matter for the rows. -/
theorem Core.other (c : Core p n m parts) (at' fed : Nat) (got : File) (waits : Bool) (stream : Streams.State) :
    Core p { n with at', fed, got, waits, stream } m parts := by
  cases n; exact ⟨c.stage, c.run, c.agree, c.few, c.window, c.above, c.slots, c.same, c.taken⟩

/-- Other bytes in the window, and the rows as before -/
theorem Core.moved (c : Core p n m parts) {m' : Machine} {parts' : Parts} {window : List UInt8} {numbers : PngSteps}
    (run : Machine.Run p.info.w p.info.h p.bits (!p.ring) p.direct (passes p.info.interlaced) parts' m') (agree : Agree p.info.w p.info.h p.bits p.info.interlaced parts' numbers m')
    (few : parts'.flatten.length ≤ 2 ^ 30 + 305) (data : window = m'.window.data)
    (keeps : m'.pass = m.pass ∧ m'.left = m.left ∧ m'.above = m.above ∧ m'.ring = m.ring ∧ m'.out = m.out) (number : numbers.pass = n.numbers.pass) :
    Core p { n with window, numbers } m' parts' := by
  obtain ⟨pass, left, above, ring, out⟩ := keeps
  have stage := c.stage; have above' := c.above; have slots := c.slots; have same := c.same
  have taken := c.taken.same out pass (by rw [ring])
  cases n
  exact ⟨stage, run, agree, few, data, by rw [ring, above]; exact above', by rw [ring, pass]; exact slots, by rw [left, ring, pass, number]; exact same, taken⟩

theorem one_of (a b : Nat) : a ≤ min a b ∨ b ≤ min a b := by omega

theorem slide_window (window : Window) (k : Nat) : (window.slide k).data = window.data.drop k := rfl

theorem slide_data : ∀ m : Machine, (m.slide.pass = m.pass ∧ m.slide.left = m.left ∧ m.slide.above = m.above ∧ m.slide.ring = m.ring ∧ m.slide.out = m.out) ∧
    m.slide.window = m.window.slide m.window.skip
  | ⟨pass, _, left, window, above, ring, out⟩ => ⟨⟨(rfl : pass = pass), (rfl : left = left), (rfl : above = above), (rfl : ring = ring), (rfl : out = out)⟩, (rfl : window.slide window.skip = window.slide window.skip)⟩

theorem receive_data {part : List UInt8} : ∀ m : Machine, ((m.receive part).pass = m.pass ∧ (m.receive part).left = m.left ∧ (m.receive part).above = m.above ∧
    (m.receive part).ring = m.ring ∧ (m.receive part).out = m.out) ∧ (m.receive part).window.data = m.window.data ++ part
  | ⟨pass, _, left, ⟨data, _⟩, above, ring, out⟩ =>
    ⟨⟨(rfl : pass = pass), (rfl : left = left), (rfl : above = above), (rfl : ring = ring), (rfl : out = out)⟩, (rfl : data ++ part = data ++ part)⟩

theorem receive_numbers {a : Followed.Any} {s : State} {k : Nat} : ∀ now : PngSteps, (pngSaysReceive a s now k).pass = now.pass ∧ (pngSaysReceive a s now k).left = now.left ∧
    (pngSaysReceive a s now k).row = now.row ∧ (pngSaysReceive a s now k).gone = now.gone
  | ⟨pass, left, _, row, _, gone, _, _, _, _⟩ => ⟨(rfl : pass = pass), (rfl : left = left), (rfl : row = row), (rfl : gone = gone)⟩

/- ---- Room for more ---- -/

/-- keep_history(), if the window is full -/
def slid (n : Now) (p : Plan) : Now :=
  let numbers := if p.size ≤ n.numbers.out then pngSaysSlide default default n.numbers else n.numbers
  { n with numbers, window := n.window.drop (numbers.gone - n.numbers.gone) }

theorem Core.slid (c : Core p n m parts) : ∃ m', Core p (Runs.slid n p) m' parts ∧ m'.left = m.left ∧ m'.ring = m.ring ∧
    (Runs.slid n p).numbers.left = n.numbers.left ∧ (Runs.slid n p).numbers.pass = n.numbers.pass ∧
    (Runs.slid n p).numbers.gone + (Runs.slid n p).numbers.out = n.numbers.gone + n.numbers.out ∧
    (Runs.slid n p).numbers.row ≤ (Runs.slid n p).numbers.out ∧
    (Runs.slid n p).numbers.out - (Runs.slid n p).numbers.row = n.numbers.out - n.numbers.row ∧
    ((Runs.slid n p).numbers.out < p.size ∨ (Runs.slid n p).numbers.out ≤ max 32768 (n.numbers.out - n.numbers.row)) := by
  have agree := c.agree
  have few := c.few
  have inside := agree.inside; have row := agree.row; have out := agree.out; have gone := agree.gone
  have size : m.window.data.length = parts.flatten.length - n.numbers.gone := by rw [agree.data, List.length_drop]
  by_cases full : p.size ≤ n.numbers.out
  · unfold Runs.slid
    simp only [ite_eq_left full]
    have run := c.run.slide
    have agree' := agree.slide (any := default) (s := default) (by omega)
    have slides := slides (any := default) (s := default) agree (by omega)
    have bound : m.window.skip ≤ m.window.row := Nat.min_le_right _ _
    have most : m.window.skip ≤ m.window.data.length - 32768 := Nat.min_le_left _ _
    have least : m.window.data.length - 32768 ≤ m.window.skip ∨ m.window.row ≤ m.window.skip := one_of _ _
    obtain ⟨keeps, data'⟩ := slide_data m
    -- What it skips is only a number here.
    obtain ⟨k, skips⟩ : ∃ k, m.window.skip = k := ⟨_, rfl⟩
    rw [skips] at slides bound most least data'
    refine ⟨_, c.moved run agree' c.few ?_ keeps ?_, keeps.2.1, keeps.2.2.2.1, ?_⟩
    · rw [slides, c.window, data', slide_window]
      dsimp only
      rw [Nat.add_sub_cancel_left]
    · simp only [slides]
    · rw [slides]
      dsimp only
      omega
  · have same : Runs.slid n p = n := by unfold Runs.slid; simp only [ite_eq_right full, Nat.sub_self, List.drop_zero]
    rw [same]
    exact ⟨m, c, rfl, rfl, rfl, rfl, rfl, by omega, rfl, .inl (by omega)⟩

/- ---- What a call gives ---- -/

theorem Core.received (pl : Planned p) (c : Core p n m parts) (calls : Streams.Calls n.got n.stream parts) (more : File) {s : Streams.State}
    (goes : Streams.Goes (n.got ++ more) n.stream s) (most : n.numbers.out + (s.to - n.stream.to) ≤ n.numbers.row + n.numbers.left + 305) :
    ∃ m' part, Core p { n with
        window := (List.range' n.stream.to (s.to - n.stream.to)).foldl (Streams.append n.numbers.gone s.source) n.window
        numbers := pngSaysReceive default default n.numbers (s.to - n.stream.to) } m' (parts ++ [part]) ∧
      Streams.Calls (n.got ++ more) s (parts ++ [part]) ∧ m'.left = m.left ∧ n.stream.to ≤ s.to ∧ n.numbers.out + (s.to - n.stream.to) < 2 ^ 32 := by
  have agree := c.agree
  obtain ⟨sum, _, _, inside, all⟩ := agree.bounds pl.wide pl.high pl.kind.small
  have few := c.few
  have start := calls.length
  obtain ⟨k, is⟩ := goes.whole .empty
  have further : n.stream.to ≤ s.to := by rw [is]; exact (Streams.steps_extend _ _ _).1
  have near : Streams.Near n.stream s := by rw [is]; exact Streams.steps_near _ _ _
  obtain ⟨g, le, data, kept⟩ := Machine.history c.run
  have size : m.window.data.length = parts.flatten.length - n.numbers.gone := by rw [agree.data, List.length_drop]
  have size' := congrArg List.length data
  rw [List.length_drop] at size'
  obtain ⟨part, folded, count, wrote⟩ := Streams.written (window := n.window) (gone := n.numbers.gone) (by rw [c.window]; omega)
    (by rw [c.window]; exact kept.imp (fun h => by omega) id) near
  rw [folded]
  have agree' := agree.receive (any := default) (s := default) part (by omega)
  rw [count] at agree'
  refine ⟨_, part, c.moved (c.run.receive part) agree' ?_ ?_ (receive_data m).1 (receive_numbers _).1,
    .call more n.numbers.gone part calls (by omega) goes (by omega) ?_, (receive_data m).1.2.1, further, by omega⟩
  · simp only [List.flatten_append, List.length_append, List.flatten_cons, List.flatten_nil, List.append_nil]; omega
  · rw [c.window, (receive_data m).2]
  · rw [← agree.data, ← c.window]; exact wrote

/- ---- The call ---- -/

theorem call_is (goes : Nat) (back : Option Nat) : call f none n p goes back =
    let size := min (lengthAt f n.at') (f.size - (n.at' + 8))
    if ¬(n.numbers.stride ≤ n.numbers.left ∧ n.awaits p ∧ typeAt f n.at' "IDAT" ∧ n.fed < size) then none
    else
      let m := slid n p
      let got := if n.waits then n.got ++ f.extract (n.at' + 8 + n.fed) (n.at' + 8 + size) else n.got
      let s := Streams.steps got goes n.stream
      let last := m.numbers.row + m.numbers.left
      let stop := min last p.size
      if s.status = .short ∨ stop + 305 < m.numbers.out + (s.to - n.stream.to) then none
      else
        let n' := { m with
          got, stream := s, waits := false
          window := (List.range' n.stream.to (s.to - n.stream.to)).foldl (Streams.append m.numbers.gone s.source) m.window
          numbers := pngSaysReceive default default m.numbers (s.to - n.stream.to) }
        if s.status = .wrong then some (n.over 422)
        else if s.status = .complete then some (if n'.numbers.out < last then n.over 422 else n')
        else match back with
          | none => if n'.numbers.out < stop then none else some n'
          | some back =>
            let t := Streams.steps got back s
            if ¬Runs.more f none n ∧ (t.to ≠ s.to ∨ t.status ≠ .running ∨ (Streams.step got t).status ≠ .short) then none
            else some { n' with waits := true, fed := size } := by
  unfold call slid
  simp only [reduceCtorEq, ite_false]
  rfl

theorem joined_tail {c : Chunk} {more : List Chunk} (j : Joined (c :: more)) : Joined more := by
  unfold Joined at *
  by_cases is : c.type = "IDAT"
  · rw [List.dropWhile_cons_of_pos (by simpa using is)] at j; exact j
  · rw [List.dropWhile_cons_of_neg (by simpa using is)] at j
    exact fun d hd => j d (List.mem_cons_of_mem _ ((List.dropWhile_sublist _).subset hd))

theorem join_two (a b : List Chunk) : join (a ++ b) "IDAT" = join a "IDAT" ++ join b "IDAT" := by
  induction a with
  | nil => simp [join_nil]
  | cons c a ih => rw [List.cons_append, join_cons, join_cons, ih, ByteArray.append_assoc]

/-- What is there of a chunk is all of it. -/
theorem Place.data {done more : List Chunk} {c : Chunk} (place : Place f cs n.at' done (c :: more)) :
    c.data = f.extract (n.at' + 8) (n.at' + 8 + lengthAt f n.at') ∧ c.data.size = lengthAt f n.at' ∧ n.at' + 12 + lengthAt f n.at' ≤ f.size ∧
      min (lengthAt f n.at') (f.size - (n.at' + 8)) = lengthAt f n.at' ∧ ∀ type, (ascii type).length = 4 → (c.type = type ↔ typeAt f n.at' type = true) := by
  obtain ⟨c', more', eq, one, size, fits, _⟩ := place.next
  cases eq
  obtain ⟨data, _, names⟩ := chunk_of one
  exact ⟨data, size, fits, by omega, names⟩

/-- Some rows are missing if one of them waits. -/
theorem not_done (low : n.numbers.stride ≤ n.numbers.left) : n.done p none = false := by
  unfold Now.done
  simp [pngSaysDone]
  intro h; omega

/-- The bytes that a call has, and those that follow in the file -/
theorem Fed.given {done more : List Chunk} {c : Chunk} (place : Place f cs n.at' done (c :: more)) (fed : Fed f cs done c n) (image : c.type = "IDAT")
    (less : n.fed < lengthAt f n.at') :
    (if n.waits then n.got ++ f.extract (n.at' + 8 + n.fed) (n.at' + 8 + lengthAt f n.at') else n.got) = join done "IDAT" ++ c.data ∧
      join done "IDAT" ++ c.data = n.got ++ (if n.waits then f.extract (n.at' + 8 + n.fed) (n.at' + 8 + lengthAt f n.at') else .empty) := by
  obtain ⟨data, _⟩ := Place.data place
  rcases fed with ⟨waits, _, _, got, _⟩ | ⟨waits, _, _, got⟩
  · rw [waits]
    simp only [ite_true]
    rw [got, ByteArray.append_assoc, extract_two f (by omega), data]
    exact ⟨rfl, rfl⟩
  · rw [waits, got]; simp

theorem Going.whole (g : Going f cs p n m parts) {done more : List Chunk} {c : Chunk} (place : Place f cs n.at' done (c :: more)) (image : c.type = "IDAT") :
    (join done "IDAT" ++ c.data) ++ join more "IDAT" = join cs "IDAT" := by
  rw [place.all, join_two, join_cons, ite_eq_left image, ByteArray.append_assoc]

/-- If the next chunk has data, the bytes up to the end of this one aren't all of them. -/
theorem Going.more_bytes (g : Going f cs p n m parts) {done rest : List Chunk} {c : Chunk} (place : Place f cs n.at' done (c :: rest)) (image : c.type = "IDAT")
    (has : more f none n = true) : (join done "IDAT" ++ c.data).size < (join cs "IDAT").size := by
  rw [← g.whole place image]
  simp only [ByteArray.size_append]
  suffices 0 < (join rest "IDAT").size by omega
  obtain ⟨_, _, eq, _, _, _, follows⟩ := place.next
  cases eq
  unfold more at has
  simp only [reduceCtorEq, decide_false, Bool.or_false, Bool.and_eq_true, decide_eq_true_eq] at has
  obtain ⟨⟨next, _⟩, some'⟩ := has
  rcases follows with ⟨last', _⟩ | ⟨_, behind'⟩
  · rw [image] at last'; exact absurd last' (by decide)
  obtain ⟨c', more', rfl, _⟩ := behind'.next
  obtain ⟨_, size, _, _, names⟩ := Place.data (n := { n with at' := n.at' + 12 + lengthAt f n.at' }) behind'
  rw [join_cons, ite_eq_left ((names "IDAT" rfl).mpr next), ByteArray.size_append, size]
  dsimp only
  omega

/-- What a call can come to: nothing is refused, and there are more bytes, or the chunk is used up. -/
theorem Going.called (pl : Planned p) (g : Going f cs p n m parts) {data : File} {stop : Nat} (ok : unchecked (join cs "IDAT") 0 = .ok (data, stop))
    (enough : ∀ {m' : Machine} {parts' : Parts} {got : File} {s : Streams.State}, Machine.Run p.info.w p.info.h p.bits (!p.ring) p.direct (passes p.info.interlaced) parts' m' →
      Streams.Calls got s parts' → (∃ rest, got ++ rest = join cs "IDAT") → s.status = .complete → m'.left ≤ m'.pending.length)
    {goes : Nat} {back : Option Nat} (called : call f none n p goes back = some n') :
    ∃ m' parts', Going f cs p n' m' parts' ∧ n'.at' = n.at' ∧ n'.numbers.pass = n.numbers.pass ∧ n'.numbers.left = n.numbers.left ∧
      (n'.fed = n.fed ∧ (min ((slid n p).numbers.row + (slid n p).numbers.left) p.size ≤ (n'.numbers.gone + n'.numbers.out) - (slid n p).numbers.gone ∨
          (slid n p).numbers.row + (slid n p).numbers.left ≤ (n'.numbers.gone + n'.numbers.out) - (slid n p).numbers.gone) ∨
        n.fed < n'.fed ∧ n'.fed ≤ f.size ∧ n.numbers.gone + n.numbers.out ≤ n'.numbers.gone + n'.numbers.out) := by
  rw [call_is] at called
  dsimp only at called
  split at called
  · cases called
  next cond =>
  have cond := Classical.not_not.mp cond
  obtain ⟨low, awaits, image, less⟩ := cond
  obtain ⟨done, c, more, place, joined, fed⟩ := g.place
  have fed := fed (not_done low)
  obtain ⟨data', size, fits, all, names⟩ := Place.data place
  have image' := (names "IDAT" rfl).mpr image
  rw [all] at less called
  obtain ⟨given, split'⟩ := Fed.given place fed image' less
  rw [given] at called
  have whole := g.whole place image'
  split at called
  · cases called
  next fine =>
  have fine := not_or.mp fine
  obtain ⟨possible, room⟩ := fine
  obtain ⟨m₁, core₁, left₁, ring₁, leftN, passN, sum, rowIn, there, _⟩ := g.core.slid
  have running : n.stream.status ≠ .short := by
    obtain ⟨rest, eq⟩ := g.inside
    obtain ⟨_, status⟩ := Streams.calls_statement n.got rest n.stream parts data _ (by rw [eq]; exact ok) g.calls
    rcases status with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  have went := Streams.goes_steps running possible
  have room' := room
  rw [split'] at went room'
  obtain ⟨m₂, part, core₂, calls₂, left₂, further, small⟩ := core₁.received pl g.calls _ went (by
    have : (slid n p).stream = n.stream := rfl
    rw [this]; omega)
  rw [show (slid n p).got = n.got from rfl] at calls₂
  rw [← split'] at calls₂ core₂ small
  have status := (Streams.calls_statement _ (join more "IDAT") _ _ data _ (by rw [whole]; exact ok) calls₂).2
  have outs : (pngSaysReceive default default (slid n p).numbers ((Streams.steps (join done "IDAT" ++ c.data) goes n.stream).to - n.stream.to)).out =
      (slid n p).numbers.out + ((Streams.steps (join done "IDAT" ++ c.data) goes n.stream).to - n.stream.to) := Nat.mod_eq_of_lt small
  obtain ⟨numP, numL, numR, numG⟩ := receive_numbers (a := default) (s := default) (k := (Streams.steps (join done "IDAT" ++ c.data) goes n.stream).to - n.stream.to) (slid n p).numbers
  -- The state behind the call, for any `waits` and `fed`
  have goes' (waits : Bool) (e : Nat) (h : Fed f cs done c { slid n p with
      got := join done "IDAT" ++ c.data, stream := Streams.steps (join done "IDAT" ++ c.data) goes n.stream, waits, fed := e }) :
      Going f cs p { slid n p with
        got := join done "IDAT" ++ c.data, stream := Streams.steps (join done "IDAT" ++ c.data) goes n.stream, waits, fed := e
        window := (List.range' n.stream.to ((Streams.steps (join done "IDAT" ++ c.data) goes n.stream).to - n.stream.to)).foldl
          (Streams.append (slid n p).numbers.gone (Streams.steps (join done "IDAT" ++ c.data) goes n.stream).source) (slid n p).window
        numbers := pngSaysReceive default default (slid n p).numbers ((Streams.steps (join done "IDAT" ++ c.data) goes n.stream).to - n.stream.to) } m₂ (parts ++ [part]) :=
    ⟨core₂.other _ _ _ _ _, calls₂, ⟨_, whole⟩, done, c, more, place, joined, fun _ => h⟩
  have same : Fed f cs done c { slid n p with
      got := join done "IDAT" ++ c.data, stream := Streams.steps (join done "IDAT" ++ c.data) goes n.stream, waits := false, fed := n.fed } :=
    .inr ⟨rfl, image', by dsimp only; omega, rfl⟩
  have wrong : (Streams.steps (join done "IDAT" ++ c.data) goes n.stream).status ≠ .wrong := by
    rcases status with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  rw [ite_eq_right wrong] at called
  split at called
  · next over =>
    have all' := enough core₂.run calls₂ ⟨_, whole⟩ over
    have agree := core₂.agree
    have count : m₂.pending.length = (pngSaysReceive default default (slid n p).numbers ((Streams.steps (join done "IDAT" ++ c.data) goes n.stream).to - n.stream.to)).out - (slid n p).numbers.row := by
      rw [Machine.pending, List.length_drop, ← agree.out, ← agree.row]
      exact congrArg (fun x => (pngSaysReceive default default (slid n p).numbers ((Streams.steps (join done "IDAT" ++ c.data) goes n.stream).to - n.stream.to)).out - x) numR
    have leftM : m₂.left = (slid n p).numbers.left := agree.left.symm.trans numL
    have full : ¬(pngSaysReceive default default (slid n p).numbers ((Streams.steps (join done "IDAT" ++ c.data) goes n.stream).to - n.stream.to)).out < (slid n p).numbers.row + (slid n p).numbers.left := by
      omega
    rw [ite_eq_right full] at called
    cases called
    refine ⟨m₂, _, goes' false n.fed same, rfl, numP.trans passN, numL.trans leftN, .inl ⟨rfl, .inr ?_⟩⟩
    dsimp only
    rw [numG]; omega
  · split at called
    · split at called
      · cases called
      next full =>
      cases called
      refine ⟨m₂, _, goes' false n.fed same, rfl, numP.trans passN, numL.trans leftN, .inl ⟨rfl, .inl ?_⟩⟩
      dsimp only
      rw [numG]; omega
    · next back =>
      split at called
      · cases called
      next short =>
      have short : (join done "IDAT" ++ c.data).size < (join cs "IDAT").size ∨ (Streams.steps (join done "IDAT" ++ c.data) back (Streams.steps (join done "IDAT" ++ c.data) goes n.stream)).to = (Streams.steps (join done "IDAT" ++ c.data) goes n.stream).to ∧
          (Streams.steps (join done "IDAT" ++ c.data) back (Streams.steps (join done "IDAT" ++ c.data) goes n.stream)).status = .running ∧ (Streams.step (join done "IDAT" ++ c.data) (Streams.steps (join done "IDAT" ++ c.data) back (Streams.steps (join done "IDAT" ++ c.data) goes n.stream))).status = .short := by
        by_cases more' : Runs.more f none n = true
        · exact .inl (g.more_bytes place image' more')
        · have short := not_or.mp fun h => short ⟨more', h⟩
          obtain ⟨to, short⟩ := short
          obtain ⟨runs, short⟩ := not_or.mp short
          exact .inr ⟨Classical.not_not.mp to, Classical.not_not.mp runs, Classical.not_not.mp short⟩
      cases called
      refine ⟨m₂, _, goes' true (lengthAt f n.at') (.inl ⟨rfl, by dsimp only; omega, fun h => absurd image' h, by dsimp only; rw [data']; rfl, short.imp id fun h => ⟨back, h⟩⟩), rfl, numP.trans passN, numL.trans leftN, .inr ⟨less, by dsimp only; omega, ?_⟩⟩
      dsimp only
      rw [numG]; omega

end Kotsubu.Spec.Png.Runs
