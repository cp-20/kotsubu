import Spec.PngRunsColors
import Spec.StreamSteps

/-! # The steps of a run are those of the machine

`Core` says what the reader of PngRuns.lean has in common with the machine of PngReading.lean: the numbers, the bytes
that are still there, the rows, and the pixels that these have. Each step that makes a row, copies one, empties the ring or
begins a pass keeps this. -/

namespace Kotsubu.Spec.Png.Runs

open Places Followed Same ReadFacts

/- ---- The plan ---- -/

/-- What is true for the plan of each file here -/
structure Planned (p : Plan) : Prop where
  wide : p.info.w ≤ 8192
  high : p.info.h ≤ 8192
  some : 0 < p.info.w ∧ 0 < p.info.h
  kind : Same.Kind (p.info.depth : Nat) (p.stepBytes : Nat) p.bits
  positive : 0 < p.stepBytes
  narrow : p.direct = true → p.bits ≤ 32
  size : let start := pngSaysStart default default p.info.w p.info.h p.info.depth p.stepBytes p.info.interlaced.toNat
    let most := max (pngSaysStride default default p.info.depth p.stepBytes p.info.w) 32768 + 65536
    p.size = if start.left < most ∧ ¬p.info.interlaced = true then start.left else most

theorem places (p : Plan) (lace : p.info.interlaced = true) : p.ring = true := by simp [Plan.ring, lace]

theorem is_zero (b : Bool) : decide ((b.toNat : Int) = 0) = !b := by cases b <;> rfl
theorem not_zero (b : Bool) : decide ((b.toNat : Int) ≠ 0) = b := by cases b <;> rfl

theorem places' (p : Plan) : (p.info.interlaced.toNat : Int) ≠ 0 → (p.ring.toNat : Int) ≠ 0 := by
  cases h : p.info.interlaced
  · simp
  · rw [places p h]; simp

/-- The pass with this number -/
def passOf (i : Info) (n : Nat) : Pass := if i.interlaced then shape (pngSaysPass default default n) else ⟨0, 0, 1, 1⟩

theorem columns_is {p : Plan} (wide : p.info.w ≤ 8192) {n : Nat} (few : n ≤ 6) : columns p n = across p.info.w (passOf p.info n) := by
  unfold columns passOf
  split
  · obtain ⟨_, right, _, short⟩ := shape_inside (any := default) (s := default) (show n < 7 by omega)
    exact Same.count wide right short
  · simp [across]

theorem pass_last {i : Info} (lace : i.interlaced = true) {n : Nat} (few : n ≤ 6) : passOf i n = last ↔ n = 6 := by
  unfold passOf
  rw [ite_eq_left lace]
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/- ---- What stays true ---- -/

/-- The slots whose pixels somebody still needs -/
def Live (r : Ring File) (k : Nat) : Prop := r.y ≠ 0 ∧ k ≤ r.newest ∧ (r.newest + 1 ≤ k + r.waiting ∨ k = r.newest)

structure Core (p : Plan) (n : Now) (m : Machine) (parts : Parts) : Prop where
  stage : n.stage = .rows p
  run : Machine.Run p.info.w p.info.h p.bits (!p.ring) p.direct (passes p.info.interlaced) parts m
  agree : Agree p.info.w p.info.h p.bits p.info.interlaced parts n.numbers m
  few : parts.flatten.length ≤ 2 ^ 30 + 305
  window : n.window = m.window.data
  above : m.ring.y ≠ 0 → n.above = m.above
  slots : ∀ k, Live m.ring k → n.slots k = shown p m.pass (m.ring.slot k)
  same : m.left ≠ 0 ∨ m.ring.waiting + m.ring.again ≠ 0 → m.pass = passOf p.info n.numbers.pass
  taken : Taken p m n.handed n.canvas

/-- These steps don't look at the file. -/
structure Kept (n n' : Now) : Prop where
  at' : n'.at' = n.at'
  fed : n'.fed = n.fed
  got : n'.got = n.got
  waits : n'.waits = n.waits
  stream : n'.stream = n.stream
  bytes : n'.numbers.gone + n'.numbers.out = n.numbers.gone + n.numbers.out

theorem Taken.same {p : Plan} {m m' : Machine} {handed : List (Nat × List (Option Color))} {canvas : (y x : Nat) → Option Color} (t : Taken p m handed canvas)
    (out : m'.out = m.out) (pass : m'.pass = m.pass) (sent : m'.ring.sent = m.ring.sent) : Taken p m' handed canvas :=
  ⟨by rw [out]; exact t.handed, by rw [pass, sent]; exact t.count, by rw [out]; exact t.canvas⟩

/- What a step changes in the machine and in the numbers. Each of these compares only the parts that it is about, because the others have long
   calculations. -/

theorem decode_data {w bits rows : Nat} {direct : Bool} : ∀ m : Machine, (m.decode w bits direct rows).window.data = m.window.data
  | ⟨_, _, _, ⟨data, _⟩, _, _, _⟩ => (rfl : data = data)

theorem copy_data {w bits : Nat} : ∀ m : Machine, (m.copy w bits).window.data = m.window.data ∧ (m.copy w bits).above = m.above ∧
    (m.copy w bits).ring.slot = m.ring.slot ∧ (m.copy w bits).ring.newest = m.ring.newest ∧ (m.copy w bits).ring.waiting = m.ring.waiting
  | ⟨_, _, _, ⟨data, _⟩, above, ⟨slot, newest, waiting, _, _, _⟩, _⟩ =>
    ⟨(rfl : data = data), (rfl : above = above), (rfl : slot = slot), (rfl : newest = newest), (rfl : waiting = waiting)⟩

theorem take_data : ∀ m : Machine, m.take.window.data = m.window.data ∧ m.take.above = m.above ∧ m.take.ring.slot = m.ring.slot ∧
    m.take.ring.newest = m.ring.newest ∧ m.take.ring.waiting = 0 ∧ m.take.ring.y = m.ring.y ∧ m.take.pass = m.pass
  | ⟨pass, _, _, ⟨data, _⟩, above, ⟨slot, newest, _, _, y, _⟩, _⟩ =>
    ⟨(rfl : data = data), (rfl : above = above), (rfl : slot = slot), (rfl : newest = newest), (rfl : 0 = 0), (rfl : y = y), (rfl : pass = pass)⟩

theorem next_data {w h bits : Nat} {q : Pass} {later : List Pass} : ∀ m : Machine, (m.next w h bits q later).window.data = m.window.data ∧
    (m.next w h bits q later).out = m.out ∧ (m.next w h bits q later).ring.sent = 0 ∧ (m.next w h bits q later).ring.y = 0 ∧ (m.next w h bits q later).pass = q
  | ⟨_, _, _, ⟨data, _⟩, _, _, out⟩ => ⟨(rfl : data = data), (rfl : out = out), (rfl : 0 = 0), (rfl : 0 = 0), (rfl : q = q)⟩

theorem decode_numbers {a : Followed.Any} {s : State} {rows : Nat} {direct : Int} : ∀ now : PngSteps, (pngSaysDecode a s now rows direct).pass = now.pass ∧
    (pngSaysDecode a s now rows direct).gone + (pngSaysDecode a s now rows direct).out = now.gone + now.out
  | ⟨pass, _, _, _, out, gone, _, _, _, _⟩ => ⟨(rfl : pass = pass), (rfl : gone + out = gone + out)⟩

theorem copy_numbers {a : Followed.Any} {s : State} : ∀ now : PngSteps, (pngSaysCopy a s now).pass = now.pass ∧
    (pngSaysCopy a s now).gone + (pngSaysCopy a s now).out = now.gone + now.out
  | ⟨pass, _, _, _, out, gone, _, _, _, _⟩ => ⟨(rfl : pass = pass), (rfl : gone + out = gone + out)⟩

theorem take_numbers {a : Followed.Any} {s : State} : ∀ now : PngSteps, (pngSaysTake a s now).pass = now.pass ∧
    (pngSaysTake a s now).gone + (pngSaysTake a s now).out = now.gone + now.out ∧ (pngSaysTake a s now).left = now.left
  | ⟨pass, left, _, _, out, gone, _, _, _, _⟩ => ⟨(rfl : pass = pass), (rfl : gone + out = gone + out), (rfl : left = left)⟩

theorem either {c : Prop} [Decidable c] {A B : PngSteps} {x y : Nat} (a : A.pass = x ∧ A.gone + A.out = y) (b : B.pass = x ∧ B.gone + B.out = y) :
    (if c then A else B).pass = x ∧ (if c then A else B).gone + (if c then A else B).out = y := by split <;> assumption

theorem next_numbers {a : Followed.Any} {s : State} {w h : Nat} {depth step : Int} : ∀ now : PngSteps, now.pass < 6 →
    (pngSaysNext a s now w h depth step).pass = now.pass + 1 ∧
      (pngSaysNext a s now w h depth step).gone + (pngSaysNext a s now w h depth step).out = now.gone + now.out
  | ⟨pass, _, _, _, out, gone, _, _, _, _⟩, more =>
    have more : pass < 6 := more
    either ⟨(Nat.mod_eq_of_lt (by omega) : (pass + 1) % 2 ^ 32 = pass + 1), (rfl : gone + out = gone + out)⟩
      ⟨(Nat.mod_eq_of_lt (by omega) : (pass + 1) % 2 ^ 32 = pass + 1), (rfl : gone + out = gone + out)⟩

variable {p : Plan} {n n' : Now} {m : Machine} {parts : Parts}

theorem kept (n : Now) {above : File} {slots : Nat → List Color} {numbers : PngSteps} {handed : List (Nat × List (Option Color))} {canvas : (y x : Nat) → Option Color}
    (bytes : numbers.gone + numbers.out = n.numbers.gone + n.numbers.out) : Kept n { n with above, slots, numbers, handed, canvas } := by
  cases n; exact ⟨rfl, rfl, rfl, rfl, rfl, bytes⟩

/-- A step that doesn't look at the file -/
theorem Core.step (c : Core p n m parts) {m' : Machine} {above : File} {slots : Nat → List Color} {numbers : PngSteps} {handed : List (Nat × List (Option Color))}
    {canvas : (y x : Nat) → Option Color} (run : Machine.Run p.info.w p.info.h p.bits (!p.ring) p.direct (passes p.info.interlaced) parts m')
    (agree : Agree p.info.w p.info.h p.bits p.info.interlaced parts numbers m') (data : m'.window.data = m.window.data)
    (above' : m'.ring.y ≠ 0 → above = m'.above) (slots' : ∀ k, Live m'.ring k → slots k = shown p m'.pass (m'.ring.slot k))
    (same : m'.left ≠ 0 ∨ m'.ring.waiting + m'.ring.again ≠ 0 → m'.pass = passOf p.info numbers.pass) (taken : Taken p m' handed canvas) :
    Core p { n with above, slots, numbers, handed, canvas } m' parts := by
  have stage := c.stage
  have window := c.window.trans data.symm
  cases n
  exact ⟨stage, run, agree, c.few, window, above', slots', same, taken⟩

/-- The numbers of the ring -/
theorem Core.counts (c : Core p n m parts) : (p.ring = true → m.ring.y = m.ring.sent + m.ring.waiting + m.ring.again ∧ m.ring.waiting ≤ m.ring.newest + 1) ∧ m.ring.waiting ≤ m.ring.y := by
  obtain ⟨_, _, _, _, _, expected, g⟩ := Machine.good c.run
  have storage := g.storage
  unfold Machine.Storage at storage
  split at storage
  · next plain =>
    refine ⟨fun ring => absurd plain (by rw [ring]; decide), ?_⟩
    rw [storage.1.1.1]; exact Nat.le_refl _
  · have := storage.count
    exact ⟨fun _ => ⟨this, storage.room⟩, by omega⟩

/-- A pass has no part of a row left. -/
theorem Core.left_zero (c : Core p n m parts) (low : m.left < stride p.info.w p.bits m.pass) : m.left = 0 := by
  obtain ⟨_, _, _, _, _, _, g⟩ := Machine.good c.run
  have left := g.left
  rw [left] at low ⊢
  have : lines p.info.w p.info.h m.pass - m.ring.y = 0 :=
    Nat.lt_one_iff.mp (Nat.lt_of_mul_lt_mul_right (by simpa using low : _ * stride p.info.w p.bits m.pass < 1 * stride p.info.w p.bits m.pass))
  rw [this, Nat.zero_mul]

/- ---- One row, or two ---- -/

theorem row_is {w bits j : Nat} {q : Pass} {bytes : List UInt8} {saved : File} (there : stride w bits q ≤ bytes.length) (known : (bytes.headD 0).toNat ≤ 4)
    (positive : 0 < (bits + 7) / 8) :
    restoredRow (bytes.headD 0).toNat ((bits + 7) / 8) ⟨((bytes.drop 1).take (stride w bits q - 1)).toArray⟩ (previous (stride w bits q) j saved) =
      restored w bits q j saved (bytes.take (stride w bits q)) := by
  rw [restored_row _ _ known positive]
  have pos := Machine.stride_pos w bits q
  cases bytes with
  | nil => simp at there; omega
  | cons b bs =>
    obtain ⟨s, eq⟩ : ∃ s, stride w bits q = s + 1 := ⟨_, (Nat.sub_add_cancel pos).symm⟩
    simp [restored, Reader.restore, eq]

/-- The row above, where there are zeros above the first one -/
def upper (n : Now) : File := if n.numbers.y = 0 then ⟨.replicate (n.numbers.stride - 1) 0⟩ else n.above

/-- The row that begins so many bytes behind the cursor -/
def rowAt (p : Plan) (n : Now) (skip : Nat) (above : File) : File :=
  restoredRow ((n.window.drop (n.numbers.row + skip)).headD 0).toNat p.stepBytes
    ⟨(((n.window.drop (n.numbers.row + skip)).drop 1).take (n.numbers.stride - 1)).toArray⟩ above

theorem decode_one (ok : decode none n p 1 = some n') : pngSaysMayDecode default default n.numbers 1 p.direct.toNat p.ring.toNat ≠ 0 ∧
    let slot := pngSaysSlot default default n.numbers p.direct.toNat
    let row := rowAt p n 0 (upper n)
    n' = { n with
      above := row
      slots := fun place => if place = slot then (List.range (columns p n.numbers.pass)).map (stored p row) else n.slots place
      numbers := pngSaysDecode default default n.numbers 1 p.direct.toNat } := by
  unfold decode at ok
  split at ok
  · cases ok
  · next may =>
    refine ⟨may, ?_⟩
    simp [List.range_succ] at ok
    rw [← ok]
    simp [rowAt, upper]

theorem decode_two (ok : decode none n p 2 = some n') : pngSaysMayDecode default default n.numbers 2 p.direct.toNat p.ring.toNat ≠ 0 ∧
    let slot := pngSaysSlot default default n.numbers p.direct.toNat
    let first := rowAt p n 0 (upper n)
    let second := rowAt p n n.numbers.stride first
    n' = { n with
      above := second
      slots := fun place => if place = slot + 1 then (List.range (columns p n.numbers.pass)).map (stored p second)
        else if place = slot then (List.range (columns p n.numbers.pass)).map (stored p first) else n.slots place
      numbers := pngSaysDecode default default n.numbers 2 p.direct.toNat } := by
  unfold decode at ok
  split at ok
  · cases ok
  · next may =>
    refine ⟨may, ?_⟩
    simp [List.range_succ] at ok
    rw [← ok]
    simp [rowAt, upper]

theorem Core.decoded (pl : Planned p) (c : Core p n m parts)
    (known : ∀ k, k * stride p.info.w p.bits m.pass ≤ m.pending.length → k * stride p.info.w p.bits m.pass ≤ m.left →
      ∀ j, j < k → ((m.pending.drop (j * stride p.info.w p.bits m.pass)).headD 0).toNat ≤ 4) {rows : Nat} (ok : decode none n p rows = some n') :
    ∃ m', Core p n' m' parts ∧ Kept n n' ∧ n'.numbers.left < n.numbers.left ∧ n'.numbers.pass = n.numbers.pass ∧ n.numbers.stride ≤ n.numbers.left := by
  have deep := pl.kind.small
  have agree := c.agree
  obtain ⟨sum, size, pos, inside, all⟩ := agree.bounds pl.wide pl.high deep
  have fewBytes := c.few
  obtain ⟨y, newest, waiting, again⟩ := ring_small pl.high agree.tall c.run
  rw [← agree.y] at y; rw [← agree.newest] at newest; rw [← agree.waiting] at waiting
  have may : pngSaysMayDecode default default n.numbers rows p.direct.toNat p.ring.toNat ≠ 0 := by
    intro zero
    unfold decode at ok; rw [ite_eq_left zero] at ok; cases ok
  obtain ⟨none', pair, room, there, due⟩ := may_decode inside (by omega) size newest may
  have there' : rows * stride p.info.w p.bits m.pass ≤ m.pending.length := by
    rw [Machine.pending, List.length_drop, ← agree.stride, ← agree.row, ← agree.out]; exact there
  have due' : rows * stride p.info.w p.bits m.pass ≤ m.left := by rw [← agree.stride, ← agree.left]; exact due
  have direct : (rows = 1 ∨ rows = 2 ∧ p.direct = true) := pair.imp id fun ⟨a, b⟩ => ⟨a, by simpa [not_zero] using decide_eq_true b⟩
  have fits : Machine.room (!p.ring) p.direct m.ring rows := by
    refine ⟨by rw [← agree.again]; exact none', direct, fun ring full => ?_⟩
    rw [← agree.newest]
    exact room (by simp at ring; simp [ring]) (by rw [agree.waiting]; exact full)
  have run := c.run.decode fits there' due'
  have agree' := agree.decode (any := default) (s := default) (direct := (p.direct.toNat : Int)) pl.wide pl.high deep (pair.imp id And.left) newest waiting y there due
  rw [not_zero] at agree'
  have some : 0 < rows := by rcases direct with h | ⟨h, _⟩ <;> omega
  have positive := Machine.stride_pos p.info.w p.bits m.pass
  have one : stride p.info.w p.bits m.pass ≤ rows * stride p.info.w p.bits m.pass := Nat.le_mul_of_pos_left _ some
  have leftNow : m.left ≠ 0 := by omega
  have passes' := c.same (.inl leftNow)
  have six := agree.pass
  have cols : columns p n.numbers.pass = across p.info.w m.pass := by rw [columns_is pl.wide six, ← passes']
  have slot := slot_is (any := default) (s := default) (direct := (p.direct.toNat : Int)) agree newest
  rw [not_zero] at slot
  have filters := known rows there' due'
  have pending : n.window.drop n.numbers.row = m.pending := by rw [c.window, agree.row]; rfl
  have bits : p.stepBytes = (p.bits + 7) / 8 := rfl
  have upper' : upper n = previous (stride p.info.w p.bits m.pass) m.ring.y m.above := by
    unfold upper previous
    rw [agree.y, agree.stride]
    split
    · rfl
    · next after => rw [c.above after]
  have first : rowAt p n 0 (upper n) = restored p.info.w p.bits m.pass m.ring.y m.above (m.pending.take (stride p.info.w p.bits m.pass)) := by
    unfold rowAt
    rw [Nat.add_zero, pending, agree.stride, upper', bits]
    exact row_is (by omega) (by simpa using filters 0 some) pl.positive
  have waitingY := c.counts.2
  have old (k q : Nat) (is : q = m.ring.next p.direct) (live : k ≤ q + rows - 1) (more : q + rows - 1 + 1 ≤ k + (m.ring.waiting + rows)) (before : k < q) : Live m.ring k := by
    have full : m.ring.waiting ≠ 0 := by omega
    have : q = m.ring.newest + 1 := by rw [is]; simp [Ring.next, full]
    exact ⟨by omega, by omega, .inl (by omega)⟩
  have after : ∀ k, Live (m.decode p.info.w p.bits p.direct rows).ring k → k ≤ m.ring.next p.direct + rows - 1 ∧
      m.ring.next p.direct + rows - 1 + 1 ≤ k + (m.ring.waiting + rows) := by
    intro k live
    have : k ≤ m.ring.next p.direct + rows - 1 ∧ (m.ring.next p.direct + rows - 1 + 1 ≤ k + (m.ring.waiting + rows) ∨ k = m.ring.next p.direct + rows - 1) := live.2
    omega
  obtain ⟨number, keeps⟩ := decode_numbers (a := default) (s := default) (rows := rows) (direct := (p.direct.toNat : Int)) n.numbers
  obtain ⟨pass', _, out', sent'⟩ := Machine.decode_keeps (w := p.info.w) (bits := p.bits) (direct := p.direct) (n := rows) m
  have less : (pngSaysDecode default default n.numbers rows p.direct.toNat).left < n.numbers.left := by
    rw [agree'.left, agree.left]
    change m.left - rows * stride p.info.w p.bits m.pass < m.left
    omega
  have stride' : n.numbers.stride ≤ n.numbers.left := by rw [agree.stride, agree.left]; omega
  rcases direct with rfl | ⟨rfl, d⟩
  · obtain ⟨_, rfl⟩ := decode_one ok
    refine ⟨_, c.step run agree' (decode_data m) (fun _ => ?_) (fun k live => ?_) (fun _ => by rw [pass', number]; exact passes') (c.taken.same out' pass' sent'), kept n keeps, less, number, stride'⟩
    · rw [first]; rfl
    · obtain ⟨low, high⟩ := after k live
      rw [pass', slot, first, cols]
      by_cases new : k = m.ring.next p.direct
      · rw [ite_eq_left new]
        simp only [Machine.decode, Ring.push, following, new, Nat.le_refl, Nat.lt_succ_self, and_self, ite_true, Nat.sub_self, Nat.add_zero, List.getD_cons_zero]
        rfl
      · have before : k < m.ring.next p.direct := by omega
        rw [ite_eq_right new, c.slots k (old k _ rfl low high before)]
        simp only [Machine.decode, Ring.push]
        rw [ite_eq_right (by omega)]
  · obtain ⟨_, rfl⟩ := decode_two ok
    have second : rowAt p n n.numbers.stride (rowAt p n 0 (upper n)) = restored p.info.w p.bits m.pass (m.ring.y + 1)
        (restored p.info.w p.bits m.pass m.ring.y m.above (m.pending.take (stride p.info.w p.bits m.pass)))
        ((m.pending.drop (stride p.info.w p.bits m.pass)).take (stride p.info.w p.bits m.pass)) := by
      rw [first]
      unfold rowAt
      rw [← List.drop_drop, pending, agree.stride, bits]
      have := row_is (w := p.info.w) (bits := p.bits) (q := m.pass) (j := m.ring.y + 1) (bytes := m.pending.drop (stride p.info.w p.bits m.pass))
        (saved := restored p.info.w p.bits m.pass m.ring.y m.above (m.pending.take (stride p.info.w p.bits m.pass))) (by rw [List.length_drop]; omega)
        (by simpa using filters 1 (by decide)) pl.positive
      rw [← this, previous, ite_eq_right (by omega)]
    refine ⟨_, c.step run agree' (decode_data m) (fun _ => ?_) (fun k live => ?_) (fun _ => by rw [pass', number]; exact passes') (c.taken.same out' pass' sent'), kept n keeps, less, number, stride'⟩
    · rw [second]; rfl
    · obtain ⟨low, high⟩ := after k live
      rw [pass', slot, second, first, cols]
      by_cases last' : k = m.ring.next p.direct + 1
      · rw [ite_eq_left last']
        simp only [Machine.decode, Ring.push, following, last']
        rw [ite_eq_left (by omega), show m.ring.y + (m.ring.next p.direct + 1 - m.ring.next p.direct) - m.ring.y = 1 by omega]
        rfl
      · rw [ite_eq_right last']
        by_cases new : k = m.ring.next p.direct
        · rw [ite_eq_left new]
          simp only [Machine.decode, Ring.push, following, new]
          rw [ite_eq_left (by omega), show m.ring.y + (m.ring.next p.direct - m.ring.next p.direct) - m.ring.y = 0 by omega]
          rfl
        · have before : k < m.ring.next p.direct := by omega
          rw [ite_eq_right new, c.slots k (old k _ rfl low high before)]
          simp only [Machine.decode, Ring.push]
          rw [ite_eq_right (by omega)]

/- ---- The same row once more ---- -/

theorem Core.holds (c : Core p n m parts) (any : Followed.Any) :
    pngSaysHolds any default n.numbers (fun k => (n.window.getD k 0).toNat) (Same.byte parts (any.pngByte % 2 ^ 32).toNat) ≠ 0 := by
  have agree := c.agree
  have few := c.few
  have gone := agree.gone
  have size : m.window.data.length = parts.flatten.length - n.numbers.gone := by rw [agree.data, List.length_drop]
  have out := agree.out
  simp only [pngSaysHolds, ne_zero, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  generalize placeEq : (((any.pngByte % 2 ^ 32).toNat + (2 ^ 32 - n.numbers.gone)) % 2 ^ 32) = place
  by_cases outside : place ≥ n.numbers.out
  · exact .inl outside
  · refine .inr ?_
    have is : (any.pngByte % 2 ^ 32).toNat = n.numbers.gone + place := by omega
    rw [is, c.window, agree.data, Same.byte]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem same_everywhere {now : PngSteps} {window : Nat → Nat} (positive : 0 < now.stride) (small : now.stride < 2 ^ 32)
    (each : ∀ k, k < now.stride → pngSaysSame ⟨0, (k : Nat)⟩ default now window ≠ 0) (any : Followed.Any) : pngSaysSame any default now window ≠ 0 := by
  by_cases inside : (any.pngPlace % 2 ^ 32).toNat < now.stride
  · have := each _ inside
    have same : ((((any.pngPlace % 2 ^ 32).toNat : Nat) : Int) % 2 ^ 32).toNat = (any.pngPlace % 2 ^ 32).toNat := by omega
    simpa only [pngSaysSame, same] using this
  · have first := each 0 positive
    simp only [pngSaysSame] at first ⊢
    split at first
    · exact absurd rfl first
    · next after =>
      rw [ite_eq_right after]
      split at first
      · next up =>
        rw [ite_eq_left up]
        simp only [ne_zero, Bool.or_eq_true, decide_eq_true_eq]
        left; omega
      · next up =>
        rw [ite_eq_right up]
        simp only [ne_zero, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at first ⊢
        exact ⟨first.1, .inl (by omega)⟩

theorem Core.copied (pl : Planned p) (c : Core p n m parts) (ok : copy n p = some n') :
    ∃ m', Core p n' m' parts ∧ Kept n n' ∧ n'.numbers.left < n.numbers.left ∧ n'.numbers.pass = n.numbers.pass ∧ n.numbers.stride ≤ n.numbers.left := by
  have deep := pl.kind.small
  have agree := c.agree
  obtain ⟨sum, size, pos, inside, all⟩ := agree.bounds pl.wide pl.high deep
  have fewBytes := c.few
  obtain ⟨y, newest, waiting, again⟩ := ring_small pl.high agree.tall c.run
  rw [← agree.y] at y; rw [← agree.again] at again
  unfold copy at ok
  dsimp only at ok
  split at ok
  · cases ok
  next may =>
  split at ok
  case isFalse => cases ok
  next equal =>
  cases ok
  obtain ⟨has, there, due⟩ := may_copy inside (by omega) may
  have ring : p.ring = true := by cases h : p.ring <;> simp_all
  have same := agree.same pl.wide pl.high deep (by omega) there c.holds (same_everywhere pos (by omega) fun k less => by
    have := List.all_eq_true.mp equal k (List.mem_range.mpr less)
    simpa using this)
  have there' : stride p.info.w p.bits m.pass ≤ m.pending.length := by
    rw [Machine.pending, List.length_drop, ← agree.stride, ← agree.row, ← agree.out]; exact there
  have due' : stride p.info.w p.bits m.pass ≤ m.left := by rw [← agree.stride, ← agree.left]; exact due
  have positive := Machine.stride_pos p.info.w p.bits m.pass
  have agree' := agree.copy (any := default) (s := default) pl.wide pl.high deep again y there due
  have passes' := c.same (.inl (by omega))
  obtain ⟨number, keeps⟩ := copy_numbers (a := default) (s := default) n.numbers
  obtain ⟨pass', _, out', sent'⟩ := Machine.copy_keeps (w := p.info.w) (bits := p.bits) m
  obtain ⟨data', above', slot', newest', waiting'⟩ := copy_data (w := p.info.w) (bits := p.bits) m
  refine ⟨_, c.step (c.run.copy (by simp [ring]) there' due' same) agree' data' (fun _ => ?_) (fun k live => ?_) (fun _ => by rw [pass', number]; exact passes')
    (c.taken.same out' pass' sent'), kept n keeps, ?_, number, due⟩
  · rw [above']; exact c.above (Nat.ne_of_gt same.1)
  · have live := live.2
    rw [newest', waiting'] at live
    rw [pass', slot']; exact c.slots k ⟨Nat.ne_of_gt same.1, live⟩
  · rw [agree'.left, agree.left]
    change m.left - stride p.info.w p.bits m.pass < m.left
    omega

/- ---- The ring is emptied ---- -/

theorem Core.emptied (c : Core p n m parts) (ok : take n p = some n') :
    ∃ m', Core p n' m' parts ∧ Kept n n' ∧ n'.numbers.left = n.numbers.left ∧ n'.numbers.pass = n.numbers.pass ∧
      n'.numbers.waiting + n'.numbers.again < n.numbers.waiting + n.numbers.again ∧ p.ring = true := by
  have agree := c.agree
  unfold take at ok
  dsimp only at ok
  split at ok
  · cases ok
  next may =>
  have ring : p.ring = true := by cases h : p.ring <;> simp_all
  have some : n.numbers.waiting + n.numbers.again ≠ 0 := fun zero => may (.inr zero)
  have some' : m.ring.waiting + m.ring.again ≠ 0 := by rw [← agree.waiting, ← agree.again]; exact some
  obtain ⟨count, room⟩ := c.counts.1 ring
  have passes' := c.same (.inr some')
  have run := c.run
  rw [ring] at run
  have taken := Runs.taken run c.taken
  have rows : ((List.range (n.numbers.waiting + n.numbers.again)).map fun k => (n.numbers.y - (n.numbers.waiting + n.numbers.again) + k,
      n.slots (if k < n.numbers.waiting then n.numbers.newest + 1 - n.numbers.waiting + k else n.numbers.newest))) = ready p m := by
    unfold ready
    rw [agree.waiting, agree.again, agree.y, agree.newest]
    apply List.map_congr_left
    intro k hk
    have less := List.mem_range.mp hk
    rw [show m.ring.y - (m.ring.waiting + m.ring.again) + k = m.ring.sent + k by omega]
    congr 1
    unfold Ring.supply Ring.first
    split
    · exact c.slots _ ⟨by omega, by omega, .inl (by omega)⟩
    · exact c.slots _ ⟨by omega, Nat.le_refl _, .inr rfl⟩
  rw [rows] at ok
  have agree' : Agree p.info.w p.info.h p.bits p.info.interlaced parts (pngSaysTake default default n.numbers) m.take := { agree with waiting := rfl, again := rfl }
  obtain ⟨number, keeps, left'⟩ := take_numbers (a := default) (s := default) n.numbers
  obtain ⟨data', above', slot', newest', waiting', y', pass'⟩ := take_data m
  have next (handed : List (Nat × List (Option Color))) (canvas : (y x : Nat) → Option Color) (t : Taken p m.take handed canvas) :
      Core p { n with numbers := pngSaysTake default default n.numbers, handed, canvas } m.take parts :=
    c.step (c.run.take (by simp [ring])) agree' data' (fun h => by rw [above']; exact c.above (by rw [← y']; exact h)) (fun k live => by
        obtain ⟨a, b, d⟩ := live
        rw [y'] at a; rw [newest'] at b d; rw [waiting'] at d
        rw [pass', slot']; exact c.slots k ⟨a, b, .inr (by omega)⟩) (fun _ => by rw [pass', number]; exact passes') t
  have less : (pngSaysTake default default n.numbers).waiting + (pngSaysTake default default n.numbers).again < n.numbers.waiting + n.numbers.again := by
    change 0 + 0 < _; omega
  by_cases plain : p.info.interlaced = false
  · rw [ite_eq_left plain] at taken
    rw [ite_eq_left (by simp [plain])] at ok
    cases ok
    exact ⟨_, next _ _ taken, kept n keeps, left', number, less, ring⟩
  have lace : p.info.interlaced = true := by simpa using plain
  rw [ite_eq_right plain] at taken
  rw [ite_eq_right (by simp [lace])] at ok
  have six := agree.pass
  by_cases pairs : m.pass = last ∧ p.resizing = true
  · rw [ite_eq_left pairs] at taken
    rw [ite_eq_left ⟨(pass_last lace six).mp (by rw [← passes']; exact pairs.1), pairs.2⟩] at ok
    cases ok
    exact ⟨_, next _ _ taken, kept n keeps, left', number, less, ring⟩
  · rw [ite_eq_right pairs] at taken
    rw [ite_eq_right (fun h => pairs ⟨by rw [passes']; exact (pass_last lace six).mpr h.1, h.2⟩)] at ok
    cases ok
    have shape' : m.pass = shape (pngSaysPass default default n.numbers.pass) := by rw [passes', passOf, ite_eq_left lace]
    rw [shape'] at taken
    exact ⟨_, next _ _ taken, kept n keeps, left', number, less, ring⟩

/- ---- The next pass ---- -/

theorem Core.advanced (pl : Planned p) (c : Core p n m parts) (ok : advance n p = some n') :
    ∃ m', Core p n' m' parts ∧ Kept n n' ∧ n'.numbers.pass = n.numbers.pass + 1 ∧ n.numbers.pass < 6 ∧ p.info.interlaced = true := by
  have agree := c.agree
  unfold advance at ok
  split at ok
  · cases ok
  next may =>
  cases ok
  obtain ⟨lace, over, empty, none', more⟩ := may_next may
  have lace' : p.info.interlaced = true := by cases h : p.info.interlaced <;> simp_all
  have ring := places p lace'
  have run := c.run
  rw [← is_zero, ← not_zero p.direct, ← not_zero p.info.interlaced] at run
  have agree₀ := agree
  rw [← not_zero p.info.interlaced] at agree₀
  obtain ⟨m', run', agree', which⟩ := goes_on (any := default) (s := default) pl.wide pl.high pl.kind (places' p) run agree₀ may
  rw [is_zero, not_zero, not_zero] at run'
  rw [not_zero] at agree'
  obtain ⟨number, keeps⟩ := next_numbers (a := default) (s := default) (w := p.info.w) (h := p.info.h) (depth := p.info.depth) (step := p.stepBytes) n.numbers more
  rcases which with ⟨rfl, zero, w, a⟩ | ⟨later, is⟩
  · exact ⟨_, c.step run' agree' rfl c.above c.slots (fun h => by rw [zero, w, a] at h; simp at h) c.taken, kept n keeps, number, more, lace'⟩
  · obtain ⟨data', out', sent', y', pass'⟩ : m'.window.data = m.window.data ∧ m'.out = m.out ∧ m'.ring.sent = 0 ∧ m'.ring.y = 0 ∧
        m'.pass = shape (pngSaysPass default default (n.numbers.pass + 1)) := by rw [is]; exact next_data m
    have before := c.run
    rw [ring] at before
    obtain ⟨front, all, _, _⟩ := Machine.order before
    refine ⟨m', c.step run' agree' data' (fun h => absurd y' h) (fun k live => absurd y' live.1) (fun _ => ?_) ⟨by rw [out']; exact c.taken.handed, ?_, by rw [out']; exact c.taken.canvas⟩,
      kept n keeps, number, more, lace'⟩
    · rw [pass', number, passOf, ite_eq_left lace']
    · -- The pass before wasn't the last one, and nothing of this one has gone anywhere.
      have old := c.taken.count
      have other : m.pass ≠ last := by
        intro is
        rw [lace', is] at all
        have over' := last_ends all
        obtain ⟨skipped, order, _⟩ := agree.later
        rw [over', lace'] at order
        have := congrArg List.length order
        simp [passes] at this
        omega
      rw [ite_eq_right (by simp [lace']), ite_eq_right (fun h => other h.2)] at old
      rw [old, ite_eq_right (by simp [lace']), sent']
      split <;> rfl

/-- info: 'Kotsubu.Spec.Png.Runs.Core.decoded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Core.decoded

end Kotsubu.Spec.Png.Runs
