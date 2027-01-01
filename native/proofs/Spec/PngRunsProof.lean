import Spec.PngRunsSame

/-! # Every run ends, and all of them end well

The proof of `Statement` in PngRuns.lean, with what the other files say about each step. -/

namespace Kotsubu.Spec.Png.Runs

open Places Followed Same ReadFacts

variable {setup : Setup} {f : File} {picture : Grid Light} {cs : List Chunk} {l : Look} {i : Info} {data : File} {stop : Nat} {n n' : Now} {m : Machine} {parts : Parts}

/- ---- The next chunk ---- -/

/-- What png_info_answer() says at a chunk of a valid file -/
theorem answer_at (small : f.size ≤ 8 * 2 ^ 20) {c : Chunk} {at' : Nat} (one : chunk f at' = .ok c) (rows : Bool) :
    InfoFollowed.pngInfoAnswer default default (bytesAt f at') (f.size - at') rows.toNat 0 =
      if c.type = "IDAT" then -1 else if rows = false then 422 else if c.type = "IEND" then 0 else -1 := by
  rw [answer_said default default (by omega) rows at', answer_of small one rows]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-- If rows are missing, a chunk without image data can't come. -/
theorem Ground.more_data (g : Ground setup f picture cs l i data stop) (going : Going f cs (Runs.planned setup f i) n m parts)
    {done more : List Chunk} {c : Chunk} (place : Place f cs n.at' done (c :: more)) (joined : Joined (c :: more)) (fed : Fed f cs done c n) : c.type = "IDAT" := by
  apply Classical.byContradiction
  intro other
  rcases fed with ⟨_, _, zero, got, short⟩ | ⟨_, is, _⟩
  case inr => exact other is
  have none' : ∀ d ∈ c :: more, d.type ≠ "IDAT" := by
    unfold Joined at joined
    rwa [List.dropWhile_cons_of_neg (by simpa using other)] at joined
  have all : n.got = join cs "IDAT" := by
    rw [got, zero other, place.all, join_two, join_none none']
    simp
  rcases short with few | ⟨back, to, runs, short⟩
  · rw [all] at few; exact absurd few (Nat.lt_irrefl _)
  -- The decompressor could go on, because it has everything.
  have calls := going.calls
  have size := calls.length
  obtain ⟨rest, eq⟩ := going.inside
  have status := (Streams.calls_statement n.got rest _ parts data _ (by rw [eq]; exact g.unchecked.choose_spec) calls).2
  have running : n.stream.status ≠ .short := by rcases status with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> decide
  have went := Streams.goes_steps (f := n.got) (m := back) running (by rw [runs]; decide)
  have next : Streams.Calls (n.got ++ .empty) (Streams.steps n.got back n.stream) (parts ++ [[]]) :=
    .call .empty 0 [] calls (Nat.zero_le _) (by rw [ByteArray.append_empty]; exact went) (by simp [to]) (fun p a b => by omega)
  rw [ByteArray.append_empty] at next
  exact (g.stream (going.core.run.receive []) next ⟨rest, eq⟩).2.2 all short

theorem done_same {p : Plan} {a b : Now} (same : b.numbers = a.numbers) : b.done p none = a.done p none := by simp [Now.done, same]

/-- Behind a chunk there is the next one, or the reader is at the end, and everything is right. -/
theorem Ground.behind (g : Ground setup f picture cs l i data stop) (going : Going f cs (Runs.planned setup f i) n m parts) {movie : Movie}
    (sides : movie.w = i.w ∧ movie.h = i.h) (turn : movie.orientation = turnOf f) (ok : behind f none n (Runs.planned setup f i) = some n') :
    (∃ m' parts', Going f cs (Runs.planned setup f i) n' m' parts' ∧ n.at' < n'.at' ∧ n'.at' ≤ f.size) ∨
      ∃ o, n'.stage = .over o ∧ o.right movie picture = true := by
  obtain ⟨done, c, more, place, joined, fed⟩ := going.place
  obtain ⟨data', size, fits, all, names⟩ := Place.data place
  obtain ⟨_, _, eq, one, _, _, follows⟩ := place.next
  cases eq
  have image := names "IDAT" rfl
  unfold Runs.behind at ok
  dsimp only at ok
  rw [all] at ok
  split at ok
  · cases ok
  next cond =>
  have cond := Classical.not_not.mp cond
  simp only [reduceCtorEq, false_and, ite_false] at ok
  rw [answer_at g.small one] at ok
  -- The reader goes on to the next chunk.
  have goes (still : c.type ≠ "IEND") (new : n.done (Runs.planned setup f i) none = false → c.type = "IDAT" ∧ n.fed = lengthAt f n.at' ∧ Fed f cs done c n) :
      ∃ m' parts', Going f cs (Runs.planned setup f i) { n with at' := n.at' + 12 + lengthAt f n.at', fed := 0 } m' parts' ∧
        n.at' < n.at' + 12 + lengthAt f n.at' ∧ n.at' + 12 + lengthAt f n.at' ≤ f.size := by
    rcases follows with ⟨last', _⟩ | ⟨_, behind'⟩
    · exact absurd last' still
    obtain ⟨c', more', rfl, _⟩ := behind'.next
    refine ⟨m, parts, ⟨going.core.other _ 0 _ _ _, going.calls, going.inside, done ++ [c], c', more', behind', joined_tail joined, fun missing => ?_⟩, by omega, fits⟩
    obtain ⟨is, whole, fed⟩ := new (by rw [← missing]; exact (done_same rfl).symm)
    rcases fed with ⟨waits, _, _, got, short⟩ | ⟨_, _, less, _⟩
    · refine .inl ⟨waits, Nat.zero_le _, fun _ => rfl, ?_, short⟩
      dsimp only
      rw [got, whole, ← data', join_two, join_cons, ite_eq_left is, join_nil]
      simp
    · omega
  by_cases finished : n.done (Runs.planned setup f i) none = true
  · rw [finished] at ok
    by_cases last' : c.type = "IEND"
    · -- The end
      right
      have answer : (if c.type = "IDAT" then (-1 : Int) else if (true : Bool) = false then 422 else if c.type = "IEND" then 0 else -1) = 0 := by simp [last']
      rw [answer, ite_eq_right (show ¬(0 : Int) = -1 by decide), ite_eq_left rfl] at ok
      cases ok
      exact ⟨_, rfl, g.outcome_right going sides turn finished⟩
    · left
      have answer : (if c.type = "IDAT" then (-1 : Int) else if (true : Bool) = false then 422 else if c.type = "IEND" then 0 else -1) = -1 := by
        by_cases d : c.type = "IDAT" <;> simp [d, last']
      rw [answer, ite_eq_left rfl] at ok
      cases ok
      exact goes last' fun missing => by rw [finished] at missing; cases missing
  · have missing : n.done (Runs.planned setup f i) none = false := by simpa using finished
    have fed := fed missing
    have is := g.more_data going place joined fed
    left
    rw [ite_eq_left is, ite_eq_left rfl] at ok
    cases ok
    refine goes (by rw [is]; decide) fun _ => ⟨is, ?_, fed⟩
    rcases cond with h | ⟨_, _, h⟩
    · exact absurd h finished
    · exact h (image.mp is)

/- ---- The reader can go on ---- -/

theorem Core.done_of {p : Plan} (c : Core p n m parts) (low : m.left = 0) (empty : p.ring = true → m.ring.waiting = 0 ∧ m.ring.again = 0 ∧ (p.info.interlaced = true → n.numbers.pass = 6)) :
    n.done p none = true := by
  have agree := c.agree
  have positive := Machine.stride_pos p.info.w p.bits m.pass
  have a : n.numbers.left < n.numbers.stride := by rw [agree.left, agree.stride]; omega
  unfold Now.done
  simp only [reduceCtorEq, ite_false, pngSaysDone, ne_zero, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true', bne_eq_false_iff_eq, beq_iff_eq]
  refine ⟨a, ?_⟩
  cases ring : p.ring
  · left; left; simp
  · obtain ⟨w, ag, pass⟩ := empty ring
    rw [agree.waiting, agree.again]
    refine .inr ⟨⟨w, ag⟩, ?_⟩
    cases lace : p.info.interlaced
    · left; simp
    · right; exact pass lace

/-- If a row waits for bytes, there is room for them in the window, and they are among those that are still needed. -/
theorem Core.room {p : Plan} (pl : Planned p) (c : Core p n m parts) (low : n.numbers.stride ≤ n.numbers.left) (awaits : n.awaits p = true) :
    (Runs.slid n p).numbers.out < min ((Runs.slid n p).numbers.row + (Runs.slid n p).numbers.left) p.size := by
  obtain ⟨_, _, _, _, leftN, _, sum, rowIn, there, bound⟩ := c.slid
  have agree := c.agree
  obtain ⟨sums, _, _, inside, _⟩ := agree.bounds pl.wide pl.high pl.kind.small
  have few : n.numbers.out - n.numbers.row < n.numbers.left ∧
      (n.numbers.out - n.numbers.row < n.numbers.stride ∨ p.direct = true ∧ (n.numbers.out - n.numbers.row < 2 * n.numbers.stride ∨
        n.numbers.out - n.numbers.row < 4 * n.numbers.stride ∧ (n.numbers.out < p.size ∨ 4 * n.numbers.stride ≤ 32768))) := by
    unfold Now.awaits at awaits
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at awaits
    rcases awaits with (h | ⟨⟨⟨a, _⟩, b⟩, h⟩) | ⟨⟨⟨⟨a, _⟩, b⟩, h⟩, r⟩
    · exact ⟨by omega, .inl h⟩
    · exact ⟨by omega, .inr ⟨a, .inl h⟩⟩
    · exact ⟨by omega, .inr ⟨a, .inr ⟨h, r⟩⟩⟩
  -- The rows of a pass are never larger than those of the picture.
  have full : pngSaysStride default default p.info.depth p.stepBytes p.info.w = 1 + (p.info.w * p.bits + 7) / 8 := width pl.kind pl.wide
  obtain ⟨before, all, _, _⟩ := Machine.order c.run
  have hq : m.pass ∈ passes p.info.interlaced := by rw [all]; simp
  have narrow := (pass_bounds hq p.info.w p.info.h).1
  have stride' : n.numbers.stride ≤ 1 + (p.info.w * p.bits + 7) / 8 := by
    rw [agree.stride]
    exact Nat.add_le_add_left (Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ narrow) _)) _
  have pair : p.direct = true → n.numbers.stride ≤ 32769 := by
    intro d
    have := Nat.mul_le_mul pl.wide (pl.narrow d)
    omega
  have size := pl.size
  dsimp only at size
  rw [full] at size
  have first : (Runs.slid n p).numbers.out < (Runs.slid n p).numbers.row + (Runs.slid n p).numbers.left := by omega
  have apart : n.numbers.out - n.numbers.row < n.numbers.stride ∨ n.numbers.stride ≤ 32769 ∧ (n.numbers.out - n.numbers.row < 2 * n.numbers.stride ∨
      n.numbers.out - n.numbers.row < 4 * n.numbers.stride ∧ (n.numbers.out < p.size ∨ 4 * n.numbers.stride ≤ 32768)) :=
    few.2.imp id fun ⟨d, h⟩ => ⟨pair d, h⟩
  refine Nat.lt_min.mpr ⟨first, ?_⟩
  by_cases small : (pngSaysStart default default p.info.w p.info.h p.info.depth p.stepBytes p.info.interlaced.toNat).left < max (1 + (p.info.w * p.bits + 7) / 8) 32768 + 65536 ∧ ¬p.info.interlaced = true
  · -- The window has room for all rows.
    rw [ite_eq_left small] at size
    have plain : p.info.interlaced = false := by simpa using small.2
    obtain ⟨m₀, _, agree₀, _⟩ := begins (any := default) (s := default) (ring := p.ring.toNat) (direct := p.direct.toNat) (interlaced := p.info.interlaced.toNat) pl.wide pl.high pl.some pl.kind
    have budget := agree.budget
    have whole : used p.info.w p.info.h p.bits (passes p.info.interlaced) =
        (pngSaysStart default default p.info.w p.info.h p.info.depth p.stepBytes p.info.interlaced.toNat).left := by
      have := pl.some
      rw [plain]
      simp only [passes, Bool.false_eq_true, ite_false, used, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      simp only [pngSaysStart, Bool.toNat_false, bne_self_eq_false, Bool.false_eq_true, ite_false, Int.natCast_zero, full]
      have few' := stride_small (w := p.info.w) (bits := p.bits) (p := ⟨0, 0, 1, 1⟩) pl.kind.small (by simp [across]; exact pl.wide)
      have is : stride p.info.w p.bits ⟨0, 0, 1, 1⟩ = 1 + (p.info.w * p.bits + 7) / 8 := by simp [stride, across]
      rw [is] at few'
      rw [show 1 + (p.info.w * p.bits + 7) / 8 = 1 + (p.info.w * p.bits + 7) / 8 from rfl, whole pl.high (by omega) few', is]
      congr 1
      simp [lines, across, down]; omega
    have left := agree.left
    omega
  · rw [ite_eq_right small] at size
    omega

theorem Ground.can_call (g : Ground setup f picture cs l i data stop) (going : Going f cs (Runs.planned setup f i) n m parts)
    (low : n.numbers.stride ≤ n.numbers.left) (awaits : n.awaits (Runs.planned setup f i) = true) (image : typeAt f n.at' "IDAT" = true) (less : n.fed < lengthAt f n.at') :
    ∃ goes back n', call f none n (Runs.planned setup f i) goes back = some n' := by
  have pl := g.planned
  obtain ⟨done, c, more, place, joined, fed⟩ := going.place
  have fed := fed (not_done low)
  obtain ⟨data', size, fits, all, names⟩ := Place.data place
  have image' := (names "IDAT" rfl).mpr image
  obtain ⟨given, split'⟩ := Fed.given place fed image' less
  have whole := going.whole place image'
  have room := going.core.room pl low awaits
  obtain ⟨m₁, core₁, _, _, _, _, sum, _, _, _⟩ := going.core.slid
  have small : (slid n (Runs.planned setup f i)).numbers.row + (slid n (Runs.planned setup f i)).numbers.left ≤ 2 ^ 30 := by
    have := (core₁.agree.bounds pl.wide pl.high pl.kind.small).1; omega
  obtain ⟨stop', ok⟩ := g.unchecked
  obtain ⟨last', complete, _, _⟩ := Streams.shown _ _ _ ok
  obtain ⟨k, is⟩ := going.calls.whole (going.inside.choose)
  rw [going.inside.choose_spec] at is
  obtain ⟨_, status⟩ := Streams.before_complete (k := k) complete
  rw [← is] at status
  -- A stream that is complete has all rows.
  have running : n.stream.status = .running := by
    rcases status with h | h
    · exact h
    · exfalso
      have enough := (g.stream going.core.run going.calls going.inside).2.1 (by rw [h]; exact complete)
      have agree := going.core.agree
      rw [Machine.pending, List.length_drop, ← agree.out, ← agree.row, ← agree.left] at enough
      unfold Now.awaits at awaits
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at awaits
      omega
  have rest : (Streams.steps ((join done "IDAT" ++ c.data) ++ join more "IDAT") last' n.stream).status = .complete := by
    rw [whole, is, Streams.steps_steps, Nat.add_comm, ← Streams.steps_steps, Streams.steps_ended _ k (by rw [complete]; decide)]
    exact complete
  obtain ⟨goes, few, ends⟩ := Streams.goes_far (stop := n.stream.to + (min ((slid n (Runs.planned setup f i)).numbers.row + (slid n (Runs.planned setup f i)).numbers.left) (Runs.planned setup f i).size - (slid n (Runs.planned setup f i)).numbers.out))
    last' running (by omega) rest
  have fine : ¬((Streams.steps (join done "IDAT" ++ c.data) goes n.stream).status = .short ∨
      min ((slid n (Runs.planned setup f i)).numbers.row + (slid n (Runs.planned setup f i)).numbers.left) (Runs.planned setup f i).size + 305 <
        (slid n (Runs.planned setup f i)).numbers.out + ((Streams.steps (join done "IDAT" ++ c.data) goes n.stream).to - n.stream.to)) := by
    rintro (h | h)
    · rcases ends with ⟨e, _⟩ | e | ⟨e, _⟩ <;> rw [h] at e <;> cases e
    · omega
  have wrong : (Streams.steps (join done "IDAT" ++ c.data) goes n.stream).status ≠ .wrong := by
    intro h
    rcases ends with ⟨e, _⟩ | e | ⟨e, _⟩ <;> rw [h] at e <;> cases e
  have start (back : Option Nat) := call_is (f := f) (n := n) (p := Runs.planned setup f i) goes back
  rw [all] at start
  dsimp only at start
  rw [given] at start
  simp only [ite_eq_right (not_not_intro (show n.numbers.stride ≤ n.numbers.left ∧ n.awaits (Runs.planned setup f i) = true ∧ typeAt f n.at' "IDAT" = true ∧ n.fed < lengthAt f n.at' from ⟨low, awaits, image, less⟩)),
    ite_eq_right fine, ite_eq_right wrong] at start
  rcases ends with ⟨runs, enough⟩ | over | ⟨runs, _, short⟩
  · have more : (Streams.steps (join done "IDAT" ++ c.data) goes n.stream).status ≠ .complete := by rw [runs]; decide
    have full : ¬(pngSaysReceive default default (slid n (Runs.planned setup f i)).numbers ((Streams.steps (join done "IDAT" ++ c.data) goes n.stream).to - n.stream.to)).out <
        min ((slid n (Runs.planned setup f i)).numbers.row + (slid n (Runs.planned setup f i)).numbers.left) (Runs.planned setup f i).size := by
      change ¬((slid n (Runs.planned setup f i)).numbers.out + _) % 2 ^ 32 < _
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    have is := start none
    rw [ite_eq_right more] at is
    dsimp only at is
    rw [ite_eq_right full] at is
    exact ⟨goes, none, _, is⟩
  · exact ⟨goes, none, _, by rw [start none, ite_eq_left over]⟩
  · have more : (Streams.steps (join done "IDAT" ++ c.data) goes n.stream).status ≠ .complete := by rw [runs]; decide
    have waits : ¬(¬Runs.more f none n = true ∧ ((Streams.steps (join done "IDAT" ++ c.data) goes n.stream).to ≠ (Streams.steps (join done "IDAT" ++ c.data) goes n.stream).to ∨
        (Streams.steps (join done "IDAT" ++ c.data) goes n.stream).status ≠ .running ∨
        (Streams.step (join done "IDAT" ++ c.data) (Streams.steps (join done "IDAT" ++ c.data) goes n.stream)).status ≠ .short)) := by
      rintro ⟨_, h | h | h⟩
      · exact h rfl
      · exact h runs
      · exact h short
    have is := start (some 0)
    rw [ite_eq_right more] at is
    dsimp only [Streams.steps] at is
    exact ⟨goes, some 0, _, is.trans (if_neg waits)⟩

theorem Ground.goes_on (g : Ground setup f picture cs l i data stop) (going : Going f cs (Runs.planned setup f i) n m parts) :
    ∃ c n', next setup f none n c = some n' := by
  have pl := g.planned
  have core := going.core
  have agree := core.agree
  obtain ⟨sums, size, pos, inside, _⟩ := agree.bounds pl.wide pl.high pl.kind.small
  obtain ⟨y, newest, waiting, again⟩ := ring_small pl.high agree.tall core.run
  rw [← agree.newest] at newest; rw [← agree.waiting] at waiting; rw [← agree.again] at again
  have small : n.numbers.out < 2 ^ 32 := by have := core.few; have := core.length; omega
  have chunk (cond : n.done (Runs.planned setup f i) none = true ∨ (n.numbers.stride ≤ n.numbers.left ∧ n.awaits (Runs.planned setup f i) = true ∧
      (typeAt f n.at' "IDAT" = true → n.fed = min (lengthAt f n.at') (f.size - (n.at' + 8))))) : ∃ c n', next setup f none n c = some n' := by
    refine ⟨.chunk, ?_⟩
    simp only [next, core.stage]
    unfold Runs.behind
    dsimp only
    rw [ite_eq_right (not_not_intro cond)]
    simp only [reduceCtorEq, false_and, ite_false]
    split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩
  have empties (ring : (Runs.planned setup f i).ring = true) (some' : n.numbers.waiting + n.numbers.again ≠ 0) : ∃ c n', next setup f none n c = some n' := by
    refine ⟨.take, ?_⟩
    simp only [next, core.stage]
    unfold take
    dsimp only
    rw [ite_eq_right (by simp [ring]; omega)]
    exact ⟨_, rfl⟩
  by_cases finished : n.done (Runs.planned setup f i) none = true
  · exact chunk (.inl finished)
  by_cases low : n.numbers.stride ≤ n.numbers.left
  · by_cases awaits : n.awaits (Runs.planned setup f i) = true
    · by_cases more : typeAt f n.at' "IDAT" = true ∧ n.fed < lengthAt f n.at'
      · obtain ⟨goes, back, n', ok⟩ := g.can_call going low awaits more.1 more.2
        exact ⟨.call goes back, n', by simp only [next, core.stage]; exact ok⟩
      · obtain ⟨done, c, more', place, _, fed⟩ := going.place
        obtain ⟨_, size', _, all, _⟩ := Place.data place
        refine chunk (.inr ⟨low, awaits, fun image => ?_⟩)
        rw [all]
        have : n.fed ≤ c.data.size := by
          rcases fed (not_done low) with ⟨_, h, _⟩ | ⟨_, _, h, _⟩ <;> omega
        have : ¬n.fed < lengthAt f n.at' := fun h => more ⟨image, h⟩
        omega
    · -- A row is there. If the ring has no room for it, somebody takes the others first.
      have there : n.numbers.stride ≤ n.numbers.out - n.numbers.row := by
        unfold Now.awaits at awaits
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at awaits
        exact awaits.1.1
      by_cases full : (Runs.planned setup f i).ring = true ∧ (n.numbers.again ≠ 0 ∨ n.numbers.waiting ≠ 0 ∧ 8 ≤ n.numbers.newest + 1)
      · exact empties full.1 (by omega)
      · refine ⟨.decode 1, ?_⟩
        simp only [next, core.stage]
        have none' : n.numbers.again = 0 := by
          cases ring : (Runs.planned setup f i).ring
          · obtain ⟨_, _, _, _, _, _, g'⟩ := Machine.good core.run
            have storage := g'.storage
            simp only [Machine.Storage, ring, Bool.not_false, ite_true] at storage
            rw [agree.again]; exact storage.1.1.2.1
          · exact Classical.byContradiction fun h => full ⟨ring, .inl h⟩
        have may : pngSaysMayDecode default default n.numbers 1 (Runs.planned setup f i).direct.toNat (Runs.planned setup f i).ring.toNat ≠ 0 := by
          simp only [pngSaysMayDecode, pngSaysBytes, ne_zero, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', bne_eq_false_iff_eq, beq_iff_eq, bne_iff_ne]
          refine ⟨⟨⟨⟨none', .inl trivial⟩, ?_⟩, ?_⟩, ?_⟩
          · cases ring : (Runs.planned setup f i).ring
            · left; left; simp
            · by_cases w : n.numbers.waiting = 0
              · left; right; exact w
              · right
                have : ¬8 ≤ n.numbers.newest + 1 := fun h => full ⟨ring, .inr ⟨w, h⟩⟩
                omega
          · simp; omega
          · simp; omega
        unfold Runs.decode
        rw [ite_eq_right may]
        exact ⟨_, rfl⟩
  · -- The pass is over.
    have zero := core.left_zero (by rw [← agree.left, ← agree.stride]; omega)
    have ring : (Runs.planned setup f i).ring = true := by
      apply Classical.byContradiction
      intro no
      exact finished (core.done_of zero fun h => absurd h no)
    by_cases some' : n.numbers.waiting + n.numbers.again ≠ 0
    · exact empties ring some'
    · have w : n.numbers.waiting = 0 := by omega
      have a : n.numbers.again = 0 := by omega
      have lace : (Runs.planned setup f i).info.interlaced = true ∧ n.numbers.pass ≠ 6 := by
        apply Classical.byContradiction
        intro no
        exact finished (core.done_of zero fun _ => ⟨by rw [← agree.waiting]; exact w, by rw [← agree.again]; exact a, fun h => Classical.byContradiction fun p => no ⟨h, p⟩⟩)
      refine ⟨.next, ?_⟩
      simp only [next, core.stage]
      unfold advance
      have may : pngSaysMayNext default default n.numbers (Runs.planned setup f i).info.interlaced.toNat ≠ 0 := by
        have six := agree.pass
        have left := agree.left
        simp only [pngSaysMayNext, ne_zero, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true', bne_eq_false_iff_eq]
        exact ⟨⟨⟨⟨by simp [lace.1], by omega⟩, w⟩, a⟩, by omega⟩
      rw [ite_eq_right may]
      exact ⟨_, rfl⟩

/- ---- The measure ---- -/

/-- How far the reader still has to go. The first number counts the most. -/
def ahead (f data : File) (n : Now) : Nat × Nat × Nat × Nat × Nat × Nat × Nat :=
  (match n.stage with | .front _ => 2 | .rows _ => 1 | .over _ => 0,
    f.size - n.at', 7 - n.numbers.pass, n.numbers.left, f.size - n.fed, data.size - (n.numbers.gone + n.numbers.out), n.numbers.waiting + n.numbers.again)

abbrev Less : (Nat × Nat × Nat × Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat × Nat × Nat × Nat) → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))))))

theorem less_ends : WellFounded Less := by
  have nat : WellFounded (fun a b : Nat => a < b) := Nat.lt_wfRel.wf
  exact (Prod.lex ⟨_, nat⟩ (Prod.lex ⟨_, nat⟩ (Prod.lex ⟨_, nat⟩ (Prod.lex ⟨_, nat⟩ (Prod.lex ⟨_, nat⟩ (Prod.lex ⟨_, nat⟩ ⟨_, nat⟩)))))).wf

theorem less_of {a b c d e g h a' b' c' d' e' g' h' : Nat}
    (some : a' < a ∨ a' = a ∧ (b' < b ∨ b' = b ∧ (c' < c ∨ c' = c ∧ (d' < d ∨ d' = d ∧ (e' < e ∨ e' = e ∧ (g' < g ∨ g' = g ∧ h' < h)))))) :
    Less (a', b', c', d', e', g', h') (a, b, c, d, e, g, h) := by
  rcases some with x | ⟨rfl, x | ⟨rfl, x | ⟨rfl, x | ⟨rfl, x | ⟨rfl, x | ⟨rfl, x⟩⟩⟩⟩⟩⟩
  · exact .left _ _ x
  · exact .right _ (.left _ _ x)
  · exact .right _ (.right _ (.left _ _ x))
  · exact .right _ (.right _ (.right _ (.left _ _ x)))
  · exact .right _ (.right _ (.right _ (.right _ (.left _ _ x))))
  · exact .right _ (.right _ (.right _ (.right _ (.right _ (.left _ _ x)))))
  · exact .right _ (.right _ (.right _ (.right _ (.right _ (.right _ x)))))

/- ---- All together ---- -/

/-- The three kinds of states -/
inductive Good (f : File) (movie : Movie) (picture : Grid Light) (cs : List Chunk) (i : Info) (p : Plan) (n : Now) : Prop where
  | front (h : Fronted f cs i n)
  | rows (m : Machine) (parts : Parts) (h : Going f cs p n m parts)
  | over (o : Outcome) (h : n.stage = .over o) (right : o.right movie picture = true)

theorem more_there {all gone out row left size gone' out' gone'' out'' : Nat} (room : out' < min (row + left) size) (sum : gone' + out' = gone + out)
    (few : gone'' + out'' ≤ all) (more : min (row + left) size ≤ gone'' + out'' - gone' ∨ row + left ≤ gone'' + out'' - gone') :
    all - (gone'' + out'') < all - (gone + out) := by
  rcases more with h | h <;> omega

theorem closer {a b size : Nat} (less : a < b) (most : b ≤ size) : size - b < size - a := by omega

theorem Going.keep {p : Plan} {m' : Machine} (going : Going f cs p n m parts) (core : Core p n' m' parts) (kept : Kept n n') (missing : n.done p none = false) :
    Going f cs p n' m' parts := by
  obtain ⟨a, b, c, d, e, _⟩ := kept
  refine ⟨core, by rw [c, e]; exact going.calls, by rw [c]; exact going.inside, ?_⟩
  obtain ⟨done, ch, more, place, joined, fed⟩ := going.place
  refine ⟨done, ch, more, by rw [a]; exact place, joined, fun _ => ?_⟩
  have fed := fed missing
  unfold Fed Short at *
  rw [a, b, c, d, e]; exact fed

theorem Ground.begins (g : Ground setup f picture cs l i data stop) (b : Begins f cs n.at' i) :
    ∃ m, Going f cs (Runs.planned setup f i) { stage := .rows (Runs.planned setup f i), at' := n.at', numbers := (planOf setup f i).2 } m [] := by
  have pl := g.planned
  obtain ⟨m, run, agree, out, first⟩ := Same.begins (any := default) (s := default) (ring := (Runs.planned setup f i).ring.toNat) (direct := (Runs.planned setup f i).direct.toNat)
    (interlaced := (Runs.planned setup f i).info.interlaced.toNat) pl.wide pl.high pl.some pl.kind
  rw [is_zero, not_zero, not_zero] at run
  rw [not_zero] at agree first
  have agree : Agree (Runs.planned setup f i).info.w (Runs.planned setup f i).info.h (Runs.planned setup f i).bits
      (Runs.planned setup f i).info.interlaced [] (planOf setup f i).2 m := by rw [numbers_is]; exact agree
  have y : m.ring.y = 0 := agree.y.symm
  have sent : m.ring.sent = 0 := by
    obtain ⟨_, _, _, _, _, _, good⟩ := Machine.good run
    have := good.storage.sent; omega
  obtain ⟨done, c, more, place, is, none'⟩ := b.place
  refine ⟨m, ⟨rfl, run, agree, by simp, ?_, fun h => absurd y h, fun k live => absurd y live.1, fun _ => ?_, ?_⟩, .none, ⟨join cs "IDAT", by simp⟩, done, c, more, place, ?_, fun _ => ?_⟩
  · dsimp only
    rw [agree.data]; simp
  · have number : (planOf setup f i).2.pass = if ((i.interlaced.toNat : Int) != 0) = true then 0 else 6 := by rw [numbers_is]; rfl
    change m.pass = passOf i (planOf setup f i).2.pass
    rw [number]
    change passes i.interlaced = _ at first
    unfold passOf
    cases lace : i.interlaced <;> rw [lace] at first <;> simp only [passes, Bool.false_eq_true, ite_true, ite_false, List.cons.injEq] at first <;> exact first.1.symm
  · refine ⟨fun e he => (List.not_mem_nil he).elim, ?_, fun _ r hr => by rw [out] at hr; cases hr⟩
    rw [sent]
    split
    · rfl
    · split <;> rfl
  · have order := g.order
    unfold ordered at order
    obtain ⟨_, order⟩ := rule_ok.mp order
    obtain ⟨_, order⟩ := rule_ok.mp order
    obtain ⟨_, order⟩ := rule_ok.mp order
    obtain ⟨between, _⟩ := rule_ok.mp order
    have skip : cs.dropWhile (·.type != "IDAT") = c :: more := by
      rw [place.all, List.dropWhile_append_of_pos (by intro d hd; simpa using none' d hd), List.dropWhile_cons_of_neg (by simp [is])]
    rw [skip] at between
    simpa [Joined, List.all_eq_true] using between
  · refine .inl ⟨rfl, Nat.zero_le _, fun _ => rfl, ?_, .inr ⟨0, rfl, rfl, rfl⟩⟩
    rw [join_none none']; simp

theorem Ground.step (g : Ground setup f picture cs l i data stop) {movie : Movie} (sides : movie.w = i.w ∧ movie.h = i.h) (turn : movie.orientation = turnOf f)
    (good : Good f movie picture cs i (Runs.planned setup f i) n) {c : Choice} (ok : next setup f none n c = some n') :
    Good f movie picture cs i (Runs.planned setup f i) n' ∧ Less (ahead f data n') (ahead f data n) := by
  have pl := g.planned
  cases good with
  | front h =>
    obtain ⟨info, _, _, is, _⟩ := h.here
    have stage : n.stage = .front info := by rw [is]
    simp only [next, stage] at ok
    cases c
    all_goals first
      | (cases ok; done)
      | skip
    have ok : front setup f n info = n' := Option.some.inj ok
    subst ok
    rcases front_step (setup := setup) g.small g.few stage h with ⟨fronted, less, most⟩ | ⟨b, begins⟩
    · refine ⟨.front fronted, ?_⟩
      obtain ⟨_, _, _, is', _⟩ := fronted.here
      have stage' : ∃ j, (front setup f n info).stage = .front j := ⟨_, by rw [is']⟩
      obtain ⟨j, stage'⟩ := stage'
      unfold ahead
      rw [stage, stage']
      exact less_of (.inr ⟨rfl, .inl (by omega)⟩)
    · rw [begins]
      obtain ⟨m, going⟩ := g.begins b
      refine ⟨.rows m [] going, ?_⟩
      unfold ahead
      rw [stage]
      exact less_of (.inl (Nat.lt_succ_self 1))
  | over o h => simp only [next, h] at ok; cases ok
  | rows m parts going =>
    have core := going.core
    have stage := core.stage
    have six := core.agree.pass
    have ahead' : ahead f data n = (1, f.size - n.at', 7 - n.numbers.pass, n.numbers.left, f.size - n.fed, data.size - (n.numbers.gone + n.numbers.out), n.numbers.waiting + n.numbers.again) := by
      unfold ahead; rw [stage]
    have rows (s : n'.stage = .rows (Runs.planned setup f i)) : ahead f data n' =
        (1, f.size - n'.at', 7 - n'.numbers.pass, n'.numbers.left, f.size - n'.fed, data.size - (n'.numbers.gone + n'.numbers.out), n'.numbers.waiting + n'.numbers.again) := by
      unfold ahead; rw [s]
    rw [ahead']
    simp only [next, stage] at ok
    cases c with
    | chunk =>
      rcases g.behind going sides turn ok with ⟨m', parts', going', less, most⟩ | ⟨o, h, right⟩
      · refine ⟨.rows m' parts' going', ?_⟩
        rw [rows going'.core.stage]
        exact less_of (.inr ⟨rfl, .inl (by omega)⟩)
      · refine ⟨.over o h right, ?_⟩
        unfold ahead; rw [h]
        exact less_of (.inl Nat.zero_lt_one)
    | call goes back =>
      have ok : call f none n (Runs.planned setup f i) goes back = some n' := ok
      obtain ⟨stop', un⟩ := g.unchecked
      have low : n.numbers.stride ≤ n.numbers.left ∧ n.awaits (Runs.planned setup f i) = true := by
        rw [call_is] at ok
        dsimp only at ok
        split at ok
        · cases ok
        next h => have h := Classical.not_not.mp h; exact ⟨h.1, h.2.1⟩
      obtain ⟨m', parts', going', at', pass, left, more⟩ := going.called pl un (fun run calls inside over => (g.stream run calls inside).2.1 over) ok
      refine ⟨.rows m' parts' going', ?_⟩
      rw [rows going'.core.stage, at', pass, left]
      have room := core.room pl low.1 low.2
      obtain ⟨_, _, _, _, _, _, sum, _, _, _⟩ := core.slid
      have size := going'.core.length
      have few := (g.first going'.calls going'.inside).length_le
      rw [size, Array.length_toList] at few
      change _ ≤ data.size at few
      refine less_of (.inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, ?_⟩⟩⟩⟩)
      rcases more with ⟨fed, more⟩ | ⟨fed, most, _⟩
      · exact .inr ⟨by rw [fed], .inl (more_there room sum few more)⟩
      · exact .inl (closer fed most)
    | decode k =>
      obtain ⟨m', core', kept, less, pass, low⟩ := core.decoded pl (g.known_filters going) ok
      refine ⟨.rows m' parts (going.keep core' kept (not_done low)), ?_⟩
      rw [rows core'.stage, kept.at', pass]
      exact less_of (.inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, .inl less⟩⟩⟩)
    | copy =>
      obtain ⟨m', core', kept, less, pass, low⟩ := core.copied pl ok
      refine ⟨.rows m' parts (going.keep core' kept (not_done low)), ?_⟩
      rw [rows core'.stage, kept.at', pass]
      exact less_of (.inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, .inl less⟩⟩⟩)
    | take =>
      obtain ⟨m', core', kept, left, pass, less, ring⟩ := core.emptied ok
      have missing : n.done (Runs.planned setup f i) none = false := by
        cases h : n.done (Runs.planned setup f i) none with
        | false => rfl
        | true =>
          have := (done_means core h).2 ring
          rw [core.agree.waiting, core.agree.again] at less; omega
      refine ⟨.rows m' parts (going.keep core' kept missing), ?_⟩
      rw [rows core'.stage, kept.at', pass, left, kept.fed, kept.bytes]
      exact less_of (.inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, .inr ⟨rfl, less⟩⟩⟩⟩⟩⟩)
    | next =>
      obtain ⟨m', core', kept, pass, low, lace⟩ := core.advanced pl ok
      have missing : n.done (Runs.planned setup f i) none = false := by
        cases h : n.done (Runs.planned setup f i) none with
        | false => rfl
        | true => have := ((done_means core h).2 (places _ lace)).2.2 lace; omega
      refine ⟨.rows m' parts (going.keep core' kept missing), ?_⟩
      rw [rows core'.stage, kept.at', pass]
      exact less_of (.inr ⟨rfl, .inr ⟨rfl, .inl (by omega)⟩⟩)

/-- The orientation is that of the definition. -/
theorem turn_right {movie : Movie} (small : f.size ≤ 8 * 2 ^ 20) (ok : readPng f = .ok movie) (all : chunks f f.size 8 = .ok cs) : movie.orientation = turnOf f := by
  obtain ⟨_, _, meant⟩ := image_there ok all
  rw [meant, turnOf, turn_said default default default default (by omega), orientation_found all (few all)]
  cases find cs "eXIf" with
  | none => rfl
  | some data =>
    have least : 1 ≤ orientation data := least _
    simp only [Option.map_some, Option.getD_some, number_same]
    omega

theorem statement : Statement := by
  intro setup f movie picture right ok one cover small wide high few
  obtain ⟨cs, l, i, s⟩ := single ok one cover wide high
  have steps : movie.steps.length = 1 := by simpa using congrArg List.length one
  have few : i.w * i.h ≤ 12000000 := by
    rw [s.sides.1, s.sides.2] at few
    simpa [Movie.sure, s.kind, steps, cover] using few
  obtain ⟨data, stop, inflated⟩ : ∃ data stop, inflate (join cs "IDAT") 0 = .ok (data, stop) := by
    have image := s.image
    rw [Look.image, ReadFacts.bind_ok] at image
    obtain ⟨⟨data, stop⟩, eq, _⟩ := image
    exact ⟨data, stop, eq⟩
  have start : Fronted f cs i {} := ⟨none, [], cs, rfl, ⟨rfl, f.size, s.all⟩, fun _ h => (List.not_mem_nil h).elim, s.reads⟩
  -- What the walk over the chunks shows about the samples, holds for all of the picture.
  have known : Steady i ∧ (i.type = 3 → i.entries ≠ 0) := reads_steady s.reads
  have g : Ground setup f picture cs l i data stop := ⟨right, small, s.all, s.order, s.image, inflated, s.shows, s.known, known.1, known.2, few, s.sides.1 ▸ wide, s.sides.2 ▸ high⟩
  have turn := turn_right small ok s.all
  have good {n : Now} (r : Reaches setup f none n) : Good f movie picture cs i (Runs.planned setup f i) n := by
    induction r with
    | start => exact .front start
    | go _ c goes ih => exact (g.step s.sides turn ih goes).1
  refine ⟨fun n r => ?_, ?_, fun n o r over => ?_⟩
  · cases good r with
    | front h =>
      obtain ⟨info, _, _, is, _⟩ := h.here
      exact .inr ⟨.chunk, _, by rw [is]; rfl⟩
    | over o h => exact .inl ⟨o, h⟩
    | rows m parts h => exact .inr (g.goes_on h)
  · rintro ⟨run, first, goes⟩
    have there : ∀ k, Reaches setup f none (run k) := by
      intro k
      induction k with
      | zero => rw [first]; exact .start
      | succ k ih => obtain ⟨c, h⟩ := goes k; exact .go ih c h
    have ends : ∀ a, ∀ k, ahead f data (run k) = a → False := by
      intro a
      induction a using less_ends.induction with
      | _ a ih =>
        intro k is
        obtain ⟨c, h⟩ := goes k
        refine ih _ ?_ (k + 1) rfl
        rw [← is]
        exact (g.step s.sides turn (good (there k)) h).2
    exact ends _ 0 rfl
  · cases good r with
    | front h => obtain ⟨info, _, _, is, _⟩ := h.here; rw [is] at over; cases over
    | rows m parts h => rw [h.core.stage] at over; cases over
    | over o' h right => rw [h] at over; cases over; exact right

/-- info: 'Kotsubu.Spec.Png.Runs.statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms statement

end Kotsubu.Spec.Png.Runs
