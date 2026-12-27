import Spec.PngEndsSame
import Spec.PngRunsCalls

/-! # The reader reads each valid file

The proof of `Reads none` in PngRuns.lean. Whatever the reader does, it stays in one of three states: in front of the image
data (`Fronted`), among the rows (`Going`), or at the end with the right picture. It can always go on, and each step makes a
measure smaller. -/

namespace Kotsubu.Spec.Png.Runs

open Places Followed Same ReadFacts

variable {setup : Setup} {f : File} {picture : Grid Light} {cs : List Chunk} {l : Look} {i : Info} {data : File} {stop : Nat} {n n' : Now} {m : Machine} {parts : Parts}

/- ---- The plan of a valid file ---- -/

theorem Ground.bits (g : Ground setup f picture cs l i data stop) : (planned setup f i).bits = l.header.type.samples * l.header.depth := by
  have := g.shows.sides.2.2.1
  rw [Plan.bits, g.samples]
  change _ * i.depth = _
  rw [this]

/-- The plan without the size of the window, and this size -/
def base (setup : Setup) (f : File) (i : Info) : Plan :=
  let levels := (i.power ⟨i.w, i.h, i.depth, (colorTypes.lookup i.type).elim .gray (·.1), i.interlaced⟩).map fun _ => setup.table i.gamma i.depth
  { info := i, levels, turn := turnOf f, size := 0
    direct := i.depth = 8 && (i.type = 2 || i.type = 6) && levels.isNone
    resizing := (i.w > 512 || i.h > 512) && (setup.resized || turnOf f ≠ 1) }

def sizeFor (q : Plan) : Nat :=
  let start := pngSaysStart default default q.info.w q.info.h q.info.depth q.stepBytes q.info.interlaced.toNat
  let most := max (pngSaysStride default default q.info.depth q.stepBytes q.info.w) 32768 + 65536
  if start.left < most ∧ ¬q.info.interlaced = true then start.left else most

theorem planned_is (setup : Setup) (f : File) (i : Info) : planned setup f i = { base setup f i with size := sizeFor (base setup f i) } := rfl

theorem bytes_is : ∀ (q : Plan) (x : Nat), ({ q with size := x } : Plan).stepBytes = q.stepBytes
  | ⟨_, _, _, _, _, _⟩, _ => rfl

theorem numbers_is (setup : Setup) (f : File) (i : Info) : (planOf setup f i).2 = pngSaysStart default default (planned setup f i).info.w (planned setup f i).info.h
    (planned setup f i).info.depth (planned setup f i).stepBytes (planned setup f i).info.interlaced.toNat := by
  rw [planned_is, bytes_is]; rfl

theorem sized : ∀ (q : Plan) (x : Nat), x = sizeFor q → ({ q with size := x } : Plan).size = sizeFor { q with size := x }
  | ⟨_, _, _, _, _, _⟩, _, is => is

theorem Ground.planned (g : Ground setup f picture cs l i data stop) : Planned (planned setup f i) := by
  have sides := g.steady.sides
  have bits := g.bits
  have depth := g.shows.sides.2.2.1
  have kind := kinds g.known
  refine ⟨sides.2.2.1, sides.2.2.2, ⟨sides.1, sides.2.1⟩, ?_, ?_, fun direct => ?_, ?_⟩
  · change Same.Kind (i.depth : Nat) (((Runs.planned setup f i).bits + 7) / 8 : Nat) (Runs.planned setup f i).bits
    rw [bits, depth]; exact kind
  · change 0 < ((Runs.planned setup f i).bits + 7) / 8
    rw [bits]
    have := kind
    unfold Same.Kind at this
    omega
  · have direct : (i.depth = 8 && (i.type = 2 || i.type = 6) && (Runs.planned setup f i).levels.isNone) = true := direct
    simp only [Bool.and_eq_true, decide_eq_true_eq] at direct
    rw [bits, ← depth, direct.1.1]
    have : l.header.type.samples ≤ 4 := by cases l.header.type <;> decide
    omega
  · rw [planned_is]; exact sized _ _ rfl

theorem Ground.unchecked (g : Ground setup f picture cs l i data stop) : ∃ stop', Spec.unchecked (join cs "IDAT") 0 = .ok (data, stop') := by
  have inflated := g.inflated
  unfold inflate at inflated
  obtain ⟨⟨all, behind⟩, eq, next⟩ := ReadFacts.bind_ok.mp inflated
  obtain ⟨_, _, next⟩ := ReadFacts.bind_ok.mp next
  obtain ⟨_, _, next⟩ := ReadFacts.bind_ok.mp next
  cases next
  exact ⟨behind, eq⟩

/-- What the machine and the decompressor have to do with the definition -/
theorem Ground.stream (g : Ground setup f picture cs l i data stop) {got : File} {s : Streams.State}
    (run : Machine.Run i.w i.h (Runs.planned setup f i).bits (!(Runs.planned setup f i).ring) (Runs.planned setup f i).direct (passes i.interlaced) parts m)
    (calls : Streams.Calls got s parts) (inside : ∃ rest, got ++ rest = join cs "IDAT") :
    (m.finished i.w i.h (Runs.planned setup f i).bits (!(Runs.planned setup f i).ring) →
      (∀ x y, x < i.w → y < i.h → ((m.result (!(Runs.planned setup f i).ring)).filter (writesAt (Runs.planned setup f i).layout x y)).length = 1) ∧
        display (Runs.planned setup f i).layout l (m.result (!(Runs.planned setup f i).ring)) = .pixels picture) ∧
      (s.status = .complete → m.left ≤ m.pending.length) ∧
      (got = join cs "IDAT" → (Streams.step got s).status ≠ .short) := by
  obtain ⟨rest, eq⟩ := inside
  have lace : i.interlaced = l.header.interlaced := g.shows.sides.2.2.2
  have layout : (Runs.planned setup f i).layout = ⟨i.w, i.h, l.header.interlaced, (Runs.planned setup f i).resizing⟩ := by
    rw [← lace]; rfl
  rw [layout]
  rw [g.bits] at run ⊢
  rw [lace] at run
  obtain ⟨pixels, status⟩ := Machine.from_stream (Runs.planned setup f i).resizing (by rw [eq]; exact g.inflated) (by rw [eq]; exact g.image) calls run
  refine ⟨pixels, fun over => ?_, fun all short => ?_⟩
  · rcases status with ⟨_, enough⟩ | ⟨runs, _⟩
    · exact enough
    · rw [over] at runs; cases runs
  · have none' : rest = .empty := by
      have size := congrArg ByteArray.size eq
      rw [ByteArray.size_append, all] at size
      exact ByteArray.size_eq_zero_iff.mp (by omega)
    rcases status with ⟨over, _⟩ | ⟨_, next⟩
    · rw [Streams.step, ite_eq_left (by rw [over]; decide), over] at short; cases short
    · rcases next none' with h | h <;> rw [h] at short <;> cases short

/-- The first bytes of the data are those of the calls. -/
theorem Ground.first (g : Ground setup f picture cs l i data stop) {got : File} {s : Streams.State} (calls : Streams.Calls got s parts)
    (inside : ∃ rest, got ++ rest = join cs "IDAT") : parts.flatten <+: data.data.toList := by
  obtain ⟨stop', ok⟩ := g.unchecked
  obtain ⟨rest, eq⟩ := inside
  exact (Streams.calls_statement got rest s parts data _ (by rw [eq]; exact ok) calls).1

theorem Ground.known_filters (g : Ground setup f picture cs l i data stop) (going : Going f cs (Runs.planned setup f i) n m parts) :
    ∀ k, k * stride i.w (Runs.planned setup f i).bits m.pass ≤ m.pending.length → k * stride i.w (Runs.planned setup f i).bits m.pass ≤ m.left →
      ∀ j, j < k → ((m.pending.drop (j * stride i.w (Runs.planned setup f i).bits m.pass)).headD 0).toNat ≤ 4 := by
  intro k there due
  have ok := g.image
  rw [Look.image, ReadFacts.bind_ok] at ok
  obtain ⟨pair, eq, ok⟩ := ok
  rw [g.inflated] at eq
  cases Except.ok.inj eq
  obtain ⟨found, rows, _⟩ := ReadFacts.bind_ok.mp ok
  have run := going.core.run
  have lace : i.interlaced = l.header.interlaced := g.shows.sides.2.2.2
  refine Machine.filters run (g.first going.calls going.inside) (found := found) ?_ there due
  change allRows _ i.w i.h (Runs.planned setup f i).bits (passes i.interlaced) 0 = _
  rw [g.bits, lace]; exact rows

/- ---- The end ---- -/

theorem done_means {p : Plan} (c : Core p n m parts) (done : n.done p none = true) :
    m.left = 0 ∧ (p.ring = true → m.ring.waiting = 0 ∧ m.ring.again = 0 ∧ (p.info.interlaced = true → n.numbers.pass = 6)) := by
  have agree := c.agree
  have done : pngSaysDone default default n.numbers p.ring.toNat p.info.interlaced.toNat ≠ 0 := by simpa [Now.done] using done
  obtain ⟨low, rest⟩ := is_done done
  have zero := c.left_zero (by rw [← agree.left, ← agree.stride]; exact low)
  refine ⟨zero, fun ring => ?_⟩
  have left := agree.left
  rcases rest with h | h | ⟨a, b, h⟩
  · rw [ring] at h; cases h
  · omega
  · refine ⟨by rw [← agree.waiting]; exact a, by rw [← agree.again]; exact b, fun lace => ?_⟩
    rcases h with h | h
    · rw [lace] at h; cases h
    · exact h

theorem finished_of {p : Plan} (c : Core p n m parts) (done : n.done p none = true) : m.finished p.info.w p.info.h p.bits (!p.ring) := by
  have done : pngSaysDone default default n.numbers p.ring.toNat p.info.interlaced.toNat ≠ 0 := by simpa [Now.done] using done
  have run := c.run; have agree := c.agree
  rw [← is_zero, ← not_zero p.direct, ← not_zero p.info.interlaced] at run
  rw [← not_zero p.info.interlaced] at agree
  have := finishes (places' p) run agree done
  rwa [is_zero] at this

theorem rest_is (p : Plan) (n : Now) : n.rest p =
    if p.resizing = true then if p.info.interlaced = true ∧ p.info.h % 2 = 1 then [(p.info.h - 1, (List.range p.info.w).map (n.canvas (p.info.h - 1)))] else []
    else (List.range p.info.h).map fun y => if p.info.interlaced = true then (y, (List.range p.info.w).map (n.canvas y)) else (y, (n.slots y).map some) := rfl

/-- At the end, all rows are there in their order, and each of them has all of its pixels. -/
theorem rows_there {p : Plan} (pl : Planned p) (c : Core p n m parts) (done : n.done p none = true)
    (one : ∀ x y, x < p.info.w → y < p.info.h → ((m.result (!p.ring)).filter (writesAt p.layout x y)).length = 1) :
    (n.handed ++ n.rest p).map (·.1) = List.range p.info.h ∧ ∀ e ∈ n.handed ++ n.rest p, Has p (m.result (!p.ring)) e.1 e.2 := by
  obtain ⟨zero, empty⟩ := done_means c done
  obtain ⟨_, none', _⟩ := finished_of c done
  obtain ⟨spare, r, _, _, earlier, expected, g⟩ := Machine.good c.run
  have complete : lines p.info.w p.info.h m.pass = m.ring.y := by
    have left := g.left
    rw [zero] at left
    have := (Nat.mul_eq_zero.mp left.symm).resolve_right (Nat.ne_of_gt (Machine.stride_pos _ _ _))
    have := g.inside; omega
  obtain ⟨before, all, sorts, _⟩ := Machine.order c.run
  have some := pl.some
  have count := c.taken.count
  have hit (x y : Nat) (hx : x < p.info.w) (hy : y < p.info.h) : ∃ r ∈ m.result (!p.ring), writesAt p.layout x y r = true := by
    obtain ⟨r, only⟩ := List.length_eq_one_iff.mp (one x y hx hy)
    have : r ∈ (m.result (!p.ring)).filter (writesAt p.layout x y) := by rw [only]; exact List.mem_singleton_self r
    exact ⟨r, List.mem_filter.mp this⟩
  by_cases lace : p.info.interlaced = true
  · -- An interlaced picture is on the canvas, or only its even rows are.
    have ring := places p lace
    have result : m.result (!p.ring) = m.out := by simp [Machine.result, ring]
    rw [result] at hit ⊢
    rw [ite_eq_right (by simp [lace])] at count
    have sent : m.ring.sent = m.ring.y := by
      have := (c.counts.1 ring).1; have := empty ring; omega
    have inPasses : ∀ r ∈ m.out, r.1.1 ∈ passes p.info.interlaced := by
      intro r hr
      rw [all]
      rcases sorts r hr with ⟨is, _⟩ | old
      · rw [is]; simp
      · simp [old]
    by_cases resizing : p.resizing = true
    · have half : n.handed.map (·.1) = List.range (2 * (p.info.h / 2)) := by
        rw [count]
        have odd : down p.info.h last = p.info.h / 2 := by unfold down last; dsimp only; omega
        have wide : across p.info.w last = p.info.w := by unfold across last; dsimp only; omega
        have lines' : lines p.info.w p.info.h last = p.info.h / 2 := by unfold lines; rw [wide, ite_eq_right (by omega), odd]
        by_cases is : m.pass = last
        · rw [ite_eq_left ⟨resizing, is⟩, sent, ← complete, is, lines']
        · rw [ite_eq_right (fun h => is h.2)]
          have six := (empty ring).2.2 lace
          obtain ⟨skipped, order, without⟩ := c.agree.later
          have there : last ∈ m.later := by
            have isPass : m.pass ∈ passes p.info.interlaced := by rw [all]; simp
            have lastPass : last ∈ passes p.info.interlaced := by rw [lace]; decide
            rw [all] at lastPass
            rcases List.mem_append.mp lastPass with old | h
            · exfalso
              -- No pass comes behind the last one.
              obtain ⟨a, b, split⟩ := List.append_of_mem old
              rw [split, List.append_assoc, List.cons_append, lace] at all
              have := last_ends all
              simp at this
            · rcases List.mem_cons.mp h with h | h
              · exact absurd h.symm is
              · exact h
          have := none' _ there
          rw [lines'] at this
          rw [this]
      have even (y : Nat) (hy : y < p.info.h) (two : y % 2 = 0) : Has p m.out y ((List.range p.info.w).map (n.canvas y)) :=
        has_canvas c.taken lace hy fun x hx => by
          obtain ⟨r, hr, hits⟩ := hit x y hx hy
          exact ⟨r, hr, hits, fun _ => even_row lace hx hy (inPasses r hr) two hits⟩
      rw [rest_is, ite_eq_left resizing]
      by_cases odd : p.info.h % 2 = 1
      · rw [ite_eq_left ⟨lace, odd⟩]
        refine ⟨?_, fun e he => ?_⟩
        · rw [List.map_append, half]
          simp only [List.map_cons, List.map_nil]
          rw [show p.info.h - 1 = 2 * (p.info.h / 2) by omega, ← List.range_succ]
          congr 1; omega
        · rcases List.mem_append.mp he with old | new
          · exact c.taken.handed e old
          · rw [List.mem_singleton.mp new]; exact even _ (by omega) (by omega)
      · rw [ite_eq_right (fun h => odd h.2), List.append_nil]
        exact ⟨by rw [half]; congr 1; omega, c.taken.handed⟩
    · rw [ite_eq_right (fun h => resizing h.1)] at count
      have nothing : n.handed = [] := by simpa using count
      rw [rest_is, ite_eq_right resizing, nothing, List.nil_append]
      refine ⟨by simp [lace, Function.comp_def], fun e he => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
      have hy := List.mem_range.mp hy
      rw [ite_eq_left lace]
      exact has_canvas c.taken lace hy fun x hx => by
        obtain ⟨r, hr, hits⟩ := hit x y hx hy
        exact ⟨r, hr, hits, fun h => absurd h resizing⟩
  · -- Any other one has only one pass.
    have plain : p.info.interlaced = false := by simpa using lace
    have single : m.pass = ⟨0, 0, 1, 1⟩ := by
      have : m.pass ∈ passes p.info.interlaced := by rw [all]; simp
      rw [plain] at this; simpa [passes] using this
    have high : lines p.info.w p.info.h m.pass = p.info.h := by
      rw [single]; simp [lines, across, down]; omega
    rw [ite_eq_left plain] at count
    by_cases resizing : p.resizing = true
    · have ring : p.ring = true := by simp [Plan.ring, resizing]
      have sent : m.ring.sent = m.ring.y := by
        have := (c.counts.1 ring).1; have := empty ring; omega
      have result : m.result (!p.ring) = m.out := by simp [Machine.result, ring]
      have rest : n.rest p = [] := by rw [rest_is]; simp [resizing, plain]
      rw [result, rest, List.append_nil, count, sent, ← complete, high]
      exact ⟨rfl, c.taken.handed⟩
    · have ring : p.ring = false := by simp [Plan.ring, resizing, plain]
      have storage := g.storage
      simp only [Machine.Storage, ring, Bool.not_false, ite_true] at storage
      obtain ⟨⟨⟨waiting, _, newest⟩, sent⟩, _⟩ := storage
      have nothing : n.handed = [] := by rw [sent] at count; simpa using count
      have result : m.result (!p.ring) = (List.range m.ring.y).map fun i => ((m.pass, i), m.ring.slot i) := by simp [Machine.result, ring]
      rw [rest_is, ite_eq_right resizing, nothing, List.nil_append]
      refine ⟨by simp [plain, Function.comp_def], fun e he => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
      have hy := List.mem_range.mp hy
      have rows : m.ring.y = p.info.h := by omega
      rw [ite_eq_right lace]
      have live : Live m.ring y := by
        rw [ite_eq_right (by omega)] at newest
        exact ⟨by omega, by omega, .inl (by omega)⟩
      dsimp only
      rw [c.slots y live]
      refine has_plain (j := y) ?_ (by rw [all]; simp) (by rw [single]; exact ⟨rfl, rfl⟩) hy (by rw [single]; simp)
      rw [result]
      exact List.mem_map.mpr ⟨y, List.mem_range.mpr (by omega), rfl⟩

theorem Ground.outcome_right (g : Ground setup f picture cs l i data stop) (going : Going f cs (Runs.planned setup f i) n m parts) {movie : Movie}
    (sides : movie.w = i.w ∧ movie.h = i.h) (turn : movie.orientation = turnOf f) (done : n.done (Runs.planned setup f i) none = true) :
    (outcome (Runs.planned setup f i) none (n.handed ++ n.rest (Runs.planned setup f i))).right movie picture = true := by
  have c := going.core
  obtain ⟨one, same⟩ := (g.stream c.run going.calls going.inside).1 (finished_of c done)
  obtain ⟨numbers, has⟩ := rows_there g.planned c done one
  generalize n.handed ++ n.rest (Runs.planned setup f i) = rows at numbers has
  unfold outcome Outcome.right
  simp only [reduceCtorEq, ite_false, decide_true, Bool.true_and, ne_eq, not_false_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨sides.1.symm, sides.2.symm⟩, turn.symm⟩, by rw [sides.2]; exact numbers⟩, fun ⟨y, row⟩ he => ?_⟩
  have hy : y < i.h := by
    have : y ∈ rows.map (·.1) := List.mem_map.mpr ⟨_, he, rfl⟩
    rw [numbers] at this; exact List.mem_range.mp this
  obtain ⟨size, each⟩ := has _ he
  refine ⟨by rw [sides.1]; exact size, fun ⟨pixel', x⟩ hx => ?_⟩
  have found := List.mem_zipIdx_iff_getElem?.mp hx
  have less : x < i.w := by
    have := (List.getElem?_eq_some_iff.mp found).1
    rw [size] at this; exact this
  obtain ⟨r, hr, hits, value⟩ := each x less
  dsimp only at found value
  rw [found] at value
  cases value
  refine (Bool.and_eq_true _ _).mpr ⟨?_, ?_⟩
  · exact g.pixel_right less hy hr hits (one x y less hy) same
  · by_cases alpha : i.alpha = true
    · by_cases full : (!(Runs.planned setup f i).resizing && rows.all fun (_, row) => row.all fun c => c.all (·.a = 255)) = true
      · have := (Bool.and_eq_true _ _).mp full
        have := List.all_eq_true.mp (List.all_eq_true.mp this.2 _ he) (some (pixel (Runs.planned setup f i) r x)) (List.mem_of_getElem? found)
        simp only [Option.all_some, decide_eq_true_eq] at this
        simp [this]
      · simp only [Bool.or_eq_true]
        left
        have is : (Runs.planned setup f i).info.alpha = true := alpha
        rw [is]
        have turned : ∀ b : Bool, ¬b = true → (true && !b) = true := by decide
        exact turned _ full
    · have := g.stored_solid (by simpa using alpha) r.2 ((x - r.1.1.column) / r.1.1.right)
      simp only [Bool.or_eq_true]
      right
      exact decide_eq_true this

end Kotsubu.Spec.Png.Runs
