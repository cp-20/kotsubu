import Spec.JpegLaneGroup

/-! # A splice inside an MCU

A speculative piece numbers its MCUs from its own start. Once two
pieces reach the same bit and part, that counter can be rebased. When
the first list keeps some shared blocks, the second must skip exactly
as many. This gives the chain used by Chain.coefficients and the same
predictors and final bit as taking the whole suffix from the second
list, even if a component occurs more than once in the overlap. -/

namespace Kotsubu.Spec.Jpeg.WalkFollowed.Parallel

open TablesSame
open Broken (Scanned)

variable {o : Order} {f : File} {input : Nat → Nat} {pos : Nat} {buf : ScanFollowed.Any}
  {p q r s : Point} {a b : Block} {bs cs earlier : List Block}

theorem Chain.rebase (h : Chain o f input pos p bs q)
    (bit : r.bit = p.bit) (part : r.part = p.part) :
    ∃ z, Chain o f input pos r bs z ∧ z.bit = q.bit ∧ z.part = q.part ∧
      z.units + p.units = q.units + r.units := by
  induction h generalizing r with
  | empty p => exact ⟨r, .empty r, bit, part, Nat.add_comm _ _⟩
  | @step p a bs q entry _ ih =>
    have here : Ready o f input pos r a :=
      { entry with start := bit.trans entry.start, part := part.trans entry.part }
    have next : (a.after o r).bit = (a.after o p).bit ∧
        (a.after o r).part = (a.after o p).part ∧
        (a.after o r).units + p.units = (a.after o p).units + r.units := by
      simp only [Block.after, Point.next, part]
      split <;> dsimp <;> omega
    obtain ⟨z, tail, stop, last, count⟩ := ih next.1 next.2.1
    have := next.2.2
    exact ⟨z, .step here tail, stop, last, by omega⟩

/-- Equality at the seam uses the bytes of the file. The two slots
    need not come from the same buffer or use the same initial sum. -/
theorem Ready.coincide (scan : Scanned o f input buf pos)
    (left : Ready o f input pos p a) (right : Ready o f input pos p b) :
    a.after o p = b.after o p ∧
    (∀ k, (a.trial.square o a.kind).levels k = (b.trial.square o b.kind).levels k) ∧
    (∀ component any w, Block.read o component any w a = Block.read o component any w b) ∧
    ∀ component channel sum, Block.add component channel sum a = Block.add component channel sum b := by
  have x : Complete o a.trial a.kind :=
    ⟨left.kind, Window.alike scan left.loaded, left.finished, left.inside⟩
  have y : Complete o b.trial b.kind :=
    ⟨right.kind, Window.alike scan right.loaded, right.finished, right.inside⟩
  obtain ⟨kind, stop, levels⟩ :=
    meet x y (left.part.symm.trans right.part) (left.start.symm.trans right.start)
  refine ⟨congrArg (Point.next p o.kinds.length) stop, ?_, ?_, ?_⟩
  · intro k
    rw [levels k]
  · intro component any w
    unfold Block.read Trial.take
    rw [stop, levels 0, kind]
  · intro component channel sum
    have same := levels 0
    have d := left.delta
    have e := right.delta
    simp only [Block.add, kind]
    split <;> omega

/-- Keep the earlier list through the overlap and resume the other one
    immediately after it. Only the lengths and start point are shared. -/
theorem Chain.overlap (scan : Scanned o f input buf pos)
    (left : Chain o f input pos p bs q) (right : Chain o f input pos p cs r)
    (enough : bs.length ≤ cs.length) :
    let splice := bs ++ cs.drop bs.length
    Chain o f input pos p splice r ∧
    (∀ component any w, splice.foldl (Block.read o component any) w =
      cs.foldl (Block.read o component any) w) ∧
    ∀ component channel sum, splice.foldl (Block.add component channel) sum =
      cs.foldl (Block.add component channel) sum := by
  induction left generalizing cs with
  | empty => exact ⟨right, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | @step p a bs q entry _ ih =>
    cases right with
    | empty => simp at enough
    | @step _ b cs _ other tail =>
      rw [List.length_cons, List.length_cons] at enough
      obtain ⟨next, _, read, add⟩ := Ready.coincide scan entry other
      rw [← next] at tail
      obtain ⟨joined, follows, sums⟩ := ih tail (Nat.le_of_succ_le_succ enough)
      simp only [List.length_cons, List.drop_succ_cons, List.cons_append, List.foldl_cons]
      exact ⟨.step entry joined, fun c v w => by rw [read, follows], fun c k n => by rw [add, sums]⟩

theorem Chain.joined (scan : Scanned o f input buf pos)
    (front : Chain o f input pos s earlier p) (left : Chain o f input pos p bs q)
    {t : Point} (right : Chain o f input pos t cs r)
    (bit : p.bit = t.bit) (part : p.part = t.part) (enough : bs.length ≤ cs.length) :
    ∃ z, Chain o f input pos s (earlier ++ bs ++ cs.drop bs.length) z ∧
      z.bit = r.bit ∧ z.part = r.part ∧ z.units + t.units = r.units + p.units := by
  obtain ⟨z, other, stop, last, count⟩ := right.rebase bit part
  rw [List.append_assoc]
  exact ⟨z, front.append (left.overlap scan other enough).1, stop, last, count⟩

theorem Chain.split (h : Chain o f input pos p bs q) (n : Nat) :
    ∃ z, Chain o f input pos p (bs.take n) z ∧ Chain o f input pos z (bs.drop n) q := by
  induction h generalizing n with
  | empty p => exact ⟨p, by simp; exact .empty _, by simp; exact .empty _⟩
  | @step p a bs q entry tail ih =>
    cases n with
    | zero => exact ⟨p, .empty _, .step entry tail⟩
    | succ n =>
      obtain ⟨z, front, back⟩ := ih n
      exact ⟨z, .step entry front, back⟩

theorem Chain.part_lt (h : Chain o f input pos p bs q) (start : p.part < o.kinds.length) :
    q.part < o.kinds.length := by
  induction h with
  | empty => exact start
  | @step p a bs q _ _ ih =>
    apply ih
    unfold Block.after Point.next
    split <;> dsimp <;> omega

/-- If the span array is full, or the following piece ends too soon,
    only the MCUs that were handed on count. The byte reader must resume
    at the bit of that prefix, including for a prefix of length zero. -/
theorem Chain.delivered (h : Chain o f input pos p bs q) (base : p.part = 0)
    (parts : 0 < o.kinds.length) (n : Nat) (fit : n * o.kinds.length ≤ bs.length) :
    ∃ z, Chain o f input pos p (bs.take (n * o.kinds.length)) z ∧
      Chain o f input pos z (bs.drop (n * o.kinds.length)) q ∧
      z.part = 0 ∧ z.units = p.units + n := by
  obtain ⟨z, front, back⟩ := h.split (n * o.kinds.length)
  have len := front.length
  have lt := front.part_lt (by omega)
  rw [List.length_take, Nat.min_eq_left fit, base, Nat.add_zero, ← Nat.add_mul] at len
  have rem := congrArg (fun x => x % o.kinds.length) len
  rw [Nat.mul_mod_left, Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt lt,
    Nat.zero_add, Nat.mod_eq_of_lt lt] at rem
  rw [← rem, Nat.add_zero] at len
  exact ⟨z, front, back, rem.symm, Nat.eq_of_mul_eq_mul_right parts len.symm⟩

/-- The suffix, including a partial MCU, does not take part in the
    predictor updates or advance the point of resumption. -/
theorem Chain.delivered_group {component : Nat → Nat} {any : Any} {w : State}
    {final : Array Squares} {x y done : Int} {j : Nat} {t : ScanFollowed.State}
    (chain : Chain o f input pos p bs q) (base : p.part = 0)
    (parts : 0 < o.kinds.length) (n : Nat) (fit : n * o.kinds.length ≤ bs.length)
    (right : o.Right final) (numbers : Numbers o component)
    (room : x + (p.units + n : Nat) ≤ o.across) (line : y < o.down)
    (left : o.interval = 0 ∨ done + (p.units + n : Nat) ≤ o.interval)
    (here : p.Here x y done w) (path : Path o component any f input buf pos j t w) :
    let sent := bs.take (n * o.kinds.length)
    let next := sent.foldl (Block.read o component any) w
    Path o component any f input buf pos j t next ∧
      next.saidWalk.x = w.saidWalk.x + n ∧ next.saidWalk.part = 0 ∧
      (∀ channel, low next channel = sent.foldl (Block.add component channel) (low w channel)) ∧
      ∃ z, Chain o f input pos z (bs.drop (n * o.kinds.length)) q ∧ next.saidWalk.bit = z.bit := by
  obtain ⟨z, sent, rest, last, count⟩ := chain.delivered base parts n fit
  rw [← count] at room left
  obtain ⟨stop, steps, sums⟩ := sent.group right numbers last room line left here path
  refine ⟨steps, ?_, ?_, sums, z, rest, stop.bit⟩
  · rw [stop.column, here.column, count]
    omega
  · rw [stop.part, last]
    rfl

/-- The first entry in a piece starts an MCU. Its index relative to
    that piece therefore determines the part, regardless of its row. -/
theorem Chain.part_at (h : Chain o f input pos p bs q) (base : p.part = 0)
    (parts : 0 < o.kinds.length) : bs.length % o.kinds.length = q.part := by
  have len := h.length
  have lt := h.part_lt (by omega)
  rw [base, Nat.add_zero] at len
  have rem := congrArg (fun x => x % o.kinds.length) len
  simp only [Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt lt] at rem
  exact rem

/-- lane_meets subtracts two unsigned indices and whole_mcus interprets
    the word as a signed int before taking the C remainder. -/
def wholeDiff (i j parts : Nat) : Bool :=
  decide (Int.tmod (Int.bmod (((i : Int) - j) % 2 ^ 32) (2 ^ 32)) parts = 0)

theorem part_eq {i j k : Nat} (smallI : i < 2 ^ 31) (smallJ : j < 2 ^ 31)
    (met : wholeDiff i j k) : i % k = j % k := by
  have sign : Int.bmod (((i : Int) - j) % 2 ^ 32) (2 ^ 32) = (i : Int) - j := by
    change Int.bmod (((i : Int) - j) % ((2 ^ 32 : Nat) : Int)) (2 ^ 32) = _
    rw [Int.emod_bmod, Int.bmod_eq_of_le] <;> omega
  unfold wholeDiff at met
  rw [decide_eq_true_eq, sign] at met
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod, Int.natCast_emod, Int.emod_eq_emod_iff_emod_sub_eq_zero]
  exact Int.emod_eq_zero_of_dvd (Int.dvd_of_tmod_eq_zero met)

/-- The two pieces can have consumed different numbers of MCUs.
    The equality of block_bit and the signed difference test suffice. -/
theorem Chain.met {before : List Block} {t u : Point}
    (scan : Scanned o f input buf pos)
    (front : Chain o f input pos s earlier p) (left : Chain o f input pos p bs q)
    (guess : Chain o f input pos u before t) (right : Chain o f input pos t cs r)
    (parts : 0 < o.kinds.length) (base : s.part = 0) (first : u.part = 0)
    (seen : earlier.length < 2 ^ 31) (other : before.length < 2 ^ 31)
    (bit : p.bit = t.bit) (met : wholeDiff earlier.length before.length o.kinds.length)
    (enough : bs.length ≤ cs.length) :
    ∃ z, Chain o f input pos s (earlier ++ bs ++ cs.drop bs.length) z ∧
      z.bit = r.bit ∧ z.part = r.part ∧ z.units + t.units = r.units + p.units := by
  have part := part_eq seen other met
  rw [front.part_at base parts, guess.part_at first parts] at part
  exact front.joined scan left right bit part enough

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Chain.joined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chain.joined
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Chain.delivered_group' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Chain.delivered_group
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Chain.met' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chain.met

end Kotsubu.Spec.Jpeg.WalkFollowed.Parallel
