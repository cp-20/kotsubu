import Spec.JpegLaneWalk

/-! # From a list of trial blocks to a group of MCUs

For every piece we need only the entries in the list, the local code
results and the links between successive entries. We can concatenate
pieces at a common bit and part, including in the middle of an MCU.
A group that ends between MCUs and fits before the next boundary can
then be read as a sequence of ordinary steps. Each component can add
its own 16-bit differences independently.
-/

namespace Kotsubu.Spec.Jpeg.WalkFollowed.Parallel

open TablesSame

/-- The MCU number is relative to the beginning of the group. -/
structure Point where
  bit : Nat
  part : Nat
  units : Nat

def Point.next (p : Point) (parts stop : Nat) : Point :=
  if p.part + 1 < parts then ⟨stop, p.part + 1, p.units⟩ else ⟨stop, 0, p.units + 1⟩

structure Point.Here (p : Point) (x y done : Int) (w : State) : Prop where
  live : w.saidWalk.status = 0
  bit : w.saidWalk.bit = p.bit
  part : w.saidWalk.part = p.part
  column : w.saidWalk.x = x + p.units
  row : w.saidWalk.y = y
  left : w.saidWalk.done = done + p.units

/-- A number in the list and the difference handed to store_firsts. -/
structure Block where
  trial : Trial
  kind : Nat
  change : Int

def Block.after (b : Block) (o : Order) (p : Point) : Point :=
  p.next o.kinds.length (b.trial.endBit o b.kind)

def Block.read (o : Order) (component : Nat → Nat) (any : Any) (w : State) (b : Block) : State :=
  b.trial.take o component any w b.kind

def Block.add (component : Nat → Nat) (channel : Nat) (sum : Int) (b : Block) : Int :=
  if channel = component b.kind then (sum + b.change) % 2 ^ 16 else sum

def low (w : State) (channel : Nat) : Int := (w.saidWalk.sum channel : Int) % 2 ^ 16

/-- A record of this particular block. There is no initial predictor
    here, nor any reference to the state of the ordered walk. -/
structure Ready (o : Order) (f : File) (input : Nat → Nat) (pos : Nat) (p : Point) (b : Block) : Prop where
  loaded : b.trial.window.Loaded f input pos
  fit : b.trial.window.skipped + b.trial.window.used < 2 ^ 31
  start : p.bit = b.trial.beginBit
  part : p.part = b.trial.part
  kind : o.kinds[b.trial.part]? = some b.kind
  finished : (b.trial.square o b.kind).status = .complete
  inside : (b.trial.square o b.kind).bit ≤ 8 * b.trial.window.used
  delta : b.change % 2 ^ 16 = (b.trial.square o b.kind).levels 0 % 2 ^ 16

inductive Chain (o : Order) (f : File) (input : Nat → Nat) (pos : Nat) :
    Point → List Block → Point → Prop where
  | empty (p : Point) : Chain o f input pos p [] p
  | step {p b bs q} (entry : Ready o f input pos p b) (tail : Chain o f input pos (b.after o p) bs q) :
      Chain o f input pos p (b :: bs) q

variable {o : Order} {f : File} {input component : Nat → Nat} {pos : Nat} {p q r : Point}
  {b : Block} {bs cs : List Block} {x y done : Int} {w : State} {any : Any}
  {final : Array Squares} {buf : ScanFollowed.Any} {j : Nat} {t : ScanFollowed.State}

theorem Ready.index (h : Ready o f input pos p b) : p.part < o.kinds.length := by
  rw [h.part]
  exact (List.getElem?_eq_some_iff.mp h.kind).choose

theorem Ready.move (h : Ready o f input pos p b) (here : p.Here x y done w) :
    (b.after o p).Here x y done (Block.read o component any w b) := by
  have stop : b.trial.endBit o b.kind < 2 ^ 64 := by
    unfold Trial.endBit
    have := h.inside
    have := h.fit
    omega
  have good : (w.saidWalk.status == 1) = false := by rw [here.live]; rfl
  have part := here.part
  have col := here.column
  have left := here.left
  by_cases more : p.part + 1 < o.kinds.length
  · have test : w.saidWalk.part + 1 < (o.kinds.length : Int) := by omega
    simp only [Block.after, Point.next, more, ite_true, Block.read, Trial.take, jpegSaysNext, good,
      Bool.false_eq_true, ite_false, decide_eq_true test, Nat.mod_eq_of_lt stop]
    exact ⟨here.live, rfl, by dsimp; omega, col, here.row, left⟩
  · have test : ¬w.saidWalk.part + 1 < (o.kinds.length : Int) := by omega
    simp only [Block.after, Point.next, more, ite_false, Block.read, Trial.take, jpegSaysNext, good,
      Bool.false_eq_true, decide_eq_false test, Nat.mod_eq_of_lt stop]
    exact ⟨here.live, rfl, rfl, by dsimp; omega, here.row, by dsimp; omega⟩

theorem Ready.sum (h : Ready o f input pos p b) (right : o.Right final)
    (numbers : Numbers o component) (live : w.saidWalk.status = 0) (channel : Nat) :
    low (Block.read o component any w b) channel = Block.add component channel (low w channel) b := by
  have mask : component b.kind &&& 3 = component b.kind := by
    have := numbers.small _ (right.known b.kind (List.mem_of_getElem? h.kind))
    rw [show 3 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have good : (w.saidWalk.status == 1) = false := by rw [live]; rfl
  have delta := h.delta
  unfold low Block.add Block.read Trial.take jpegSaysNext
  simp only [good, Bool.false_eq_true, ite_false, mask]
  split <;> dsimp only <;> split
  all_goals first | rfl | (rename_i eq; rw [eq]; omega)

theorem Chain.append (left : Chain o f input pos p bs q) (right : Chain o f input pos q cs r) :
    Chain o f input pos p (bs ++ cs) r := by
  induction left with
  | empty => exact right
  | step entry _ ih => exact .step entry (ih right)

/-- A splice can neither repeat nor lose an entry, even when it falls
    between two occurrences of the same component. -/
theorem Chain.length (h : Chain o f input pos p bs q) :
    p.units * o.kinds.length + p.part + bs.length = q.units * o.kinds.length + q.part := by
  induction h with
  | empty => simp
  | @step p b bs q entry _ ih =>
    have lt := entry.index
    simp only [List.length_cons]
    unfold Block.after Point.next at ih
    split at ih
    · dsimp at ih
      omega
    · dsimp at ih
      rw [Nat.succ_mul] at ih
      omega

theorem Chain.group (chain : Chain o f input pos p bs q) (right : o.Right final)
    (numbers : Numbers o component) (atEnd : q.part = 0)
    (room : x + q.units ≤ o.across) (line : y < o.down)
    (left : o.interval = 0 ∨ done + q.units ≤ o.interval)
    (here : p.Here x y done w) (path : Path o component any f input buf pos j t w) :
    let next := bs.foldl (Block.read o component any) w
    q.Here x y done next ∧ Path o component any f input buf pos j t next ∧
      ∀ channel, low next channel = bs.foldl (Block.add component channel) (low w channel) := by
  induction chain generalizing w with
  | empty => exact ⟨here, path, fun _ => rfl⟩
  | @step p b bs q entry tail ih =>
    have before : p.units < q.units := by
      have len := (Chain.step entry tail).length
      rw [List.length_cons, atEnd] at len
      apply Nat.lt_of_not_ge
      intro le
      have := Nat.mul_le_mul_right o.kinds.length le
      omega
    have col := here.column
    have row := here.row
    have todo := here.left
    have take : Accepted o f input pos w b.trial b.kind :=
      ⟨entry.loaded, here.bit.trans entry.start, here.part.trans (congrArg Int.ofNat entry.part),
       entry.kind, by omega, by omega, by omega, entry.finished, entry.inside⟩
    obtain ⟨finish, walked, sums⟩ := ih atEnd room left (entry.move here) (.lane path take)
    refine ⟨finish, walked, fun channel => ?_⟩
    rw [List.foldl_cons, List.foldl_cons, ← entry.sum right numbers here.live (any := any)]
    exact sums channel

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Chain.group' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Chain.group

end Kotsubu.Spec.Jpeg.WalkFollowed.Parallel
