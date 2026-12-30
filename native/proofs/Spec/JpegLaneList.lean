import Spec.JpegLaneSplice

/-! # From the numbers in a JPEG lane to a chain of blocks

The lane stores positions in reverse bit order. A number is shared by the
end of one block and the start of the next, including at a splice. Read a
contiguous part of that list with the scan's two table slots. The watched
item, the adjacent sums or lookup result and the escape to a single code
are local observations. No predictor or ordinary scan state occurs in them.
-/

namespace Kotsubu.Spec.Jpeg.WalkFollowed.Parallel

open Places (after bitsAt)

namespace Listed

/-- The two fields differ for records with and without coefficient slots.
    The place uses 19 bits in either case. -/
def place (wide : Bool) (word : Nat) : Nat :=
  word / 2 ^ (if wide then 45 else 24) % 2 ^ 19

def firstPlace : Nat := 8 * 65536 - 1 - 55

def bitOf (wide : Bool) (word : Nat) : Nat :=
  (firstPlace + 2 ^ 32 - place wide word) % 2 ^ 32

theorem position {wide : Bool} {word atBit reverse : Nat}
    (real : atBit + reverse = 8 * 65536 - 64) (mark : reverse + 8 = place wide word) :
    bitOf wide word = atBit := by
  unfold bitOf firstPlace
  rw [← mark]
  omega

theorem round_trip (wide : Bool) (atBit : Nat) (inside : atBit ≤ 8 * (65536 - 512))
    (lower upper : Nat) (fits : lower < 2 ^ (if wide then 45 else 24)) :
    bitOf wide (((upper * 2 ^ 19 + (firstPlace - atBit)) *
      2 ^ (if wide then 45 else 24)) + lower) = atBit := by
  apply position (reverse := (8 * 65536 - 64) - atBit) (by omega)
  cases wide <;> simp only [place, Bool.false_eq_true, ite_false, ite_true, firstPlace] at * <;> omega

/-- The value in a wide record is a running sum, modulo 65536. -/
def totalAt (word : Nat) : Int := (word / 2 ^ 16 % 2 ^ 16 : Nat)

/-- The lookup and sum paths both use the exceptional value to request
    a single DC code. A genuine difference cannot be that large. -/
def unpack (wide : Bool) (word next : Nat) (short : Nat → Int) : Int :=
  if wide then signedLevel (totalAt next - totalAt word)
  else short (word / 2 ^ 48 % 4096)

theorem from_sums {word next : Nat} {change : Int}
    (sum : totalAt next = (totalAt word + change) % 65536)
    (small : -32768 ≤ change ∧ change ≤ 32767) (short : Nat → Int) :
    unpack true word next short = change := by
  simp only [unpack, ite_true, signedLevel, sum]
  omega

theorem from_table (short : Nat → Int) (key high low next : Nat)
    (fits : key < 4096) (clear : low < 2 ^ 48) :
    unpack false ((high * 4096 + key) * 2 ^ 48 + low) next short = short key := by
  simp only [unpack, Bool.false_eq_true, ite_false]
  congr 1
  omega

/-- Later AC steps cannot overwrite the difference at index zero. -/
theorem first_step (ac : Code) (data : File) (s : Places.State) (positive : 0 < s.k) :
    0 < (Places.step ac data s).k ∧ (Places.step ac data s).levels 0 = s.levels 0 := by
  unfold Places.step
  dsimp only
  repeat' first | split | constructor | assumption | rfl
  all_goals grind [Places.set]

def difference (dc : Code) (data : File) (bit : Nat) : Int :=
  let look := bitsAt data bit 16
  let n := Places.length dc look
  let size := Places.value dc look n
  extend (bitsAt data (bit + n) size) size

theorem first (dc ac : Code) (data : File) (bit m : Nat) :
    0 < (after dc ac data 0 bit m).k ∧
    (after dc ac data 0 bit m).levels 0 = difference dc data bit := by
  induction m with
  | zero => simp [after, Places.begin, Places.set, difference]
  | succ m ih =>
    obtain ⟨pos, keep⟩ := first_step ac data _ ih.1
    exact ⟨pos, keep.trans ih.2⟩

structure ListData where
  window : Window
  word : Nat → Nat
  wide : Bool
  slot : Nat → Nat
  dc : Nat → Code
  ac : Nat → Code
  short : Nat → Nat → Int

def ListData.bit (d : ListData) (i : Nat) : Nat :=
  bitOf d.wide (d.word i) + 8 * d.window.skipped

def ListData.read (d : ListData) (i part : Nat) : Places.State :=
  after (d.dc (d.slot part)) (d.ac (d.slot part)) d.window.data 0 (bitOf d.wide (d.word i)) 63

def ListData.shortAt (d : ListData) (i part : Nat) : Int :=
  unpack d.wide (d.word i) (d.word (i + 1)) (d.short (d.slot part))

def ListData.dcAt (d : ListData) (i part : Nat) : Int :=
  difference (d.dc (d.slot part)) d.window.data (bitOf d.wide (d.word i))

theorem ListData.first (d : ListData) (i part : Nat) :
    (d.read i part).levels 0 = d.dcAt i part := by
  unfold ListData.read ListData.dcAt
  generalize 63 = passes
  exact (Listed.first (d.dc (d.slot part)) (d.ac (d.slot part)) d.window.data
    (bitOf d.wide (d.word i)) passes).2

/-- The result retained by says_item. The second alternative is the
    separate failure indication, even if a lane speculated past the data. -/
def Recorded (wide : Bool) (word next beginMark endMark : Nat) (status : Places.Status) : Prop :=
  (status = .complete ∧ beginMark + 8 = place wide word ∧ endMark + 8 = place wide next) ∨
    status = .wrong ∨ endMark > 8 * 65536 - 64

/-- What the table step put in a number. A short entry can be a
    difference or the distinguished value for a second lookup. -/
inductive Stored (d : ListData) (i part : Nat) : Prop where
  | wide (has : d.wide) (add : Int) (room : -32768 ≤ add ∧ add ≤ 32767)
      (sum : totalAt (d.word (i + 1)) = (totalAt (d.word i) + add) % 65536)
      (answer : add = -32768 ∨ add = d.dcAt i part)
  | narrow (no : d.wide = false) (key high low : Nat) (fits : key < 4096) (clear : low < 2 ^ 48)
      (seen : d.word i = (high * 4096 + key) * 2 ^ 48 + low)
      (answer : d.short (d.slot part) key = -32768 ∨ d.short (d.slot part) key = d.dcAt i part)

theorem Stored.lookup {d : ListData} {i part : Nat} (stored : Stored d i part)
    (short : d.shortAt i part ≠ -32768) : d.shortAt i part = d.dcAt i part := by
  have either : d.shortAt i part = -32768 ∨ d.shortAt i part = d.dcAt i part := by
    cases stored with
    | wide has add room sum answer =>
      rw [ListData.shortAt, has, from_sums sum room]
      exact answer
    | narrow no key high low fits clear seen answer =>
      rw [ListData.shortAt, no, seen, from_table _ _ _ _ _ fits clear]
      exact answer
  exact either.resolve_left short

/-- What was recorded at this index, before checking the speculative
    block. The chosen slot stands for both tables of the MCU part. -/
structure Observation (o : Order) (d : ListData) (i : Nat) (b : Block) : Prop where
  buffer : b.trial.window = d.window
  part : o.kinds[b.trial.part]? = some b.kind
  dc : d.dc (d.slot b.trial.part) = o.scan.parts[b.kind]!.dc
  ac : d.ac (d.slot b.trial.part) = o.scan.parts[b.kind]!.ac
  marks : ∃ start stop,
    b.trial.start + start = 8 * 65536 - 64 ∧
    (d.read i b.trial.part).bit + stop = 8 * 65536 - 64 ∧
    Recorded d.wide (d.word i) (d.word (i + 1)) start stop (d.read i b.trial.part).status
  stored : Stored d i b.trial.part
  result : b.change = if d.shortAt i b.trial.part = -32768 then d.dcAt i b.trial.part
                      else d.shortAt i b.trial.part

/-- A surviving item also passed the status and window checks. -/
structure Item (o : Order) (d : ListData) (i : Nat) (b : Block) : Prop extends Observation o d i b where
  valid : (d.read i b.trial.part).status ≠ .wrong
  inside : bitOf d.wide (d.word (i + 1)) ≤ 8 * d.window.used

variable {o : Order} {d : ListData} {f : File} {input : Nat → Nat} {pos : Nat}
  {p : Point} {i : Nat} {b : Block} {bs : List Block}

theorem Item.ready (it : Item o d i b) (load : d.window.Loaded f input pos)
    (fit : d.window.skipped + d.window.used < 2 ^ 31)
    (bit : p.bit = d.bit i) (part : p.part = b.trial.part) :
    Ready o f input pos p b ∧ (b.after o p).bit = d.bit (i + 1) := by
  obtain ⟨start, stop, atStart, atEnd, report⟩ := it.marks
  rcases report with ⟨complete, startPlace, last⟩ | bad | past
  · have early := position atStart startPlace
    have late := position atEnd last
    have read : d.read i b.trial.part = b.trial.square o b.kind := by
      unfold ListData.read Trial.square
      rw [it.dc, it.ac, early, it.buffer]
    have eq : b.change = d.dcAt i b.trial.part := by
      rw [it.result]
      split
      · rfl
      · exact it.stored.lookup (by assumption)
    constructor
    · refine ⟨it.buffer.symm ▸ load, ?_, ?_, part, it.part, read ▸ complete, ?_, ?_⟩
      · rw [it.buffer]; exact fit
      · rw [bit, Trial.beginBit, it.buffer, ListData.bit, early]
      · rw [← read, it.buffer, ← late]; exact it.inside
      · rw [← read, eq]
        rw [ListData.first]
    · simp only [Block.after, Point.next, Trial.endBit, ListData.bit, it.buffer, ← read, late]
      generalize (d.read i b.trial.part).bit = finish
      split <;> dsimp only <;> omega
  · exact False.elim (it.valid bad)
  · omega

/-- A list starting at an arbitrary part of an MCU. Only local array
    observations are needed, one at each index. -/
theorem chain (load : d.window.Loaded f input pos) (fit : d.window.skipped + d.window.used < 2 ^ 31)
    (bit : p.bit = d.bit i) (part : p.part < o.kinds.length)
    (items : ∀ k b, bs[k]? = some b →
      Item o d (i + k) b ∧ b.trial.part = (p.part + k) % o.kinds.length) :
    ∃ q, Chain o f input pos p bs q ∧ q.bit = d.bit (i + bs.length) := by
  induction bs generalizing i p with
  | nil => exact ⟨p, .empty p, bit⟩
  | cons b bs ih =>
    obtain ⟨item, current⟩ := items 0 b (by simp)
    rw [Nat.add_zero, Nat.mod_eq_of_lt part] at current
    obtain ⟨entry, next⟩ := item.ready load fit bit current.symm
    have following : (b.after o p).part = (p.part + 1) % o.kinds.length ∧
        (b.after o p).part < o.kinds.length := by
      unfold Block.after Point.next
      split
      · rw [Nat.mod_eq_of_lt (by assumption : p.part + 1 < o.kinds.length)]
        exact ⟨rfl, by assumption⟩
      · rw [show p.part + 1 = o.kinds.length by omega, Nat.mod_self]
        exact ⟨rfl, by dsimp; omega⟩
    have later : ∀ k c, bs[k]? = some c →
        Item o d (i + 1 + k) c ∧ c.trial.part = ((b.after o p).part + k) % o.kinds.length := by
      intro k c found
      obtain ⟨item', nextPart⟩ := items (k + 1) c found
      rw [show i + 1 + k = i + (k + 1) by omega, following.1, Nat.mod_add_mod,
        show p.part + 1 + k = p.part + (k + 1) by omega]
      exact ⟨item', nextPart⟩
    obtain ⟨q, rest, last⟩ := ih next following.2 later
    refine ⟨q, .step entry rest, ?_⟩
    rw [last, List.length_cons, show i + 1 + bs.length = i + (bs.length + 1) by omega]

/-- The span can start at any list index. Advancing the index by
    n * parts, as in lane_row, gives the next bit of the same path.
    The prefix sums are the low words of the serial predictors. -/
theorem span {component : Nat → Nat} {any : Any} {w : State} {final : Array Squares}
    {x y done : Int} {buf : ScanFollowed.Any} {j n : Nat} {t : ScanFollowed.State}
    (load : d.window.Loaded f input pos) (fit : d.window.skipped + d.window.used < 2 ^ 31)
    (size : bs.length = n * o.kinds.length) (items : ∀ k b, bs[k]? = some b →
      Item o d (i + k) b ∧ b.trial.part = k % o.kinds.length)
    (right : o.Right final) (numbers : Numbers o component)
    (room : x + n ≤ o.across) (line : y < o.down) (left : o.interval = 0 ∨ done + n ≤ o.interval)
    (here : Point.Here ⟨d.bit i, 0, 0⟩ x y done w)
    (path : Path o component any f input buf pos j t w) :
    let next := bs.foldl (Block.read o component any) w
    Path o component any f input buf pos j t next ∧
    next.saidWalk.bit = d.bit (i + n * o.kinds.length) ∧
    next.saidWalk.part = 0 ∧ next.saidWalk.x = x + n ∧ next.saidWalk.done = done + n ∧
    (∀ channel, low next channel = bs.foldl (Block.add component channel) (low w channel)) := by
  obtain ⟨q, chain', bit⟩ := chain (bs := bs) (p := ⟨d.bit i, 0, 0⟩)
    load fit rfl right.blocks (by simpa only [Nat.zero_add] using items)
  obtain ⟨z, _, back, last, units⟩ := chain'.delivered rfl right.blocks n (by omega)
  rw [← size, List.drop_length] at back
  cases back
  simp only [Nat.zero_add] at units
  obtain ⟨stop, steps, sums⟩ := chain'.group right numbers last
    (units.symm ▸ room) line (units.symm ▸ left) here path
  refine ⟨steps, ?_, ?_, ?_, ?_, sums⟩
  · rw [stop.bit, bit, size]
  · rw [stop.part, last]; rfl
  · rw [stop.column, units]
  · rw [stop.left, units]

/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Listed.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms chain
/-- info: 'Kotsubu.Spec.Jpeg.WalkFollowed.Parallel.Listed.span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms span

end Listed
end Kotsubu.Spec.Jpeg.WalkFollowed.Parallel
