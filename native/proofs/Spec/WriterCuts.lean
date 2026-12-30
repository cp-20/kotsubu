import Spec.WriterBlock

/-! # Dividing a DEFLATE block in a run of literals

The list ends with one more run, which has no match. A cut can be
anywhere in any run, including the last one. A block starting at such a
cut shortens only its first run. A match may reach into an earlier block
or overlap its own output. Positions are in the whole filtered input.
-/

namespace Kotsubu.Spec.Writer.Cuts

/-- The first three fields describe one run. The other fields, unused at
    the last run, describe the following match and its two symbols. -/
structure Run where
  place : Nat
  literal : Nat
  count : Nat
  length : Nat
  distance : Nat
  symbol : Nat
  lengthBits : Word
  gap : Nat
  distanceBits : Word

def Run.pos (r : Run) := r.place + r.count

def Run.len (r : Run) : Token := ⟨some (0, r.symbol), r.lengthBits⟩
def Run.dist (r : Run) : Token := ⟨some (1, r.gap), r.distanceBits⟩

structure ListData where
  run : Nat → Run
  text : Nat → UInt8
  count : Nat

/-- The assertions about copies use equality at each byte, even when
    the match reaches into itself. Symbols include their extra bits. -/
structure Match (input : List UInt8) (r next : Run) : Prop where
  join : r.pos + r.length = next.place
  after : r.literal + r.count = next.literal
  window : 0 < r.distance ∧ r.distance ≤ 32768 ∧ r.distance ≤ r.pos
  room : r.pos + r.length ≤ input.length
  same : ∀ j, j < r.length → input[r.pos + j]? = input[r.pos + j - r.distance]?
  symbol : 257 ≤ r.symbol
  used : Block.usedLength r.symbol r.lengthBits
  length : amount Deflate.lengthTable (r.symbol - 257) r.lengthBits = some r.length
  distance : amount Deflate.distanceTable r.gap r.distanceBits = some r.distance

structure Tiled (d : ListData) (input : List UInt8) : Prop where
  texts : ∀ i, i ≤ d.count → ∀ k, k < (d.run i).count →
    input[(d.run i).place + k]? = some (d.text ((d.run i).literal + k))
  matchAt : ∀ i, i < d.count → Match input (d.run i) (d.run (i + 1))

variable {input : List UInt8} {r next : Run} {d : ListData}

theorem Match.repeats (h : Match input r next) :
    matchesInput input r.pos r.distance r.length := by
  simp only [matchesInput, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact ⟨⟨⟨⟨h.window.1, h.window.2.2⟩, h.window.2.1⟩, h.room⟩, h.same⟩

theorem Match.skip (h : Match input r next) (rest : List Token) :
    copies input r.pos (r.len :: r.dist :: rest) = copies input next.place rest := by
  have : 257 ≤ r.symbol := h.symbol
  rw [copies]
  simp only [Run.len, Run.dist, ite_eq_right (by omega : ¬ r.symbol < 256),
    ite_eq_right (by omega : r.symbol ≠ 256), h.length, h.distance, Option.bind_eq_bind, Option.bind_some,
    h.used, h.repeats, Bool.and_true, ite_true, h.join]

def letters (text : Nat → UInt8) (i : Nat) : Nat → List Token
  | 0 => []
  | n + 1 => ⟨some (0, (text i).toNat), ⟨0, 0⟩⟩ :: letters text (i + 1) n

theorem Tiled.run (tile : Tiled d input) {i : Nat} (has : i ≤ d.count)
    (taken n : Nat) (fits : taken + n ≤ (d.run i).count) (rest : List Token) :
    copies input ((d.run i).place + taken)
      (letters d.text ((d.run i).literal + taken) n ++ rest) =
    copies input ((d.run i).place + (taken + n)) rest := by
  induction n generalizing taken with
  | zero => simp [letters]
  | succ n ih =>
    have lt := (d.text ((d.run i).literal + taken)).toNat_lt
    rw [letters, List.cons_append, copies]
    simp only [ite_eq_left lt, UInt8.ofNat_toNat, tile.texts i has taken (by omega), and_self, ite_true]
    simpa only [Nat.add_assoc, Nat.add_comm 1 n] using ih (taken + 1) (by omega)

/-- The part from the start cut to the end cut. For a part containing no
    matches the final run is shortened at both ends. -/
def part (d : ListData) (i taken stop : Nat) : Nat → List Token
  | 0 => letters d.text ((d.run i).literal + taken) (stop - taken)
  | n + 1 =>
    let r := d.run i
    letters d.text (r.literal + taken) (r.count - taken) ++
      r.len :: r.dist :: part d (i + 1) 0 stop n

theorem Tiled.part (tile : Tiled d input) (i taken stop n : Nat)
    (has : i + n ≤ d.count) (start : taken ≤ (d.run i).count)
    (finish : stop ≤ (d.run (i + n)).count) (same : n = 0 → taken ≤ stop) (rest : List Token) :
    copies input ((d.run i).place + taken) (Cuts.part d i taken stop n ++ rest) =
      copies input ((d.run (i + n)).place + stop) rest := by
  induction n generalizing i taken with
  | zero =>
    have le := same rfl
    rw [Cuts.part, tile.run (by omega) _ _ (by simpa [Nat.add_sub_of_le le] using finish),
      Nat.add_sub_of_le le, Nat.add_zero]
  | succ n ih =>
    have eq : i + 1 + n = i + (n + 1) := by omega
    have matched := tile.matchAt i (by omega)
    rw [Cuts.part, List.append_assoc, tile.run (by omega) _ _ (by rw [Nat.add_sub_of_le start]; exact Nat.le_refl _),
      Nat.add_sub_of_le start, List.cons_append, List.cons_append]
    rw [← Run.pos, matched.skip]
    have later := ih (i + 1) 0 (by omega) (Nat.zero_le _) (by rwa [eq]) (by omega)
    rw [Nat.add_zero, eq] at later
    exact later

structure Mark where
  sequence : Nat
  literal : Nat
  taken : Nat
  bytes : Nat

/-- bytes is a distance from the beginning of this search block.
    literal is in the separate array of literals. -/
structure Mark.At (a : Mark) (base : Nat) (d : ListData) : Prop where
  inside : a.sequence ≤ d.count
  fit : a.taken ≤ (d.run a.sequence).count
  data : base + a.bytes = (d.run a.sequence).place + a.taken
  text : a.literal = (d.run a.sequence).literal + a.taken

def ending : Token := ⟨some (0, 256), ⟨0, 0⟩⟩

def tokens (d : ListData) (a z : Mark) :=
  part d a.sequence a.taken z.taken (z.sequence - a.sequence) ++ [ending]

variable {base : Nat} {a z : Mark}

theorem Tiled.tokens (tile : Tiled d input) (start : a.At base d) (finish : z.At base d)
    (order : a.sequence ≤ z.sequence) (same : a.sequence = z.sequence → a.taken ≤ z.taken) :
    copies input (base + a.bytes) (Cuts.tokens d a z) = some (base + z.bytes) := by
  have count : a.sequence + (z.sequence - a.sequence) = z.sequence := Nat.add_sub_of_le order
  rw [Cuts.tokens, start.data, finish.data, tile.part _ _ _ _ (by rw [count]; exact finish.inside)
    start.fit (by rw [count]; exact finish.fit) (by intro e; apply same; omega), count]
  simp [copies, ending]

/-- The arguments observed by write_block. A call can see only the
    suffix of its opening run. Later runs use the list unchanged. -/
structure Call where
  first : Nat
  firstLiteral : Nat
  stop : Nat
  literalCount : Nat
  opening : Nat
  run : Nat

structure Call.Says (c : Call) (d : ListData) (a z : Mark) : Prop where
  first : c.first = a.sequence
  lit : c.firstLiteral = a.literal
  stop : c.stop = z.sequence
  count : c.literalCount = z.literal
  run : c.run = z.taken - (if a.sequence = z.sequence then a.taken else 0)
  opening : c.opening =
    if a.sequence = z.sequence then c.run else (d.run a.sequence).count - a.taken

/-- A single flat cursor through the literal array, as in the bit writer. -/
def emit (d : ListData) (i cursor opening run : Nat) : Nat → List Token
  | 0 => letters d.text cursor run
  | n + 1 =>
    letters d.text cursor opening ++ (d.run i).len :: (d.run i).dist ::
      emit d (i + 1) (cursor + opening) (d.run (i + 1)).count run n

def Call.tokens (c : Call) (d : ListData) :=
  emit d c.first c.firstLiteral c.opening c.run (c.stop - c.first) ++ [ending]

theorem Tiled.emit (tile : Tiled d input) (i taken stop opening n : Nat)
    (has : i + n ≤ d.count) (fit : taken ≤ (d.run i).count)
    (head : 0 < n → opening = (d.run i).count - taken) :
    Cuts.emit d i ((d.run i).literal + taken) opening (stop - (if n = 0 then taken else 0)) n =
      Cuts.part d i taken stop n := by
  induction n generalizing i taken opening with
  | zero => rfl
  | succ n ih =>
    have next := (tile.matchAt i (by omega)).after
    have step := ih (i + 1) 0 (d.run (i + 1)).count (by omega) (Nat.zero_le _) (by simp)
    simp only [Nat.add_zero, ite_self, Nat.sub_zero] at step
    rw [Cuts.emit, head (by omega), Cuts.part, show (d.run i).literal + taken +
      ((d.run i).count - taken) = (d.run (i + 1)).literal by omega]
    simp only [Nat.succ_ne_zero, ite_false, Nat.sub_zero, step]

theorem Call.Says.same {c : Call} (h : c.Says d a z) (tile : Tiled d input)
    (start : a.At base d) (finish : z.At base d) (order : a.sequence ≤ z.sequence) :
    c.tokens d = Cuts.tokens d a z := by
  have zero : z.sequence - a.sequence = 0 ↔ a.sequence = z.sequence := by omega
  rw [Call.tokens, Cuts.tokens, h.first, h.stop, h.lit, start.text, h.run]
  simp only [← zero]
  rw [tile.emit _ _ _ _ _ (by rw [Nat.add_sub_of_le order]; exact finish.inside) start.fit]
  intro more
  rw [h.opening, ite_eq_right (by omega : ¬ a.sequence = z.sequence)]

/-- A successful call can store the raw bytes or use new codes. Header
    and payload observations concern the bytes of the actual file.
    They need only hold for these bits, even when blocks share a byte. -/
inductive Sent (input : List UInt8) (file : File) : Nat → Nat → Nat → Nat → Prop where
  | coded {d : ListData} {base : Nat} {a z : Mark} {i : Nat}
      {head bits : List Bool} {l dist : Table}
      (tile : Tiled d input) (start : a.At base d) (finish : z.At base d)
      (order : a.sequence ≤ z.sequence) (same : a.sequence = z.sequence → a.taken ≤ z.taken)
      {c : Call} (actual : c.Says d a z)
      (written : (Block.coded head l dist (c.tokens d)).bits = .ok bits)
      (header : (Block.coded head l dist (c.tokens d)).header file i = .ok ())
      (feed : Feeds .deflate file i bits) (room : i + bits.length ≤ 8 * file.size) :
      Sent input file (base + a.bytes) (base + z.bytes) i (i + bits.length)
  | stored {pos n i : Nat} {last : Bool}
      (small : n ≤ 65535)
      (raw : lowBits file (i + 1) 2 = .ok 0)
      (room : i + (plainBlock i last ((input.drop pos).take n)).length ≤ 8 * file.size)
      (feed : Feeds .deflate file i (plainBlock i last ((input.drop pos).take n)))
      (fits : pos + n ≤ input.length) :
      Sent input file pos (pos + n) i (i + (plainBlock i last ((input.drop pos).take n)).length)

variable {file : File} {p q i j : Nat}

theorem Sent.read (sent : Sent input file p q i j) :
    i < j ∧ j ≤ 8 * file.size ∧
    Deflate.block file deflateLimits i (earlier input p) = .ok (earlier input q, j) := by
  cases sent with
  | coded tile start finish order same actual written header feed room =>
    rw [actual.same tile start finish order] at written header
    obtain ⟨nonempty, bytes⟩ := coded_input (tile.tokens start finish order same) written header feed room
    exact ⟨by omega, room, bytes⟩
  | @stored _ n _ last small raw room feed fits =>
    have size : ((input.drop p).take n).length = n := by
      rw [List.length_take, List.length_drop]
      omega
    have stored := stored_input (size.symm ▸ small) room feed (earlier input p)
    refine ⟨by rw [plain_length]; omega, room, ?_⟩
    rw [Deflate.block, raw, read_bind]
    rw [earlier_more] at stored
    exact stored

/-- Positions and bits both agree at each join. No condition requires a
    new dictionary at a cut or even at the end of the search block. -/
inductive Writes (input : List UInt8) (file : File) : Nat → Nat → Nat → Nat → Prop where
  | last {p q i j : Nat} (sent : Sent input file p q i j) (flag : lowBit file i = .ok 1) :
      Writes input file p q i j
  | more {p q r i j k : Nat} (sent : Sent input file p q i j) (flag : lowBit file i = .ok 0)
      (rest : Writes input file q r j k) :
      Writes input file p r i k

theorem Writes.inside (w : Writes input file p q i j) : i < j ∧ j ≤ 8 * file.size := by
  induction w with
  | last sent _ => exact ⟨sent.read.1, sent.read.2.1⟩
  | more sent _ _ ih => exact ⟨Nat.lt_trans sent.read.1 ih.1, ih.2⟩

theorem Writes.read (w : Writes input file p q i j) (steps : Nat) (room : j ≤ i + steps) :
    Deflate.blocks file deflateLimits steps i (earlier input p) = .ok (earlier input q, j) := by
  induction w generalizing steps with
  | last sent flag =>
    obtain ⟨lt, _, bytes⟩ := sent.read
    cases steps with
    | zero => omega
    | succ n =>
      rw [Deflate.blocks, bytes, read_bind]
      simp only [flag, read_bind, ite_true, read_pure]
  | more sent flag rest ih =>
    obtain ⟨lt, _, bytes⟩ := sent.read
    have more := rest.inside.1
    cases steps with
    | zero => omega
    | succ n =>
      rw [Deflate.blocks, bytes, read_bind]
      simp only [flag, read_bind, Nat.zero_ne_one, ite_false]
      exact ih n (by omega)

/-- All the filtered bytes in order, even when a match reaches back
    across one or several of the writer's cuts. -/
theorem complete (w : Writes input file 0 input.length i j) :
    Deflate.blocks file deflateLimits (8 * file.size) i (asFile []) = .ok (asFile input, j) := by
  have size := w.inside.2
  simpa only [earlier, List.take_zero, List.take_length] using w.read (8 * file.size) (by omega)

/-- info: 'Kotsubu.Spec.Writer.Cuts.Call.Says.same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Call.Says.same
/-- info: 'Kotsubu.Spec.Writer.Cuts.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms complete

end Kotsubu.Spec.Writer.Cuts
