import Spec.Deflate

/-! # Zlib streams as places in the output

Here is the definition of a zlib stream as a small program, which reads one symbol in each
step. It has no output. For each byte, it only says where that comes from: it is a byte
with this value, or a copy of the one at an earlier place. The proofs for the C code have the
same program (zlib_says() in native/zlib-says.h). They say that the reader is where
this program is as long as that can go on, and that every byte which it writes has the value of
its source. The statement says that this gives the bytes which `unchecked` defines, if there are
any. What a reader makes of other data doesn't matter.

A stream arrives in pieces, and what isn't there yet can still come. So the program tells apart
that something is missing and that something is wrong. -/

namespace Kotsubu.Spec.Streams
open Deflate

inductive Status where
  | running
  /-- The last block has ended. -/
  | complete
  /-- The next step needs more bytes than there are. -/
  | short
  /-- No bytes behind these can make a stream of them. -/
  | wrong
  deriving Repr, DecidableEq

/-- Where a byte of the output comes from -/
inductive Source where
  | byte (value : Nat)
  /-- It is the same as the one at this place. -/
  | copy (place : Nat)
  deriving Repr, DecidableEq

/-- What the next bits are -/
inductive Next where
  /-- The two bytes in front of all blocks -/
  | header
  | block
  /-- So many bytes of a block without compression -/
  | stored (left : Nat)
  /-- The lengths of the codes for a block. `done` has the first ones. -/
  | lengths (codes : Codes) (literals count : Nat) (done : Array Nat)
  | symbols (literals distances : Codes)

structure State where
  status : Status := .running
  next : Next := .header
  /-- Is this block the last one? -/
  last : Bool := false
  /-- The next bit in the data -/
  bit : Nat := 0
  /-- The place for the next byte -/
  to : Nat := 0
  source : Nat → Source := fun _ => .byte 0

/-- What a step reads, or why it can't -/
abbrev Try := Except Status

/-- This only fails if bytes are missing. -/
def read (value : Read α) : Try α :=
  match value with
  | .ok v => .ok v
  | .error _ => .error .short

def need (holds : Bool) : Try Unit := if holds then .ok () else .error .wrong

/-- The next symbol, and the place behind it. `codes` has an entry for each number of bits. -/
def decode (f : File) (codes : Codes) (i : Nat) : Try (Nat × Nat) :=
  match symbol f codes i with
  | .ok found => .ok found
  | .error _ => .error (if i + codes.length ≤ 8 * f.size then .wrong else .short)

/-- The value of a symbol with its extra bits, and the place behind them -/
def valueOf (f : File) (table : Array (Nat × Nat)) (s i : Nat) : Try (Nat × Nat) :=
  match table[s]? with
  | none => .error .wrong
  | some (extra, smallest) => do return (smallest + (← read (lowBits f i extra)), i + extra)

/-- The next bytes have these sources. -/
def State.add (s : State) (n : Nat) (source : Nat → Source) : State :=
  { s with to := s.to + n, source := fun p => if s.to ≤ p ∧ p < s.to + n then source p else s.source p }

/-- Here is the end of a block. -/
def State.behind (s : State) : State :=
  { s with status := if s.last then .complete else .running, next := .block }

/-- The start of a block, up to the lengths of its codes -/
def start (f : File) (s : State) : Try State := do
  let last ← read (lowBit f s.bit)
  let s := { s with last := last = 1 }
  let i := s.bit + 3
  match ← read (lowBits f (s.bit + 1) 2) with
  | 0 =>
    let from' := (i + 7) / 8
    let length ← read (little f from' 2)
    let inverted ← read (little f (from' + 2) 2)
    need (length + inverted = 65535)
    let s := { s with bit := 8 * (from' + 4), next := .stored length }
    return if length = 0 then s.behind else s
  | 1 => return { s with bit := i, next := .symbols (codes fixedLiterals) (codes fixedDistances) }
  | 2 =>
    let literals := (← read (lowBits f i 5)) + 257
    let distances := (← read (lowBits f (i + 5) 5)) + 1
    let listed := (← read (lowBits f (i + 10) 4)) + 4
    need (literals ≤ 286)
    let first ← (List.range listed).mapM fun k => read (lowBits f (i + 14 + 3 * k) 3)
    let first := (Array.range 19).map fun s => ((order.zip first).lookup s).getD 0
    need (complete first)
    return { s with bit := i + 14 + 3 * listed, next := .lengths (codes first) literals (literals + distances) #[] }
  | _ => .error .wrong

/-- The next lengths, from one symbol, and the place behind it -/
def more (f : File) (first : Codes) (done : Array Nat) (i : Nat) : Try (Array Nat × Nat) := do
  let (symbol, i) ← decode f first i
  match symbol with
  | 16 =>
    need (done.size ≠ 0)
    return (.replicate (3 + (← read (lowBits f i 2))) done.back!, i + 2)
  | 17 => return (.replicate (3 + (← read (lowBits f i 3))) 0, i + 3)
  | 18 => return (.replicate (11 + (← read (lowBits f i 7))) 0, i + 7)
  | n => return (#[n], i)

/-- One symbol for the lengths of the codes. After the last one, the codes are there. -/
def length (f : File) (s : State) (first : Codes) (literals count : Nat) (done : Array Nat) : Try State := do
  let (next, i) ← more f first done s.bit
  let done := done ++ next
  need (done.size ≤ count)
  if done.size < count then return { s with bit := i, next := .lengths first literals count done }
  let (literals, distances) := (done.extract 0 literals, done.extract literals count)
  need (literals[256]! ≠ 0)
  need (complete literals || atMostOne literals)
  need (complete distances || atMostOne distances)
  return { s with bit := i, next := .symbols (codes literals) (codes distances) }

/-- A literal, a copy, or the end of the block -/
def token (f : File) (s : State) (literals distances : Codes) : Try State := do
  let (symbol, i) ← decode f literals s.bit
  if symbol < 256 then return { s with bit := i }.add 1 fun _ => .byte symbol
  if symbol = 256 then return { s with bit := i }.behind
  let (length, i) ← valueOf f lengthTable (symbol - 257) i
  let (symbol, i) ← decode f distances i
  let (distance, i) ← valueOf f distanceTable symbol i
  need (distance ≤ s.to)
  return { s with bit := i }.add length fun p => .copy (p - distance)

/-- One step, if it is possible -/
def advance (f : File) (s : State) : Try State :=
  match s.next with
  | .header => do
    let cmf ← read (byte f 0)
    let flg ← read (byte f 1)
    need (cmf % 16 = 8 && cmf / 16 ≤ 7 && (cmf * 256 + flg) % 31 = 0 && flg / 32 % 2 = 0)
    return { s with bit := 16, next := .block }
  | .block => start f s
  | .stored left => do
    let value ← read (byte f (s.bit / 8))
    let s := { s with bit := s.bit + 8, next := .stored (left - 1) }.add 1 fun _ => .byte value
    return if left ≤ 1 then s.behind else s
  | .lengths first literals count done => length f s first literals count done
  | .symbols literals distances => token f s literals distances

/-- One step. If it isn't possible, only the status changes. -/
def step (f : File) (s : State) : State :=
  if s.status ≠ .running then s
  else match advance f s with
    | .ok next => next
    | .error status => { s with status }

/-- So many steps from this state on -/
def steps (f : File) : (m : Nat) → State → State
  | 0, s => s
  | m + 1, s => steps f m (step f s)

/- ---- What this has to do with the definition ---- -/

/-- Every byte so far has the value of its source, which is in front of it. -/
def Follows (output : Nat → UInt8) (s : State) : Prop :=
  ∀ p, p < s.to → match s.source p with
    | .byte value => (output p).toNat = value
    | .copy place => place < p ∧ output p = output place

/-- If the definition has bytes for the data, the program completes. Then an output in which every
    byte has the value of its source has exactly these bytes, and the program is at the end that
    the definition has. -/
def Statement : Prop :=
  ∀ (f : File) (data : ByteArray) (stop : Nat), unchecked f 0 = .ok (data, stop) →
    ∃ m, let s := steps f m {}
      s.status = .complete ∧ s.to = data.size ∧ (s.bit + 7) / 8 = stop ∧
      ∀ output : Nat → UInt8, Follows output s → ∀ p, (h : p < data.size) → output p = data[p]

/-- What a program has done with the first bytes of a stream stays right when others follow. If
    something is missing, it can take the same step again then. So it doesn't matter how the data
    is cut into pieces. -/
def Pieces : Prop :=
  ∀ (f more : File) (s : State), (step f s).status ≠ .short → step (f ++ more) s = step f s

/- ---- Outputs ---- -/

/-- Two outputs with the right sources are the same: each byte is, if those before it are. -/
theorem Follows.only {s : State} {a b : Nat → UInt8} (ha : Follows a s) (hb : Follows b s) :
    ∀ p, p < s.to → a p = b p := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro h
    have ha := ha p h
    have hb := hb p h
    cases e : s.source p with
    | byte v =>
      simp only [e] at ha hb
      exact UInt8.toNat_inj.mp (by omega)
    | copy q =>
      simp only [e] at ha hb
      rw [ha.2, hb.2]
      exact ih q ha.1 (by omega)

theorem get_push (a : ByteArray) (b : UInt8) (p : Nat) : (a.push b).get! p = if p = a.size then b else a.get! p := by
  cases a with
  | mk a =>
    simp only [ByteArray.push, ByteArray.get!, ByteArray.size, getElem!_def, Array.getElem?_push]
    by_cases h : p = a.size <;> simp [h]

theorem get_append (a b : ByteArray) (p : Nat) : (a ++ b).get! p = if p < a.size then a.get! p else b.get! (p - a.size) := by
  cases a with
  | mk a =>
    cases b with
    | mk b =>
      have this : (⟨a⟩ ++ ⟨b⟩ : ByteArray) = ⟨a ++ b⟩ := ByteArray.ext (by simp [ByteArray.data_append])
      rw [this]
      simp only [ByteArray.get!, ByteArray.size, getElem!_def, Array.getElem?_append]
      by_cases h : p < a.size <;> simp [h]

/-- The program knows the sources of these bytes. -/
def Shows (out : ByteArray) (s : State) : Prop := s.to = out.size ∧ Follows out.get! s

theorem Shows.add {out more : ByteArray} {s : State} (h : Shows out s) {n : Nat} {source : Nat → Source}
    (size : more.size = out.size + n) (same : ∀ p, p < out.size → more.get! p = out.get! p)
    (new : ∀ p, out.size ≤ p → p < out.size + n → match source p with
      | .byte value => (more.get! p).toNat = value
      | .copy place => place < p ∧ more.get! p = more.get! place) : Shows more (s.add n source) := by
  obtain ⟨to, old⟩ := h
  refine ⟨by simp [State.add, to, size], ?_⟩
  intro p hp
  simp only [State.add, to] at hp ⊢
  by_cases first : p < out.size
  · have := old p (by omega)
    rw [ite_eq_right (by omega)]
    cases e : s.source p with
    | byte v =>
      simp only [e] at this ⊢
      rw [same p first]
      exact this
    | copy q =>
      simp only [e] at this ⊢
      rw [same p first, same q (by omega)]
      exact this
  · rw [ite_eq_left (by omega)]
    exact new p (by omega) (by omega)

theorem Shows.push {out : ByteArray} {s : State} (h : Shows out s) (b : UInt8) (v : Nat) (same : b.toNat = v) :
    Shows (out.push b) (s.add 1 fun _ => .byte v) := by
  apply h.add (by simp)
  · intro p hp
    rw [get_push, ite_eq_right (by omega)]
  · intro p first last
    simp only [get_push]
    rw [ite_eq_left (by omega)]
    exact same

theorem copy_bytes (d : Nat) (some : 1 ≤ d) (n : Nat) (out : ByteArray) (inside : d ≤ out.size) :
    (copy out d n).size = out.size + n ∧ (∀ p, p < out.size → (copy out d n).get! p = out.get! p) ∧
    ∀ p, out.size ≤ p → p < out.size + n → (copy out d n).get! p = (copy out d n).get! (p - d) := by
  induction n generalizing out with
  | zero => exact ⟨rfl, fun _ _ => rfl, fun _ _ _ => by omega⟩
  | succ n ih =>
    have size : (out.push (out.get! (out.size - d))).size = out.size + 1 := by simp
    obtain ⟨all, first, rest⟩ := ih (out.push (out.get! (out.size - d))) (by omega)
    simp only [copy]
    refine ⟨by omega, ?_, ?_⟩
    · intro p hp
      rw [first p (by omega), get_push, ite_eq_right (by omega)]
    · intro p hp last
      by_cases here : p = out.size
      · subst here
        rw [first _ (by omega), first _ (by omega), get_push, get_push, ite_eq_left rfl, ite_eq_right (by omega)]
      · exact rest p (by omega) (by omega)

theorem Shows.copy {out : ByteArray} {s : State} (h : Shows out s) (d n : Nat) (some : 1 ≤ d) (inside : d ≤ out.size) :
    Shows (copy out d n) (s.add n fun p => .copy (p - d)) := by
  obtain ⟨size, same, new⟩ := copy_bytes d some n out inside
  exact h.add size same fun p first last => ⟨by omega, new p first last⟩

/- ---- Steps ---- -/

/-- Some steps lead from one state to the other. -/
def Leads (f : File) (s t : State) : Prop := ∃ m, steps f m s = t

theorem Leads.refl (f : File) (s : State) : Leads f s s := ⟨0, rfl⟩

theorem steps_steps (f : File) (a b : Nat) (s : State) : steps f b (steps f a s) = steps f (a + b) s := by
  induction a generalizing s with
  | zero => simp [steps]
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (step f s)

theorem Leads.trans {f : File} {s t u : State} (a : Leads f s t) (b : Leads f t u) : Leads f s u := by
  obtain ⟨m, rfl⟩ := a
  obtain ⟨n, rfl⟩ := b
  exact ⟨m + n, (steps_steps f m n s).symm⟩

theorem Leads.step {f : File} {s t : State} (runs : s.status = .running) (next : advance f s = .ok t) : Leads f s t :=
  ⟨1, by simp [steps, Streams.step, runs, next]⟩

/- ---- What a step reads ---- -/

theorem read_ok {value : Read α} {v : α} (h : value = .ok v) : read value = .ok v := by rw [h]; rfl

theorem decode_ok {f : File} {codes : Codes} {i : Nat} {found : Nat × Nat} (h : symbol f codes i = .ok found) :
    decode f codes i = .ok found := by rw [decode, h]

theorem need_ok {holds : Bool} (h : holds = true) : need holds = .ok () := by rw [need, ite_eq_left h]

theorem rule_ok {name : String} {holds : Bool} {u : Unit} (h : rule name holds = .ok u) : holds = true := by
  unfold rule at h
  split at h
  · assumption
  · cases h

/-- What a sequence of two readers gives, if it gives something -/
theorem bind_ok {a : Read α} {b : α → Read β} {v : β} (h : (a >>= b) = .ok v) : ∃ u, a = .ok u ∧ b u = .ok v := by
  cases a with
  | error e => cases h
  | ok u => exact ⟨u, rfl, h⟩

theorem value_ok {f : File} {table : Array (Nat × Nat)} {s i : Nat} {found : Nat × Nat} (h : value f table s i = .ok found) :
    valueOf f table s i = .ok found := by
  unfold value at h
  unfold valueOf
  split at h
  · cases h
  · rename_i extra smallest e
    obtain ⟨more, bits, same⟩ := bind_ok h
    simp only [e, read_ok bits]
    cases same
    rfl

/-- No distance is 0. -/
theorem distance_some {f : File} {s i d j : Nat} (h : value f distanceTable s i = .ok (d, j)) : 1 ≤ d := by
  unfold value at h
  split at h
  · cases h
  · rename_i extra smallest e
    obtain ⟨more, _, same⟩ := bind_ok h
    have all : ∀ k : Fin distanceTable.size, 1 ≤ distanceTable[k].2 := by decide
    obtain ⟨inside, here⟩ := Array.getElem?_eq_some_iff.mp e
    have := all ⟨s, inside⟩
    simp only [Fin.getElem_fin, here] at this
    cases same
    omega

/- ---- The data of a block ---- -/

theorem Shows.other {out : ByteArray} {s t : State} (h : Shows out s) (to : t.to = s.to) (source : t.source = s.source) :
    Shows out t := by
  unfold Shows Follows at *
  rw [to, source]
  exact h

/-- The program is behind a block, with this output. -/
structure Behind (s t : State) (out : ByteArray) (i : Nat) : Prop where
  status : t.status = if s.last then .complete else .running
  next : t.next = .block
  bit : t.bit = i
  shows : Shows out t

theorem compressed_leads (f : File) (literals distances : Codes) (fuel i : Nat) (out all : ByteArray) (stop : Nat)
    (h : compressed f 32768 literals distances fuel i out = .ok (all, stop)) (s : State) (runs : s.status = .running)
    (next : s.next = .symbols literals distances) (bit : s.bit = i) (shows : Shows out s) :
    ∃ t, Leads f s t ∧ Behind s t all stop := by
  induction fuel generalizing i out s with
  | zero => cases h
  | succ fuel ih =>
    unfold compressed at h
    obtain ⟨⟨c, j⟩, found, h⟩ := bind_ok h
    simp only at h
    have found := decode_ok found
    split at h
    · rename_i literal
      have go : advance f s = .ok ({ s with bit := j }.add 1 fun _ => .byte c) := by
        simp [advance, next, token, bit, found, literal, bind, Except.bind, pure, Except.pure]
      obtain ⟨t, more, behind⟩ := ih j (out.push c.toUInt8) h ({ s with bit := j }.add 1 fun _ => .byte c) runs next rfl
        ((shows.other rfl rfl : Shows out { s with bit := j }).push _ _ (by simp; omega))
      exact ⟨t, (Leads.step runs go).trans more, ⟨behind.status, behind.next, behind.bit, behind.shows⟩⟩
    · rename_i literal
      split at h
      · rename_i last
        cases h
        have go : advance f s = .ok { s with bit := stop }.behind := by
          simp [advance, next, token, bit, found, last, bind, Except.bind, pure, Except.pure]
        exact ⟨_, Leads.step runs go, ⟨rfl, rfl, rfl, shows.other rfl rfl⟩⟩
      · rename_i last
        obtain ⟨⟨n, k⟩, length, h⟩ := bind_ok h
        obtain ⟨⟨symbol, k'⟩, far, h⟩ := bind_ok h
        obtain ⟨⟨d, k''⟩, distance, h⟩ := bind_ok h
        obtain ⟨_, start, h⟩ := bind_ok h
        obtain ⟨_, _, h⟩ := bind_ok h
        have start := of_decide_eq_true (rule_ok start)
        have go : advance f s = .ok ({ s with bit := k'' }.add n fun p => .copy (p - d)) := by
          have : d ≤ s.to := by rw [shows.1]; exact start
          simp [advance, next, token, bit, found, literal, last, value_ok length, decode_ok far, value_ok distance, need, this,
            bind, Except.bind, pure, Except.pure]
        obtain ⟨t, more, behind⟩ := ih k'' (Deflate.copy out d n) h ({ s with bit := k'' }.add n fun p => .copy (p - d)) runs next rfl
          ((shows.other rfl rfl : Shows out { s with bit := k'' }).copy d n (distance_some distance) start)
        exact ⟨t, (Leads.step runs go).trans more, ⟨behind.status, behind.next, behind.bit, behind.shows⟩⟩

/-- The bytes of a block without compression, one after the other -/
theorem stored_leads (f : File) (n k : Nat) (some : 1 ≤ n) (there : k + n ≤ f.size) (out : ByteArray) (s : State)
    (runs : s.status = .running) (next : s.next = .stored n) (bit : s.bit = 8 * k) (shows : Shows out s) :
    ∃ t, Leads f s t ∧ Behind s t (out ++ f.extract k (k + n)) (8 * (k + n)) := by
  induction n generalizing k out s with
  | zero => omega
  | succ n ih =>
    have here : k < f.size := by omega
    have place : s.bit / 8 = k := by omega
    have value : byte f (s.bit / 8) = .ok f[k].toNat := by simp [byte, place, here]
    have join : out ++ f.extract k (k + (n + 1)) = out.push f[k] ++ f.extract (k + 1) (k + 1 + n) := by
      apply ByteArray.ext
      simp only [ByteArray.data_append, ByteArray.data_push, ByteArray.data_extract]
      apply Array.ext_getElem?
      intro j
      have inside : k < f.data.size := here
      have same : f[k] = f.data[k] := rfl
      rw [same]
      grind
    let more := { s with bit := s.bit + 8, next := .stored n }.add 1 fun _ => .byte f[k].toNat
    have now : Shows (out.push f[k]) more := (shows.other rfl rfl : Shows out { s with bit := s.bit + 8, next := .stored n }).push _ _ rfl
    by_cases last : n = 0
    · subst last
      have go : advance f s = .ok more.behind := by
        simp [advance, next, read_ok value, bind, Except.bind, pure, Except.pure, more]
      refine ⟨_, Leads.step runs go, ⟨rfl, rfl, ?_, ?_⟩⟩
      · simp [more, State.behind, State.add, bit]; omega
      · rw [join]
        have none : f.extract (k + 1) (k + 1 + 0) = .empty := by simp
        rw [none]
        simpa using now.other (t := more.behind) rfl rfl
    · have go : advance f s = .ok more := by
        simp [advance, next, read_ok value, bind, Except.bind, pure, Except.pure, more, last]
      obtain ⟨t, rest, behind⟩ := ih (k + 1) (by omega) (by omega) (out.push f[k]) more runs rfl (by simp [more, State.add, bit]; omega) now
      refine ⟨t, (Leads.step runs go).trans rest, ⟨behind.status, behind.next, ?_, ?_⟩⟩
      · rw [behind.bit]; omega
      · rw [join]; exact behind.shows

/- ---- The lengths of codes ---- -/

theorem more_ok {f : File} {first : Codes} {done some : Array Nat} {i j : Nat}
    (h : someLengths f first done.back? i = .ok (some, j)) : more f first done i = .ok (some, j) := by
  unfold someLengths at h
  obtain ⟨⟨c, k⟩, found, h⟩ := bind_ok h
  simp only at h
  unfold more
  rw [decode_ok found]
  simp only [bind, Except.bind]
  split at h
  · rename_i n last
    obtain ⟨times, bits, h⟩ := bind_ok h
    cases h
    have size : done.size ≠ 0 := by
      intro none
      simp [Array.back?, none] at last
    have same : done.back! = n := by simp [Array.back!_eq_back?, last]
    simp [need, size, read_ok bits, same, pure, Except.pure]
  · cases h
  · obtain ⟨times, bits, h⟩ := bind_ok h
    cases h
    simp [read_ok bits, pure, Except.pure]
  · obtain ⟨times, bits, h⟩ := bind_ok h
    cases h
    simp [read_ok bits, pure, Except.pure]
  · cases h
    simp only [pure, Except.pure]
    split <;> first | rfl | (exfalso; cases e : done.back? <;> simp_all)

theorem allLengths_full {f : File} {first : Codes} {count : Nat} (fuel i : Nat) {done all : Array Nat} {j : Nat}
    (h : allLengths f first count fuel i done = .ok (all, j)) (full : count ≤ done.size) : done.size = count ∧ all = done ∧ j = i := by
  cases fuel with
  | zero =>
    obtain ⟨_, size, h⟩ := bind_ok h
    cases h
    exact ⟨of_decide_eq_true (rule_ok size), rfl, rfl⟩
  | succ fuel =>
    unfold allLengths at h
    split at h
    · cases h
      exact ⟨by assumption, rfl, rfl⟩
    · obtain ⟨_, size, h⟩ := bind_ok h
      have := of_decide_eq_true (rule_ok size)
      omega

theorem lengths_leads (f : File) (first : Codes) (literals count fuel i : Nat) (done all : Array Nat) (stop : Nat)
    (h : allLengths f first count fuel i done = .ok (all, stop)) (less : done.size < count)
    (ending : (all.extract 0 literals)[256]! ≠ 0)
    (right : (complete (all.extract 0 literals) || atMostOne (all.extract 0 literals)) = true)
    (far : (complete (all.extract literals count) || atMostOne (all.extract literals count)) = true)
    (s : State) (runs : s.status = .running) (next : s.next = .lengths first literals count done) (bit : s.bit = i) :
    Leads f s { s with bit := stop, next := .symbols (codes (all.extract 0 literals)) (codes (all.extract literals count)) } := by
  induction fuel generalizing i done s with
  | zero =>
    obtain ⟨_, size, _⟩ := bind_ok h
    have := of_decide_eq_true (rule_ok size)
    omega
  | succ fuel ih =>
    unfold allLengths at h
    rw [ite_eq_right (by omega)] at h
    obtain ⟨_, _, h⟩ := bind_ok h
    obtain ⟨⟨some, j⟩, found, h⟩ := bind_ok h
    simp only at h
    have found := more_ok found
    by_cases rest : (done ++ some).size < count
    · have go : advance f s = .ok { s with bit := j, next := .lengths first literals count (done ++ some) } := by
        have : (done ++ some).size ≤ count := by omega
        simp only [advance, next, length, bit, found, bind, Except.bind, need_ok (decide_eq_true this), ite_eq_left rest]
        rfl
      exact (Leads.step runs go).trans (ih j (done ++ some) h rest { s with bit := j, next := .lengths first literals count (done ++ some) } runs rfl rfl)
    · obtain ⟨size, same, place⟩ := allLengths_full fuel j h (by omega)
      subst place
      rw [same] at ending right far ⊢
      have go : advance f s = .ok { s with bit := stop, next := .symbols (codes ((done ++ some).extract 0 literals)) (codes ((done ++ some).extract literals count)) } := by
        have : (done ++ some).size ≤ count := by omega
        simp only [advance, next, length, bit, found, bind, Except.bind, need_ok (decide_eq_true this), ite_eq_right rest,
          need_ok (decide_eq_true ending), need_ok right, need_ok far]
        rfl
      exact Leads.step runs go

/- ---- All blocks ---- -/

theorem mapM_ok {g : α → Read β} (l : List α) {r : List β} (h : l.mapM g = .ok r) : (l.mapM fun k => read (g k)) = .ok r := by
  induction l generalizing r with
  | nil =>
    rw [List.mapM_nil] at h ⊢
    cases h
    rfl
  | cons a l ih =>
    rw [List.mapM_cons] at h ⊢
    obtain ⟨b, first, h⟩ := bind_ok h
    obtain ⟨rest, others, h⟩ := bind_ok h
    cases h
    rw [read_ok first]
    simp only [bind, Except.bind]
    rw [ih others]
    rfl

/-- What is true behind a block, if its first bit is b -/
structure Ended (t : State) (b : Nat) (out : ByteArray) (i : Nat) : Prop where
  status : t.status = if b = 1 then .complete else .running
  next : t.next = .block
  bit : t.bit = i
  shows : Shows out t

theorem Behind.ended {s t : State} {b i : Nat} {out : ByteArray} (h : Behind s t out i) (last : s.last = decide (b = 1)) : Ended t b out i :=
  ⟨by rw [h.status, last]; simp, h.next, h.bit, h.shows⟩

theorem block_leads (f : File) (i b : Nat) (out all : ByteArray) (stop : Nat) (h : block f {} i out = .ok (all, stop))
    (last : lowBit f i = .ok b) (s : State) (runs : s.status = .running) (next : s.next = .block) (bit : s.bit = i) (shows : Shows out s) :
    ∃ t, Leads f s t ∧ Ended t b all stop := by
  subst bit
  unfold block at h
  obtain ⟨kind, type, h⟩ := bind_ok h
  split at h
  · -- Without compression
    unfold stored at h
    obtain ⟨n, length, h⟩ := bind_ok h
    obtain ⟨m, inverted, h⟩ := bind_ok h
    obtain ⟨_, same, h⟩ := bind_ok h
    obtain ⟨data, bytes, h⟩ := bind_ok h
    obtain ⟨_, inside, bytes⟩ := bind_ok bytes
    have same := of_decide_eq_true (rule_ok same)
    have inside := of_decide_eq_true (rule_ok inside)
    cases bytes
    cases h
    let first : State := { s with last := decide (b = 1), bit := 8 * ((s.bit + 3 + 7) / 8 + 4), next := .stored n }
    have now : Shows out first := shows.other rfl rfl
    by_cases none : n = 0
    · subst none
      have go : advance f s = .ok first.behind := by
        simp only [advance, next, start, read_ok last, read_ok type, read_ok length, read_ok inverted, bind, Except.bind, need_ok (decide_eq_true same)]
        simp [first, pure, Except.pure]
      refine ⟨_, Leads.step runs go, (?_ : Behind first first.behind _ _).ended rfl⟩
      refine ⟨rfl, rfl, by simp [first, State.behind], ?_⟩
      simpa using now.other (t := first.behind) rfl rfl
    · have go : advance f s = .ok first := by
        simp only [advance, next, start, read_ok last, read_ok type, read_ok length, read_ok inverted, bind, Except.bind, need_ok (decide_eq_true same)]
        simp [first, none, pure, Except.pure]
      obtain ⟨t, more, behind⟩ := stored_leads f n ((s.bit + 3 + 7) / 8 + 4) (by omega) (by omega) out first runs rfl rfl now
      exact ⟨t, (Leads.step runs go).trans more, behind.ended rfl⟩
  · -- With the usual codes
    let first : State := { s with last := decide (b = 1), bit := s.bit + 3, next := .symbols (codes fixedLiterals) (codes fixedDistances) }
    have go : advance f s = .ok first := by
      simp only [advance, next, start, read_ok last, read_ok type, bind, Except.bind]
      rfl
    obtain ⟨t, more, behind⟩ := compressed_leads f _ _ _ _ out all stop h first runs rfl rfl (shows.other rfl rfl)
    exact ⟨t, (Leads.step runs go).trans more, behind.ended rfl⟩
  · -- With codes of its own
    obtain ⟨⟨⟨literals, distances⟩, j⟩, head, h⟩ := bind_ok h
    simp only at h
    unfold codesInBlock at head
    obtain ⟨a, one, head⟩ := bind_ok head
    obtain ⟨c, two, head⟩ := bind_ok head
    obtain ⟨d, three, head⟩ := bind_ok head
    simp only at head
    obtain ⟨_, most, head⟩ := bind_ok head
    obtain ⟨_, _, head⟩ := bind_ok head
    obtain ⟨sizes, listed, head⟩ := bind_ok head
    obtain ⟨_, whole, head⟩ := bind_ok head
    obtain ⟨⟨lengths, k⟩, found, head⟩ := bind_ok head
    simp only at head
    obtain ⟨_, ending, head⟩ := bind_ok head
    obtain ⟨_, right, head⟩ := bind_ok head
    obtain ⟨_, far, head⟩ := bind_ok head
    cases head
    let order' := (Array.range 19).map fun s => ((order.zip sizes).lookup s).getD 0
    let first : State := { s with
      last := decide (b = 1)
      bit := s.bit + 3 + 14 + 3 * (d + 4)
      next := .lengths (codes order') (a + 257) (a + 257 + (c + 1)) #[] }
    have go : advance f s = .ok first := by
      simp only [advance, next, start, read_ok last, read_ok type, read_ok one, read_ok two, read_ok three, bind, Except.bind]
      simp only [need_ok (rule_ok most), mapM_ok _ listed, need_ok (rule_ok whole)]
      rfl
    have more := lengths_leads f (codes order') (a + 257) (a + 257 + (c + 1)) _ _ #[] lengths j found (by show 0 < _; omega)
      (of_decide_eq_true (rule_ok ending)) (rule_ok right) (rule_ok far) first runs rfl rfl
    let second : State := { first with
      bit := j
      next := .symbols (codes (lengths.extract 0 (a + 257))) (codes (lengths.extract (a + 257) (a + 257 + (c + 1)))) }
    obtain ⟨t, rest, behind⟩ := compressed_leads f _ _ _ _ out all stop h second runs rfl rfl (shows.other rfl rfl)
    exact ⟨t, ((Leads.step runs go).trans more).trans rest, behind.ended rfl⟩
  · cases h

theorem blocks_leads (f : File) (fuel i : Nat) (out all : ByteArray) (stop : Nat) (h : blocks f {} fuel i out = .ok (all, stop))
    (s : State) (runs : s.status = .running) (next : s.next = .block) (bit : s.bit = i) (shows : Shows out s) :
    ∃ t, Leads f s t ∧ t.status = .complete ∧ t.bit = stop ∧ Shows all t := by
  induction fuel generalizing i out s with
  | zero => cases h
  | succ fuel ih =>
    unfold blocks at h
    obtain ⟨⟨some, j⟩, data, h⟩ := bind_ok h
    obtain ⟨b, last, h⟩ := bind_ok h
    obtain ⟨t, more, ended⟩ := block_leads f i b out some j data last s runs next bit shows
    by_cases is : b = 1
    · rw [ite_eq_left is] at h
      cases h
      exact ⟨t, more, by rw [ended.status, ite_eq_left is], ended.bit, ended.shows⟩
    · rw [ite_eq_right is] at h
      obtain ⟨u, rest, complete⟩ := ih j some h t (by rw [ended.status, ite_eq_right is]) ended.next ended.bit ended.shows
      exact ⟨u, more.trans rest, complete⟩

/-- If the definition has bytes, the program completes and knows the sources of exactly these. -/
theorem shown (f : File) (data : ByteArray) (stop : Nat) (h : unchecked f 0 = .ok (data, stop)) :
    ∃ m, (steps f m {}).status = .complete ∧ Shows data (steps f m {}) ∧ ((steps f m {}).bit + 7) / 8 = stop := by
  unfold unchecked at h
  obtain ⟨cmf, one, h⟩ := bind_ok h
  obtain ⟨flg, two, h⟩ := bind_ok h
  obtain ⟨_, method, h⟩ := bind_ok h
  obtain ⟨_, window, h⟩ := bind_ok h
  obtain ⟨_, remainder, h⟩ := bind_ok h
  obtain ⟨_, dictionary, h⟩ := bind_ok h
  obtain ⟨⟨all, bit⟩, found, h⟩ := bind_ok h
  cases h
  have method := of_decide_eq_true (rule_ok method)
  have window := of_decide_eq_true (rule_ok window)
  have remainder := of_decide_eq_true (rule_ok remainder)
  have dictionary := of_decide_eq_true (rule_ok dictionary)
  have go : advance f {} = .ok { ({} : State) with bit := 16, next := .block } := by
    simp only [advance, read_ok one, read_ok two, bind, Except.bind]
    simp [need, method, window, remainder, dictionary, pure, Except.pure]
  obtain ⟨t, more, complete, place, shows⟩ := blocks_leads f _ _ .empty data bit found { ({} : State) with bit := 16, next := .block }
    rfl rfl rfl ⟨rfl, fun p hp => absurd hp (Nat.not_lt_zero p)⟩
  obtain ⟨m, rfl⟩ := (Leads.step rfl go).trans more
  exact ⟨m, complete, shows, by rw [place]⟩

theorem statement : Statement := by
  intro f data stop h
  obtain ⟨m, complete, shows, place⟩ := shown f data stop h
  refine ⟨m, complete, shows.1, place, ?_⟩
  intro output follows p hp
  rw [follows.only shows.2 p (by rw [shows.1]; exact hp)]
  cases data with
  | mk data =>
    show data[p]! = data[p]'hp
    exact getElem!_pos data p hp

/- ---- Pieces ---- -/

/-- More bytes only make a difference if some were missing. -/
def Keeps (a b : Try α) : Prop := a = .error .short ∨ a = b

theorem Keeps.bind {a b : Try α} {g k : α → Try β} (h : Keeps a b) (each : ∀ v, Keeps (g v) (k v)) : Keeps (a >>= g) (b >>= k) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · cases a with
    | error e => exact .inr rfl
    | ok v => exact each v

theorem Keeps.refl (a : Try α) : Keeps a a := .inr rfl

/-- What somebody could read stays the same. -/
def Grows (a b : Read α) : Prop := ∀ v, a = .ok v → b = .ok v

theorem Grows.bind {a b : Read α} {g k : α → Read β} (h : Grows a b) (each : ∀ v, Grows (g v) (k v)) : Grows (a >>= g) (b >>= k) := by
  intro v found
  obtain ⟨u, first, rest⟩ := bind_ok found
  rw [h u first]
  exact each u v rest

theorem Grows.refl (a : Read α) : Grows a a := fun _ h => h

theorem Grows.keeps {a b : Read α} (h : Grows a b) : Keeps (read a) (read b) := by
  cases e : a with
  | error x => exact .inl rfl
  | ok v => rw [h v e]; exact .inr rfl

theorem byte_grows (f more : File) (i : Nat) : Grows (byte f i) (byte (f ++ more) i) := by
  intro v h
  unfold byte at h ⊢
  split at h
  · rename_i inside
    cases h
    rw [dite_eq_left_of_eq_true (by simp; omega)]
    simp [ByteArray.getElem_append_left, inside]
  · cases h

theorem little_grows (f more : File) (i n : Nat) : Grows (little f i n) (little (f ++ more) i n) := by
  induction n generalizing i with
  | zero => exact .refl _
  | succ n ih => exact (byte_grows f more i).bind fun _ => (ih (i + 1)).bind fun _ => .refl _

theorem lowBit_grows (f more : File) (i : Nat) : Grows (lowBit f i) (lowBit (f ++ more) i) :=
  (byte_grows f more _).bind fun _ => .refl _

theorem lowBits_grows (f more : File) (i n : Nat) : Grows (lowBits f i n) (lowBits (f ++ more) i n) := by
  induction n generalizing i with
  | zero => exact .refl _
  | succ n ih => exact (lowBit_grows f more i).bind fun _ => (ih (i + 1)).bind fun _ => .refl _

theorem symbol_grows (f more : File) (codes : Codes) (i v : Nat) : Grows (symbol f codes i v) (symbol (f ++ more) codes i v) := by
  induction codes generalizing i v with
  | nil => exact .refl _
  | cons c codes ih =>
    unfold symbol
    refine (lowBit_grows f more i).bind fun b => ?_
    dsimp only
    split
    · exact .refl _
    · exact ih _ _

/-- If there are enough bits, more of them don't change what a symbol is. -/
theorem symbol_same (f more : File) (codes : Codes) (i v : Nat) (enough : i + codes.length ≤ 8 * f.size) :
    symbol (f ++ more) codes i v = symbol f codes i v := by
  induction codes generalizing i v with
  | nil => rfl
  | cons c codes ih =>
    simp only [List.length_cons] at enough
    have bit : ∃ b, lowBit f i = .ok b := by
      have : i / 8 < f.size := by omega
      exact ⟨f[i / 8].toNat / 2 ^ (i % 8) % 2, by simp [lowBit, byte, this, bind, Except.bind, pure, Except.pure]⟩
    obtain ⟨b, bit⟩ := bit
    unfold symbol
    rw [bit, lowBit_grows f more i b bit]
    simp only [bind, Except.bind]
    split
    · rfl
    · exact ih _ _ (by omega)

theorem decode_keeps (f more : File) (codes : Codes) (i : Nat) : Keeps (decode f codes i) (decode (f ++ more) codes i) := by
  by_cases enough : i + codes.length ≤ 8 * f.size
  · right
    have : i + codes.length ≤ 8 * (f ++ more).size := by simp; omega
    unfold decode
    rw [symbol_same f more codes i 0 enough]
    simp only [ite_eq_left enough, ite_eq_left this]
  · unfold decode
    cases e : symbol f codes i with
    | ok found => rw [symbol_grows f more codes i 0 found e]; exact .inr rfl
    | error x => simp only [ite_eq_right enough]; exact .inl rfl

theorem valueOf_keeps (f more : File) (table : Array (Nat × Nat)) (s i : Nat) : Keeps (valueOf f table s i) (valueOf (f ++ more) table s i) := by
  unfold valueOf
  split
  · exact .refl _
  · exact (lowBits_grows f more _ _).keeps.bind fun _ => .refl _

theorem mapM_keeps {g k : α → Try β} (each : ∀ a, Keeps (g a) (k a)) (l : List α) : Keeps (l.mapM g) (l.mapM k) := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact (each a).bind fun _ => ih.bind fun _ => .refl _

theorem start_keeps (f more : File) (s : State) : Keeps (start f s) (start (f ++ more) s) := by
  unfold start
  refine (lowBit_grows f more _).keeps.bind fun last => (lowBits_grows f more _ _).keeps.bind fun type => ?_
  split
  · exact (little_grows f more _ _).keeps.bind fun _ => (little_grows f more _ _).keeps.bind fun _ => .refl _
  · exact .refl _
  · refine (lowBits_grows f more _ _).keeps.bind fun _ => (lowBits_grows f more _ _).keeps.bind fun _ => (lowBits_grows f more _ _).keeps.bind fun _ => ?_
    exact (Keeps.refl _).bind fun _ => (mapM_keeps (fun _ => (lowBits_grows f more _ _).keeps) _).bind fun _ => .refl _
  · exact .refl _

theorem more_keeps (f more' : File) (first : Codes) (done : Array Nat) (i : Nat) : Keeps (more f first done i) (more (f ++ more') first done i) := by
  unfold more
  refine (decode_keeps f more' _ _).bind fun (c, j) => ?_
  simp only
  split
  · exact (Keeps.refl _).bind fun _ => (lowBits_grows f more' _ _).keeps.bind fun _ => .refl _
  · exact (lowBits_grows f more' _ _).keeps.bind fun _ => .refl _
  · exact (lowBits_grows f more' _ _).keeps.bind fun _ => .refl _
  · exact .refl _

theorem token_keeps (f more : File) (s : State) (literals distances : Codes) : Keeps (token f s literals distances) (token (f ++ more) s literals distances) := by
  unfold token
  refine (decode_keeps f more _ _).bind fun (c, j) => ?_
  simp only
  split
  · exact .refl _
  · split
    · exact .refl _
    · exact (valueOf_keeps f more _ _ _).bind fun _ => (decode_keeps f more _ _).bind fun _ => (valueOf_keeps f more _ _ _).bind fun _ => .refl _

theorem pieces : Pieces := by
  intro f more s enough
  have keeps : Keeps (advance f s) (advance (f ++ more) s) := by
    unfold advance
    split
    · exact (byte_grows f more _).keeps.bind fun _ => (byte_grows f more _).keeps.bind fun _ => .refl _
    · exact start_keeps f more s
    · exact (byte_grows f more _).keeps.bind fun _ => .refl _
    · exact (more_keeps f more _ _ _).bind fun _ => .refl _
    · exact token_keeps f more s _ _
  unfold step at enough ⊢
  split
  · rfl
  · rename_i runs
    rcases keeps with missing | same
    · rw [ite_eq_right runs, missing] at enough
      exact absurd rfl enough
    · rw [same]

/-- info: 'Kotsubu.Spec.Streams.statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms statement
/-- info: 'Kotsubu.Spec.Streams.pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pieces

end Kotsubu.Spec.Streams
