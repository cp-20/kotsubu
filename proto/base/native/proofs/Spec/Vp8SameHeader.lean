import Spec.Vp8SameChances
import Spec.Vp8Partitions

/-! # The header of a VP8 frame, from its first bytes to the partitions

`header_same` is about everything that vp8_open() reads. The other proofs about the header are for its parts. -/

namespace Kotsubu.Spec.Vp8.HeaderSame

open HeaderFollowed
open Places (Coder bool extra decision nextBits nextSigned readHeader readSegments readSmoothing readSteps readChances byContext firstPart openParts little16 little24 Span Parts Settings)

variable {any : Any} {data : File}

/-- The bytes of a file as the program in C sees them -/
def bytesOf (f : File) (i : Nat) : Nat := (f.get! i).toNat

theorem byte_less (f : File) (i : Nat) : bytesOf f i < 256 := (f.get! i).toNat_lt

/- ---- The first ten bytes ---- -/

def FirstPartSame : Prop :=
  ∀ (any : Any) (s : State) (f : File) (w h : Nat), f.size < 2 ^ 32 →
    vp8FirstPart any s (bytesOf f) f.size w h = match firstPart f w h with | none => -1 | some n => (n : Int)

theorem flags : ∀ b, b < 256 → ((b &&& 25 = 16) ↔ b % 2 = 0 ∧ b / 8 % 2 = 0 ∧ b / 16 % 2 = 1) := by decide +kernel

theorem first_part_same : FirstPartSame := by
  intro any s f w h size
  have b (i : Nat) : bytesOf f i < 256 := byte_less f i
  have b0 := b 0; have b1 := b 1; have b2 := b 2; have b6 := b 6; have b7 := b 7; have b8 := b 8; have b9 := b 9
  have same (i : Nat) (v : UInt8) : f.get! i ≠ v ↔ bytesOf f i ≠ v.toNat := by
    unfold bytesOf
    rw [Ne, Ne, UInt8.toNat_inj]
  have t : little24 f 0 = bytesOf f 0 + 256 * bytesOf f 1 + 65536 * bytesOf f 2 := rfl
  have wide : little16 f 6 = bytesOf f 6 + 256 * bytesOf f 7 := rfl
  have high : little16 f 8 = bytesOf f 8 + 256 * bytesOf f 9 := rfl
  have key : (little24 f 0 &&& 1) = bytesOf f 0 % 2 := by rw [Nat.and_one_is_mod, t]; omega
  have version : (little24 f 0 >>> 1 &&& 7) = bytesOf f 0 / 2 % 8 := by
    rw [show 7 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, t]; omega
  have shown : (little24 f 0 >>> 4 &&& 1) = bytesOf f 0 / 16 % 2 := by rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, t]; omega
  have first : little24 f 0 >>> 5 = bytesOf f 0 / 32 + 8 * bytesOf f 1 + 2048 * bytesOf f 2 := by rw [Nat.shiftRight_eq_div_pow, t]; omega
  have w2 : (little16 f 6 &&& 0x3fff) = bytesOf f 6 + 256 * (bytesOf f 7 % 64) := by
    rw [show 0x3fff = 2 ^ 14 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, wide]; omega
  have h2 : (little16 f 8 &&& 0x3fff) = bytesOf f 8 + 256 * (bytesOf f 9 % 64) := by
    rw [show 0x3fff = 2 ^ 14 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, high]; omega
  -- The same for the numbers of the program in C
  have m (v : Nat) : Int.tmod (v : Int) 64 = (v % 64 : Nat) := by rw [Int.tmod_eq_emod_of_nonneg (by omega)]; omega
  have d : ((bytesOf f 0 : Nat) : Int).tdiv 32 = (bytesOf f 0 / 32 : Nat) := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  have low : (((bytesOf f 0 : Nat) : Int) % 2 ^ 32).toNat = bytesOf f 0 := by omega
  have small : (bytesOf f 0 &&& 25) < 256 := Nat.lt_of_le_of_lt Nat.and_le_left b0
  have bm : Int.bmod ((bytesOf f 0 &&& 25 : Nat) : Int) (2 ^ 32) = (bytesOf f 0 &&& 25 : Nat) := Int.bmod_eq_of_le (by omega) (by omega)
  have all := flags _ b0
  by_cases short : f.size < 10
  · simp [vp8FirstPart, firstPart, short]
  have total : ((((bytesOf f 0 / 32 : Nat) : Int) + 8 * (bytesOf f 1 : Nat) + 2048 * (bytesOf f 2 : Nat)) % 2 ^ 32).toNat = bytesOf f 0 / 32 + 8 * bytesOf f 1 + 2048 * bytesOf f 2 := by omega
  have rest : (f.size + (2 ^ 32 - 10)) % 2 ^ 32 = f.size - 10 := by omega
  -- Both ask for the same.
  let good := (bytesOf f 0 % 2 = 0 ∧ bytesOf f 0 / 8 % 2 = 0 ∧ bytesOf f 0 / 16 % 2 = 1) ∧ bytesOf f 3 = 157 ∧ bytesOf f 4 = 1 ∧ bytesOf f 5 = 42 ∧
    bytesOf f 6 + 256 * (bytesOf f 7 % 64) = w ∧ bytesOf f 8 + 256 * (bytesOf f 9 % 64) = h ∧ bytesOf f 0 / 32 + 8 * bytesOf f 1 + 2048 * bytesOf f 2 ≤ f.size - 10
  have c : vp8FirstPart any s (bytesOf f) f.size w h = if good then ((bytesOf f 0 / 32 + 8 * bytesOf f 1 + 2048 * bytesOf f 2 : Nat) : Int) else -1 := by
    -- simp doesn't end with the 2 ^ 32 in it.
    unfold vp8FirstPart
    rw [low, bm]
    simp only [m, d]
    have number : (((bytesOf f 0 / 32 : Nat) : Int) + 8 * (bytesOf f 1 : Nat)) + 2048 * (bytesOf f 2 : Nat) = ((bytesOf f 0 / 32 + 8 * bytesOf f 1 + 2048 * bytesOf f 2 : Nat) : Int) := by omega
    simp only [total, rest]
    by_cases g : good
    · rw [if_neg, if_pos g]
      · exact number
      · simp only [good, ← all] at g
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
        clear low bm total rest size
        omega
    · rw [if_pos, if_neg g]
      simp only [good, ← all] at g
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
      clear low bm total rest size
      omega
  have l : firstPart f w h = if good then some (bytesOf f 0 / 32 + 8 * bytesOf f 1 + 2048 * bytesOf f 2) else none := by
    unfold firstPart
    simp only [short, ite_false, key, version, shown, first, w2, h2]
    by_cases g : good
    · rw [if_neg, if_pos g]
      simp only [Bool.or_eq_true, decide_eq_true_eq, same]
      obtain ⟨⟨g1, g2, g3⟩, g4, g5, g6, g7, g8, g9⟩ := g
      simp only [g4, g5, g6]
      simp
      omega
    · rw [if_pos, if_neg g]
      simp only [Bool.or_eq_true, decide_eq_true_eq, same]
      have e3 : (157 : UInt8).toNat = 157 := rfl
      have e4 : (1 : UInt8).toNat = 1 := rfl
      have e5 : (42 : UInt8).toNat = 42 := rfl
      simp only [good] at g
      simp only [e3, e4, e5]
      omega
  rw [c, l]
  by_cases g : good
  · rw [if_pos g, if_pos g]
  · rw [if_neg g, if_neg g]

/-- The first partition is behind these ten bytes. Its decoder has no bits yet, only the 1 behind them, at the top of the word. -/
theorem begin_file (s : State) (first : Nat) (small : first < 2 ^ 31) : let t := vp8BeginFile any s first
    t.saidSource.«end» = 10 + first ∧ t.saidBools.«at» = 10 ∧ t.saidBools.value = 2 ^ 63 ∧ t.saidBools.range = 255 ∧
    t.saidFile = s.saidFile ∧ t.saidPhase = s.saidPhase := by
  have positive : decide ((first : Int) < 0) = false := decide_eq_false (by omega)
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  simp only [vp8BeginFile, positive, Bool.false_eq_true, ite_false]
  omega

/- ---- The partitions behind the first one ---- -/

/-- All eight places, unless a size is wrong before. 8 is VP8_BAD_PARTS. -/
def partsRun (any : Any) (file : Nat → Nat) (s : State) (v : Nat) : State :=
  (List.range 8).foldl (fun s _ => if s.saidPhase = 8 then s else vp8PartAnswer any s file) (vp8PartsAnswer any s v)

structure KnowParts (p : Parts) (last : Nat) (s : State) : Prop where
  last : s.saidParts.last = last
  bytes : s.saidParts.bytes = p.bytes
  first : ∀ i, i < 8 → s.saidParts.first i = p.spans[i]!.first
  stop : ∀ i, i < 8 → s.saidParts.stop i = p.spans[i]!.stop

/-- `sizes` is the end of the first partition, and v the number of the header that says how many follow. -/
def PartsSame : Prop :=
  ∀ (any : Any) (f : File) (s : State) (sizes v : Nat), v < 4 → f.size ≤ 2 ^ 28 → sizes ≤ f.size →
    s.saidFile.size = f.size → s.saidSource.«end» = sizes → s.saidPhase ≠ 8 →
    let t := partsRun any (bytesOf f) s v
    let last := (1 <<< v) - 1
    t = { s with saidParts := t.saidParts, saidPhase := t.saidPhase } ∧
    match openParts f sizes last with
    | none => t.saidPhase = 8
    | some p => t.saidPhase ≠ 8 ∧ KnowParts p last t

/-- What both know after n places, with the next one at pos -/
structure Placed (f : File) (sizes last : Nat) (spans : Array Span) (pos : Nat) (s : State) : Prop where
  phase : s.saidPhase ≠ 8
  size : s.saidFile.size = f.size
  sizes : s.saidSource.«end» = sizes
  last : s.saidParts.last = last
  count : s.saidParts.count = spans.size
  place : s.saidParts.«at» = pos
  inside : pos ≤ f.size
  first : ∀ i, i < spans.size → s.saidParts.first i = spans[i]!.first
  stop : ∀ i, i < spans.size → s.saidParts.stop i = spans[i]!.stop

theorem part_same {f : File} {sizes last pos : Nat} {spans : Array Span} {s : State} (small : f.size ≤ 2 ^ 28) (before : sizes ≤ f.size) (hl : last < 8)
    (less : spans.size < 8) (h : Placed f sizes last spans pos s) :
    let t := vp8PartAnswer any s (bytesOf f)
    t = { s with saidParts := t.saidParts, saidPhase := t.saidPhase } ∧ t.saidParts.bytes = s.saidParts.bytes ∧
    match Places.Partition.step f sizes last (spans, pos) spans.size with
    | none => t.saidPhase = 8
    | some (more, next) => Placed f sizes last more next t ∧ more.size = spans.size + 1 := by
  intro t
  have inside := h.inside
  have left : (s.saidFile.size + (2 ^ 32 - s.saidParts.«at»)) % 2 ^ 32 = f.size - pos := by rw [h.size, h.place]; omega
  have index : s.saidParts.count.toNat = spans.size := by rw [h.count]; omega
  -- The number of bytes
  let n := if spans.size < last then min (little24 f (sizes + 3 * spans.size)) (f.size - pos) else f.size - pos
  have length : ((if (decide (s.saidParts.count < s.saidParts.last)) then (vp8PartBytes any s (bytesOf f) s.saidParts.count) else ((s.saidFile.size + (2 ^ 32 - s.saidParts.«at»)) % 2 ^ 32)) : Nat) = n := by
    rw [left]
    simp only [n, h.count, h.last, decide_eq_true_eq]
    by_cases sized : spans.size < last
    · rw [if_pos (by omega), if_pos sized]
      have here : (sizes + ((3 * ((spans.size : Nat) : Int)) % 2 ^ 32).toNat) % 2 ^ 32 = sizes + 3 * spans.size := by omega
      have n1 : (sizes + 3 * spans.size + 1) % 2 ^ 32 = sizes + 3 * spans.size + 1 := by omega
      have n2 : (sizes + 3 * spans.size + 2) % 2 ^ 32 = sizes + 3 * spans.size + 2 := by omega
      have b0 := byte_less f (sizes + 3 * spans.size)
      have b1 := byte_less f (sizes + 3 * spans.size + 1)
      have b2 := byte_less f (sizes + 3 * spans.size + 2)
      have all : little24 f (sizes + 3 * spans.size) = bytesOf f (sizes + 3 * spans.size) + 256 * bytesOf f (sizes + 3 * spans.size + 1) + 65536 * bytesOf f (sizes + 3 * spans.size + 2) := rfl
      simp only [vp8PartBytes, h.sizes, here, n1, n2, left, decide_eq_true_eq]
      rw [all]
      split <;> omega
    · rw [if_neg (by omega), if_neg sized]
  have whole : t = if ((s.saidParts.count == s.saidParts.last) && (!(n != 0))) then { s with saidPhase := 8 } else
      { s with saidParts := { s.saidParts with
        first := fun k => if k = spans.size then pos else s.saidParts.first k
        stop := fun k => if k = spans.size then pos + n else s.saidParts.stop k
        «at» := pos + n
        count := s.saidParts.count + 1 } } := by
    have le : n ≤ f.size - pos := by simp only [n]; split <;> omega
    have add : (pos + n) % 2 ^ 32 = pos + n := by omega
    simp only [t, vp8PartAnswer, length, index]
    split
    · rfl
    · simp only [h.place, add]
  have step : Places.Partition.step f sizes last (spans, pos) spans.size =
      if spans.size ≠ last ∨ 0 < n then some (spans.push ⟨pos, pos + n⟩, pos + n) else none := by
    simp only [Places.Partition.step, n]
    by_cases ok : spans.size ≠ last ∨ 0 < (if spans.size < last then min (little24 f (sizes + 3 * spans.size)) (f.size - pos) else f.size - pos)
    · simp [guard, ok]
    · simp [guard, ok]
  have le : n ≤ f.size - pos := by simp only [n]; split <;> omega
  rw [step]
  by_cases ok : spans.size ≠ last ∨ 0 < n
  · have cond : ((s.saidParts.count == s.saidParts.last) && (!(n != 0))) = false := by
      rw [h.count, h.last]
      rcases ok with ok | ok
      · have : (((spans.size : Nat) : Int) == ((last : Nat) : Int)) = false := by simp; omega
        simp [this]
      · have : (n != 0) = true := by simp; omega
        simp [this]
    rw [cond] at whole
    simp only [Bool.false_eq_true, ite_false] at whole
    rw [whole, if_pos ok]
    refine ⟨rfl, rfl, ⟨h.phase, h.size, h.sizes, h.last, ?_, rfl, by omega, ?_, ?_⟩, by simp⟩
    · simp [h.count]
    · intro i hi
      rw [Places.pushed]
      show (if i = spans.size then pos else s.saidParts.first i) = _
      by_cases here : i = spans.size
      · simp [here]
      · simp only [here, ite_false]; exact h.first i (by simp at hi; omega)
    · intro i hi
      rw [Places.pushed]
      show (if i = spans.size then pos + n else s.saidParts.stop i) = _
      by_cases here : i = spans.size
      · simp [here]
      · simp only [here, ite_false]; exact h.stop i (by simp at hi; omega)
  · have cond : ((s.saidParts.count == s.saidParts.last) && (!(n != 0))) = true := by
      rw [h.count, h.last]
      have a : spans.size = last := by omega
      have b : n = 0 := by omega
      simp [a, b]
    rw [cond] at whole
    simp only [ite_true] at whole
    rw [whole, if_neg ok]
    exact ⟨rfl, rfl, rfl⟩

theorem parts_same : PartsSame := by
  intro any f s sizes v hv small before size source phase t last
  have hl : last < 8 := by
    simp only [last]
    obtain rfl | rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    all_goals decide
  have power : ((1 : Int) * 2 ^ ((v : Int)).toNat - 1) = (last : Nat) := by
    simp only [last]
    obtain rfl | rfl | rfl | rfl : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
    all_goals decide
  have at_ : (s.saidSource.«end» + ((3 * ((last : Nat) : Int)) % 2 ^ 32).toNat) % 2 ^ 32 = sizes + 3 * last := by rw [source]; omega
  have begun : vp8PartsAnswer any s v = if sizes + 3 * last ≥ f.size then
        { s with saidParts := { s.saidParts with last := last, «at» := sizes + 3 * last, count := 0 }, saidPhase := 8 }
      else { s with saidParts := { s.saidParts with last := last, «at» := sizes + 3 * last, count := 0, bytes := f.size - (sizes + 3 * last) } } := by
    simp only [vp8PartsAnswer, power, at_, size, decide_eq_true_eq]
    split
    · rfl
    · have : (f.size + (2 ^ 32 - (sizes + 3 * last))) % 2 ^ 32 = f.size - (sizes + 3 * last) := by omega
      simp only [this]
  by_cases none : sizes + 3 * last ≥ f.size
  · -- There is nothing behind the sizes.
    rw [if_pos none] at begun
    have stays (n : Nat) (u : State) (h : u.saidPhase = 8) : (List.range n).foldl (fun s _ => if s.saidPhase = 8 then s else vp8PartAnswer any s (bytesOf f)) u = u := by
      induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ, List.foldl_append, ih]; simp [h]
    have e : t = _ := (stays 8 _ (by rw [begun])).trans begun
    have lean : openParts f sizes last = Option.none := by
      simp [openParts, guard, show ¬sizes + 3 * last < f.size by omega]
    rw [lean, e]
    exact ⟨rfl, rfl⟩
  rw [if_neg none] at begun
  let u : State := { s with saidParts := { s.saidParts with last := last, «at» := sizes + 3 * last, count := 0, bytes := f.size - (sizes + 3 * last) } }
  have steps (n : Nat) (hn : n ≤ 8) :
      let w := (List.range n).foldl (fun s _ => if s.saidPhase = 8 then s else vp8PartAnswer any s (bytesOf f)) u
      w = { u with saidParts := w.saidParts, saidPhase := w.saidPhase } ∧ w.saidParts.bytes = u.saidParts.bytes ∧
      match (List.range n).foldlM (Places.Partition.step f sizes last) (#[], sizes + 3 * last) with
      | Option.none => w.saidPhase = 8
      | some (spans, pos) => Placed f sizes last spans pos w ∧ spans.size = n := by
    induction n with
    | zero =>
      refine ⟨rfl, rfl, ⟨phase, size, source, rfl, rfl, rfl, by omega, fun i hi => by simp at hi, fun i hi => by simp at hi⟩, rfl⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldlM_append]
      generalize (List.range n).foldl (fun s _ => if s.saidPhase = 8 then s else vp8PartAnswer any s (bytesOf f)) u = w at h1 h2 h3 ⊢
      cases found : (List.range n).foldlM (Places.Partition.step f sizes last) (#[], sizes + 3 * last) with
      | none =>
        rw [found] at h3
        have h3 : w.saidPhase = 8 := h3
        simp only [List.foldl_cons, List.foldl_nil, h3, ite_true, Option.bind_eq_bind, Option.bind_none]
        exact ⟨by rw [← h3]; exact h1, h2, trivial⟩
      | some pair =>
        obtain ⟨spans, pos⟩ := pair
        rw [found] at h3
        obtain ⟨placed, count⟩ := h3
        obtain ⟨g1, g2, g3⟩ := part_same (any := any) small before hl (by omega) placed
        have on : ¬w.saidPhase = 8 := placed.phase
        simp only [List.foldl_cons, List.foldl_nil, on, ite_false, List.foldlM_cons, List.foldlM_nil, Option.bind_eq_bind, Option.bind_some, bind_pure]
        rw [count] at g3
        refine ⟨?_, g2.trans h2, ?_⟩
        · rw [g1, h1]
        · cases next : Places.Partition.step f sizes last (spans, pos) n with
          | none => rw [next] at g3; exact g3
          | some pair => obtain ⟨more, stop⟩ := pair; rw [next] at g3; exact g3
  obtain ⟨h1, h2, h3⟩ := steps 8 (Nat.le_refl _)
  have e : t = (List.range 8).foldl (fun s _ => if s.saidPhase = 8 then s else vp8PartAnswer any s (bytesOf f)) u := by
    show partsRun any (bytesOf f) s v = _
    unfold partsRun
    rw [begun]
  have lean : openParts f sizes last = ((List.range 8).foldlM (Places.Partition.step f sizes last) (#[], sizes + 3 * last)).map fun x => ⟨f.size - (sizes + 3 * last), x.1⟩ := by
    unfold openParts
    have ok : sizes + 3 * last < f.size := by omega
    simp only [guard, ok, ite_true, pure_bind]
    show (do let x ← (List.range 8).foldlM (Places.Partition.step f sizes last) (#[], sizes + 3 * last); pure (⟨f.size - (sizes + 3 * last), x.1⟩ : Parts)) = _
    cases (List.range 8).foldlM (Places.Partition.step f sizes last) (#[], sizes + 3 * last) <;> rfl
  rw [← e] at h1 h2 h3
  refine ⟨by rw [h1], ?_⟩
  rw [lean]
  cases found : (List.range 8).foldlM (Places.Partition.step f sizes last) (#[], sizes + 3 * last) with
  | none => rw [found] at h3; exact h3
  | some pair =>
    obtain ⟨spans, pos⟩ := pair
    rw [found] at h3
    obtain ⟨placed, count⟩ := h3
    exact ⟨placed.phase, placed.last, h2, fun i hi => placed.first i (by omega), fun i hi => placed.stop i (by omega)⟩

/- ---- The whole header ---- -/

/-- The program in C from the first number of the header to the last one. The functions and their order are those of read_header() in
    vp8/decoder.c, where each part begins when the one before is over. -/
def HeaderRun (any : Any) (data : File) (file : Nat → Nat) (x y : State × Coder) : Prop :=
  ∃ a b d, Runs (segmentPart any) data (vp8SaysSegments any x.1, (nextBits data 2 x.2).2) a ∧ (segmentPart any).over a.1 ∧
    Runs (filterPart any) data (vp8SaysSmoothing any a.1, a.2) b ∧ (filterPart any).over b.1 ∧
    let count := nextBits data 2 b.2
    let parts := partsRun any file (vp8FilterLevel any b.1) count.1
    parts.saidPhase ≠ 8 ∧
    let base := nextBits data 7 count.2
    Runs (quantPart any) data (vp8QuantBase any parts base.1, base.2) d ∧ (quantPart any).over d.1 ∧
    let e := allContexts any data (vp8QuantStep any d.1, (nextBits data 1 d.2).2)
    let skips := nextBits data 1 e.2
    let skip := if skips.1 ≠ 0 then nextBits data 8 skips.2 else (0, skips.2)
    y = ({ e.1 with saidProbs.skips := skips.1, saidProbs.skip := skip.1 }, skip.2)

/-- What the program in C knows about the settings at the end. With each number for `any`, that is all of them. The first four facts are those that
    the program for modes begins with, `KnowProbs` in Vp8SameModes.lean. -/
structure KnowSettings (any : Any) (r : Settings) (s : State) : Prop where
  map : s.saidProbs.map ≠ 0 ↔ r.modes.segments.isSome
  segment : ∀ a ∈ r.modes.segments, ∀ k, k < 3 → s.saidProbs.segment k = a[k]!
  skips : s.saidProbs.skips ≠ 0 ↔ r.modes.skip.isSome
  skip : ∀ v ∈ r.modes.skip, s.saidProbs.skip = v
  simple : s.saidFilter.simple = r.simple.toNat
  limits : limitsThere any s = r.limits[limitPlace any / 2]![limitPlace any % 2]!
  steps : let two := r.steps[stepPlace any / 8]![stepPlace any / 2 % 4]!
    s.saidQuant.selected = (if stepPlace any % 2 = 0 then two.1 else two.2 : Nat)
  chances : ∀ kind band context i : Nat, kind < 4 → band < 8 → context < 3 → i < 11 →
    any.chance = (kind * 8 + band) * 64 + context * 16 + i → s.saidChances.value = (byContext r.chances)[kind]![band]![context]![i]!

/-- If the program in Lean finds the partitions, the one in C reads the same numbers, and both know the same settings and partitions. Otherwise
    it stops there, too. -/
def HeaderSame : Prop :=
  ∀ (any : Any) (data f : File) (s : State) (c : Coder) (sizes : Nat),
    f.size ≤ 2 ^ 28 → sizes ≤ f.size → s.saidFile.size = f.size → s.saidSource.«end» = sizes → s.saidPhase ≠ 8 →
    let (r, last) := readHeader data c
    ∀ p, openParts f sizes r.lastPart = some p →
      ∃ t, HeaderRun any data (bytesOf f) (s, c) (t, last) ∧ KnowSettings any r t ∧ KnowParts p r.lastPart t

/-- What these numbers don't change -/
theorem filter_keeps (s : State) (v : Int) : let t := vp8FilterAnswer any s v
    (t.saidProbs, t.saidFile, t.saidSource, t.saidPhase) = (s.saidProbs, s.saidFile, s.saidSource, s.saidPhase) := by
  unfold vp8FilterAnswer
  simp only
  repeat' split
  all_goals rfl

theorem segment_keeps (s : State) (v : Int) : let t := vp8SegmentAnswer any s v
    (t.saidFile, t.saidSource, t.saidPhase) = (s.saidFile, s.saidSource, s.saidPhase) := by
  unfold vp8SegmentAnswer vp8SaysMap vp8SegmentNext
  simp only
  repeat' split
  all_goals rfl

theorem level_keeps (s : State) : let t := vp8FilterLevel any s
    t.saidProbs = s.saidProbs ∧ t.saidFile = s.saidFile ∧ t.saidSource = s.saidSource ∧ t.saidPhase = s.saidPhase := by
  simp only [vp8FilterLevel, and_self]

theorem selected_keeps (s : State) (step : Int) : let t := { s with saidQuant.selected := step }
    t.saidProbs = s.saidProbs ∧ t.saidFilter = s.saidFilter ∧ t.saidParts = s.saidParts := ⟨rfl, rfl, rfl⟩

theorem step_keeps (s : State) : let t := vp8QuantStep any s
    t.saidProbs = s.saidProbs ∧ t.saidFilter = s.saidFilter ∧ t.saidParts = s.saidParts := by
  unfold vp8QuantStep
  exact selected_keeps s _

/-- One read after the other -/
theorem run_bind {α β : Type} (p : StateM Coder α) (k : α → StateM Coder β) (c : Coder) : (p >>= k) c = k (p c).1 (p c).2 := rfl

theorem header_same : HeaderSame := by
  intro any data f s c sizes small before size source phase
  rcases e1 : nextBits data 2 c with ⟨u1, c1⟩
  obtain ⟨a, r1, over1, know1⟩ := segments_ok (any := any) (data := data) (vp8SaysSegments any s) c1 (segments_start s)
  rcases e2 : readSegments data c1 with ⟨seg, c2⟩
  rw [e2] at r1 know1
  simp only at r1 know1
  obtain ⟨b, r2, simple, level, sharpness, changes, sharp, over2, know2, limits⟩ := filter_ok (any := any) (data := data) seg a.saidSegments (vp8SaysSmoothing any a) c2 (filter_start a)
  rcases e3 : readSmoothing data seg c2 with ⟨smooth, c3⟩
  rw [e3] at r2 limits
  simp only at r2 limits
  subst limits
  rcases e4 : nextBits data 2 c3 with ⟨v, c4⟩
  have hv : v < 4 := by have := Follows.bits_less data 2 c3; rw [e4] at this; exact this
  rcases e5 : nextBits data 7 c4 with ⟨base, c5⟩
  rcases e6 : ((Array.range 5).mapM fun _ => nextSigned data 4 : StateM Coder (Array Int)) c5 with ⟨delta, c6⟩
  rcases e7 : nextBits data 1 c6 with ⟨u7, c7⟩
  rcases e8 : readChances data c7 with ⟨rows, c8⟩
  rcases e9 : bool data 128 c8 with ⟨skips, c9⟩
  have one : nextBits data 1 c8 = (skips.toNat, c9) := by
    show extra data [128] 0 c8 = _
    simp [extra, e9]
  let skip : Option Nat × Coder := if skips then (some (nextBits data 8 c9).1, (nextBits data 8 c9).2) else (none, c9)
  have steps : readSteps data seg c4 = ((Array.range 4).map (stepsFor seg base delta), c6) := by
    unfold readSteps
    rw [run_bind, e5, run_bind, e6]
    rfl
  have whole : readHeader data c = ((⟨⟨seg.probs, skip.1⟩, simple, (limitsOf seg simple level sharpness changes).2, (1 <<< v) - 1,
      (Array.range 4).map (stepsFor seg base delta), rows⟩ : Settings), skip.2) := by
    have e9 : decision data 128 c8 = (skips, c9) := e9
    unfold readHeader
    rw [run_bind, e1]
    dsimp only
    rw [run_bind, e2]
    dsimp only
    rw [run_bind, e3]
    dsimp only [limitsOf]
    rw [run_bind, e4]
    dsimp only
    rw [run_bind, steps]
    dsimp only
    rw [run_bind, e7]
    dsimp only
    rw [run_bind, e8]
    dsimp only
    rw [run_bind, e9]
    cases skips <;> rfl
  rw [whole]
  simp only
  intro p opened
  -- The segments stay as they are from here on.
  have k1 : a.saidProbs = b.saidProbs ∧ a.saidFile = b.saidFile ∧ a.saidSource = b.saidSource ∧ a.saidPhase = b.saidPhase := by
    have h (f : State → SaidProbs × SaidFile × SaidSource × Int) (all : ∀ s v, f (vp8FilterAnswer any s v) = f s) (start : f (vp8SaysSmoothing any a) = f a) : f b = f a :=
      (Runs.keeps (m := filterPart any) (f := f) all r2).trans start
    have := h (fun s => (s.saidProbs, s.saidFile, s.saidSource, s.saidPhase)) filter_keeps rfl
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1.symm, this.2.1.symm, this.2.2.1.symm, this.2.2.2.symm⟩
  have k0 : a.saidFile = s.saidFile ∧ a.saidSource = s.saidSource ∧ a.saidPhase = s.saidPhase := by
    have := Runs.keeps (m := segmentPart any) (f := fun s => (s.saidFile, s.saidSource, s.saidPhase)) segment_keeps r1
    simp only [Prod.mk.injEq] at this
    exact ⟨this.1, this.2.1, this.2.2⟩
  have own : b.saidSegments = a.saidSegments := know2.before
  obtain ⟨l1, l2, l3⟩ := limits_right (any := any) (r := seg) (s := b) (i := 13) sharp (by rw [own]; exact know1.level) (by rw [own]; exact know1.absolute) (by rw [own]; exact know2)
  -- The partitions
  obtain ⟨u0, u1, u2, u3⟩ := level_keeps (any := any) b
  generalize eu : vp8FilterLevel any b = u at l1 l2 l3 u0 u1 u2 u3
  have u1 : u.saidFile.size = f.size := by rw [u1, ← k1.2.1, k0.1]; exact size
  have u2 : u.saidSource.«end» = sizes := by rw [u2, ← k1.2.2.1, k0.2.1]; exact source
  have u3 : u.saidPhase ≠ 8 := by rw [u3, ← k1.2.2.2, k0.2.2]; exact phase
  obtain ⟨p1, p2⟩ := parts_same any f u sizes v hv small before u1 u2 u3
  rw [opened] at p2
  obtain ⟨p2, p3⟩ := p2
  generalize ew : partsRun any (bytesOf f) u v = w at p1 p2 p3
  -- The steps
  obtain ⟨d, r3, five, know3⟩ := quant_ok (any := any) (data := data) w.saidSegments base (vp8QuantBase any w base) c5 ⟨rfl, rfl, fun k hk => by simp at hk, rfl⟩
  rw [e6] at r3 five know3
  simp only at r3 five know3
  have k3 := Runs.keeps (m := quantPart any) (f := fun s => (s.saidProbs, s.saidFilter, s.saidParts)) (fun _ _ => rfl) r3
  simp only [Prod.mk.injEq] at k3
  have w1 : w.saidSegments = a.saidSegments := by rw [p1]; exact l3.trans own
  have w2 : w.saidProbs = a.saidProbs := by rw [p1]; exact u0.trans k1.1.symm
  have w3 : w.saidFilter = u.saidFilter := by rw [p1]
  have d1 : d.saidSegments = a.saidSegments := know3.before.trans w1
  have s1 := steps_right (any := any) (r := seg) (s := d) five (by rw [d1]; exact know1.step) (by rw [d1]; exact know1.absolute) ⟨know3.count, know3.base, know3.changes, rfl⟩
  -- The probabilities
  obtain ⟨m1, m2, m3⟩ := step_keeps (any := any) d
  generalize eq : vp8QuantStep any d = q at s1 m1 m2 m3
  obtain ⟨q1, q2, q3⟩ := chances_ok (any := any) (data := data) q c7
  rw [e8] at q1 q2 q3
  simp only at q1 q2 q3
  generalize ez : allContexts any data (q, c7) = z at q1 q3
  have z1 : z.1.saidProbs = a.saidProbs := by rw [q3.same]; show q.saidProbs = _; rw [m1, k3.1]; exact w2
  have z2 : z.1.saidFilter = u.saidFilter := by rw [q3.same]; show q.saidFilter = _; rw [m2, k3.2.1]; exact w3
  have z3 : z.1.saidParts = w.saidParts := by rw [q3.same]; exact m3.trans k3.2.2
  have z4 : z.1.saidQuant = q.saidQuant := by rw [q3.same]
  have over3 : d.saidQuant.count = 5 := by rw [know3.count, five]; rfl
  refine ⟨{ z.1 with saidProbs.skips := skips.toNat, saidProbs.skip := (if skips.toNat ≠ 0 then nextBits data 8 c9 else (0, c9)).1 }, ?_, ?_, ?_⟩
  · refine ⟨(a, c2), (b, c3), (d, c6), by rw [e1]; exact r1, over1, r2, over2, ?_⟩
    simp only [e4]
    rw [eu, ew]
    refine ⟨p2, ?_⟩
    simp only [e5, e7]
    refine ⟨r3, over3, ?_⟩
    rw [eq, ez, q1, one]
    refine Prod.ext rfl ?_
    show skip.2 = _
    cases skips <;> rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show z.1.saidProbs.map ≠ 0 ↔ _; rw [z1]; exact know1.map
    · intro x hx k hk; show z.1.saidProbs.segment k = _; rw [z1]; exact know1.segment x hx k hk
    · cases skips <;> simp [skip]
    · intro x hx
      cases skips with
      | false => cases hx
      | true => exact (Option.some.inj hx)
    · show z.1.saidFilter.simple = _; rw [z2]; exact l2
    · have : limitsThere any { z.1 with saidProbs.skips := skips.toNat, saidProbs.skip := (if skips.toNat ≠ 0 then nextBits data 8 c9 else (0, c9)).1 } = limitsThere any u := by
        simp only [limitsThere, vp8Outer, vp8Inner, vp8Interior, vp8Rough, z2]
      rw [this]; exact l1
    · show z.1.saidQuant.selected = _
      rw [z4, s1]
      have less : stepPlace any / 8 < 4 := by have : stepPlace any < 32 := Nat.mod_lt _ (by decide); omega
      have entry : ((Array.range 4).map (stepsFor seg base delta))[stepPlace any / 8]! = stepsFor seg base delta (stepPlace any / 8) := by
        rw [getElem!_pos _ _ (by simp [less]), Array.getElem_map, Array.getElem_range]
      simp only [entry]
    · intro kind band context i hk hb hc hi place
      exact chance_right q3 q2 kind band context i hk hb hc hi place
  · exact ⟨by show z.1.saidParts.last = _; rw [z3]; exact p3.last, by show z.1.saidParts.bytes = _; rw [z3]; exact p3.bytes,
      fun i hi => by show z.1.saidParts.first i = _; rw [z3]; exact p3.first i hi, fun i hi => by show z.1.saidParts.stop i = _; rw [z3]; exact p3.stop i hi⟩

/-- info: 'Kotsubu.Spec.Vp8.HeaderSame.header_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms header_same
/-- info: 'Kotsubu.Spec.Vp8.HeaderSame.first_part_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms first_part_same

end Kotsubu.Spec.Vp8.HeaderSame
