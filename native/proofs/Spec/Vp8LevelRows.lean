import Spec.Vp8Places

/-! # The levels of all macroblocks in a VP8 frame as a small program

The definition keeps the levels of all macroblocks, and looks back at them for the contexts of
the next ones. Our reader only keeps which blocks have levels: one set of 25 bits for each column
of macroblocks, and one for the last macroblock in the row. The program here does the same.
`macroblock` is about one macroblock, `next` puts it behind the others, and `levelRow` and
`levelRows` do that for a row and for a frame.

`LevelRows` says that it gives the levels of the definition, for all frames where the definition
has a result. What the modes say about each macroblock, the probabilities and the states at the
beginning of all partitions are inputs. That the C code does the same as this program is not a
part of this file. -/

namespace Kotsubu.Spec.Vp8.Places

/-- What the modes of a macroblock say about its levels -/
structure Kind where
  /-- It has none, and nothing about them is in the data. -/
  skipped : Bool
  /-- One prediction for all of its brightness. Then it has the block Y2. -/
  hasY2 : Bool
  deriving Repr, DecidableEq, Inhabited

def levelKind (mb : MbHeader) : Kind := { skipped := mb.skip, hasY2 := mb.yMode.isSome }

instance : Inhabited Coder := ⟨0, 0, 0⟩

/-- A macroblock with levels in no block -/
def noLevels (c : Coder) : Found := { status := .complete, coder := c, full := fun _ => false, levels := fun _ _ => 0 }

instance : Inhabited Found := ⟨noLevels default⟩

/-- Read the levels of a macroblock. `above` and `left` tell which blocks have levels there. -/
def macroblock (probs : Array (Array (Array (Array Nat)))) (data : File) (kind : Kind) (above left : Nat → Bool) (c : Coder) : Found :=
  if kind.skipped then noLevels c else blocks probs data c kind.hasY2 above left

/-- What the next macroblocks have to know: which blocks have levels. If there was no Y2, the last
    one before it still counts. -/
def keep (hasY2 : Bool) (before full : Nat → Bool) (i : Nat) : Bool := if i = 0 ∧ !hasY2 then before 0 else full i

/-- The state between two macroblocks -/
structure Reading where
  status : Status
  /-- The state of the partition with this row -/
  coder : Coder
  /-- Which blocks have levels in the last macroblock of each column -/
  above : Array (Nat → Bool)
  /-- and in the last one of this row -/
  left : Nat → Bool
  /-- All macroblocks until now -/
  found : Array Found

/-- Read macroblock x of a row. -/
def next (probs : Array (Array (Array (Array Nat)))) (data : File) (kinds : Nat → Kind) (s : Reading) (x : Nat) : Reading :=
  if s.status ≠ .complete then s
  else
    let kind := kinds x
    let f := macroblock probs data kind s.above[x]! s.left s.coder
    { status := f.status
      coder := f.coder
      above := s.above.set! x (keep kind.hasY2 s.above[x]! f.full)
      left := keep kind.hasY2 s.left f.full
      found := s.found.push f }

/-- A row of w macroblocks. Nothing on its left has levels. -/
def levelRow (probs : Array (Array (Array (Array Nat)))) (data : File) (kinds : Nat → Kind) (w : Nat) (s : Reading) (c : Coder) : Reading :=
  (List.range w).foldl (next probs data kinds) { s with coder := c, left := fun _ => false }

/-- The partitions take turns. Each one goes on where it was. -/
def levelRows (probs : Array (Array (Array (Array Nat)))) (data : Array File) (kinds : Nat → Kind) (w h : Nat) (coders : Array Coder) : Reading × Array Coder :=
  let start : Reading := { status := .complete, coder := coders[0]!, above := .replicate w fun _ => false, left := fun _ => false, found := #[] }
  (List.range h).foldl (init := (start, coders)) fun (s, coders) y =>
    let k := y % coders.size
    let s := levelRow probs data[k]! (fun x => kinds (y * w + x)) w s coders[k]!
    (s, coders.set! k s.coder)

/-- The program has found the levels of the definition, and knows which blocks have some. Without Y2, block 0 has none. -/
def Found.gives (f : Found) (hasY2 : Bool) (r : Residue) : Prop :=
  f.status = .complete ∧ r.y2.isSome = hasY2 ∧
    ∀ i, i < 25 → f.full i = !(Residue.block r (r.y2.getD []) i).isEmpty ∧
      ∀ k, k < 16 → f.levels i k = placed (if hasY2 ∧ 1 ≤ i ∧ i < 17 then 1 else 0) (Residue.block r (r.y2.getD []) i) k

/-- If the definition gives the levels of a frame, the program is complete with the same ones for each macroblock. -/
def LevelRows : Prop :=
  ∀ (header : Header) (w h : Nat) (mbs : Array MbHeader) (partitions : Array Decoder) (residues : Array Residue),
    (∀ k : Nat, small header.coeffProbs[k]!) → 0 < partitions.size → (∀ k, k < partitions.size → (coderOf partitions[k]!).good) →
    readResidues header w h mbs partitions = .ok residues →
    let (s, _) := levelRows header.coeffProbs (partitions.map (·.data)) (fun i => levelKind mbs[i]!) w h (partitions.map coderOf)
    s.status = .complete ∧ residues.size = w * h ∧ s.found.size = w * h ∧
      ∀ i, i < w * h → s.found[i]!.gives mbs[i]!.yMode.isSome residues[i]!

/- ---- Proofs ---- -/

/-- Reading many things is reading all but the last one, and then the last one. -/
theorem reads_last {f : β → Nat → Reader β} {init : β} {n : Nat} {d e : Decoder} {b : β} (h : (List.range (n + 1)).foldlM f init d = .ok (b, e)) :
    ∃ a o, (List.range n).foldlM f init d = .ok (a, o) ∧ f a n o = .ok (b, e) := by
  rw [List.range_succ, List.foldlM_append] at h
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · simp at h
  next r hr =>
  obtain ⟨a, o⟩ := r
  refine ⟨a, o, hr, ?_⟩
  simp only [List.foldlM_cons, List.foldlM_nil, bind, StateT.bind, Except.bind] at h
  split at h
  · simp at h
  next r hr2 =>
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact hr2

/-- The same without a decoder -/
theorem does_last {f : β → Nat → Read β} {init : β} {n : Nat} {b : β} (h : (List.range (n + 1)).foldlM f init = .ok b) :
    ∃ a, (List.range n).foldlM f init = .ok a ∧ f a n = .ok b := by
  rw [List.range_succ, List.foldlM_append] at h
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  next a ha =>
  refine ⟨a, ha, ?_⟩
  simp only [List.foldlM_cons, List.foldlM_nil, bind, Except.bind] at h
  split at h
  · simp at h
  next r hr => simpa [pure, Except.pure] using hr.trans (by simpa [pure, Except.pure] using h)

theorem has_y2 {probs : Array (Array (Array (Array Nat)))} {hasY2 : Bool} {above left : Option Residue} {aboveY2 leftY2 : Levels} {d e : Decoder} {r : Residue}
    (h : residualData probs hasY2 above left aboveY2 leftY2 d = .ok (r, e)) : r.y2.isSome = hasY2 := by
  unfold residualData at h
  simp only [bind, StateT.bind, Except.bind] at h
  split at h
  · simp at h
  next r0 h0 =>
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, _⟩ := h
  cases hasY2
  · simp only [given, Bool.false_eq_true, ite_false, pure, StateT.pure, Except.pure, Except.ok.injEq] at h0
    subst h0; rfl
  · simp only [given, ite_true, Functor.map, StateT.map, bind, Except.bind] at h0
    split at h0
    · simp at h0
    simp only [pure, Except.pure, Except.ok.injEq] at h0
    subst h0; rfl

/-- Only the 25 blocks of the neighbours matter. -/
theorem blocks_same (probs : Array (Array (Array (Array Nat)))) (data : File) (c : Coder) (hasY2 : Bool) {above left above2 left2 : Nat → Bool}
    (ha : ∀ b, b < 25 → above b = above2 b) (hl : ∀ b, b < 25 → left b = left2 b) : blocks probs data c hasY2 above left = blocks probs data c hasY2 above2 left2 := by
  have places : ∀ i, i < 25 → (blockAbove i).2 < 25 ∧ (blockLeft i).2 < 25 := by decide
  have one (f : Found) (i : Nat) (hi : i < 25) : block probs data hasY2 above left f i = block probs data hasY2 above2 left2 f i := by
    have a : (if (blockAbove i).1 then f.full else above) (blockAbove i).2 = (if (blockAbove i).1 then f.full else above2) (blockAbove i).2 := by
      split
      · rfl
      · exact ha _ (places i hi).1
    have l : (if (blockLeft i).1 then f.full else left) (blockLeft i).2 = (if (blockLeft i).1 then f.full else left2) (blockLeft i).2 := by
      split
      · rfl
      · exact hl _ (places i hi).2
    unfold block
    simp only [a, l]
  have all (n : Nat) (hn : n ≤ 25) (f : Found) : (List.range n).foldl (block probs data hasY2 above left) f = (List.range n).foldl (block probs data hasY2 above2 left2) f := by
    induction n with
    | zero => simp only [List.range_zero, List.foldl_nil]
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil]
      exact one _ n (by omega)
  unfold blocks
  exact all 25 (Nat.le_refl _) _

/-- What the definition knows about the last macroblock before this one, and about the last Y2 before it -/
def before (last : Option Residue) (known : Array Residue) (places : List Nat) : Nat → Bool := fullIn last (lastY2 known places)

theorem no_neighbour : ∀ b, b < 25 → fullIn none [] b = false := by decide

theorem lastY2_push (known : Array Residue) (r : Residue) (places : List Nat) (h : ∀ i ∈ places, i < known.size) : lastY2 (known.push r) places = lastY2 known places := by
  unfold lastY2
  congr 1
  induction places with
  | nil => rfl
  | cons i rest ih =>
    have here : (known.push r)[i]! = known[i]! := by
      have := h i (by simp)
      simp [getElem!_def, Array.getElem?_push, Nat.ne_of_lt this]
    simp only [List.findSome?_cons, here, ih (fun j hj => h j (by simp [hj]))]

/-- After a macroblock, the program knows the same as the definition about it and the last Y2. -/
theorem keep_right {f : Found} {hasY2 : Bool} {r : Residue} (g : f.gives hasY2 r) (known : Array Residue) (places : List Nat) (h : ∀ i ∈ places, i < known.size)
    (old : Nat → Bool) (last : Option Residue) (same : ∀ b, b < 25 → old b = before last known places b) (b : Nat) (hb : b < 25) :
    keep hasY2 old f.full b = before (some r) (known.push r) (known.size :: places) b := by
  obtain ⟨_, y2, all⟩ := g
  have here : (known.push r)[known.size]! = r := by simp
  have first : lastY2 (known.push r) (known.size :: places) = r.y2.getD (lastY2 known places) := by
    rw [← lastY2_push known r places h]
    unfold lastY2
    simp only [List.findSome?_cons, here]
    cases r.y2 <;> rfl
  unfold before fullIn keep
  rw [first]
  by_cases zero : b = 0
  · subst zero
    cases hasY2
    · have none : r.y2 = none := by simpa using y2
      have := same 0 (by omega)
      simpa [none, before, fullIn, Residue.block] using this
    · obtain ⟨levels, some⟩ := Option.isSome_iff_exists.mp y2
      have := (all 0 (by omega)).1
      simpa [some, Residue.block] using this
  · have := (all b hb).1
    simpa [zero, Residue.block] using this

/-- The places of the macroblocks above this one, and of those on its left -/
def column (w i : Nat) : List Nat := (List.range (i / w)).map fun n => i - (n + 1) * w
def rowBefore (w i : Nat) : List Nat := (List.range (i % w)).map fun n => i - (n + 1)

theorem column_less {w i j : Nat} (h : j ∈ column w i) : j + w ≤ i := by
  simp only [column, List.mem_map, List.mem_range] at h
  obtain ⟨n, hn, rfl⟩ := h
  have : (n + 1) * w ≤ i := Nat.le_trans (Nat.mul_le_mul_right w hn) (Nat.div_mul_le_self i w)
  have : w ≤ (n + 1) * w := Nat.le_mul_of_pos_left w (by omega)
  omega

theorem column_next {w i : Nat} (hw : 0 < w) : column w (i + w) = i :: column w i := by
  unfold column
  rw [Nat.add_div_right i hw, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · omega
  · apply List.map_congr_left
    intro n _
    simp only [Function.comp, Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
    omega

theorem rowBefore_less {w i j : Nat} (h : j ∈ rowBefore w i) : j < i := by
  simp only [rowBefore, List.mem_map, List.mem_range] at h
  obtain ⟨n, hn, rfl⟩ := h
  have := Nat.mod_le i w
  omega

theorem rowBefore_next {w y x : Nat} (h : x + 1 < w) : rowBefore w (y * w + x + 1) = (y * w + x) :: rowBefore w (y * w + x) := by
  have a : (y * w + x + 1) % w = x + 1 := by rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  have b : (y * w + x) % w = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  unfold rowBefore
  rw [a, b, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro n _
  simp only [Function.comp, Nat.succ_eq_add_one]
  omega

/-- The program after n macroblocks, except for what is only known within a row -/
structure Same (w n : Nat) (mbs : Array MbHeader) (known : Array Residue) (s : Reading) : Prop where
  complete : s.status = .complete
  size : known.size = n
  found : s.found.size = n
  columns : s.above.size = w
  gives : ∀ i, i < n → s.found[i]!.gives mbs[i]!.yMode.isSome known[i]!
  above : ∀ i, n ≤ i → i < n + w → ∀ b, b < 25 → s.above[i % w]! b = before (neighbours w known i).1 known (column w i) b

/-- One macroblock -/
theorem next_ok {header : Header} (hp : ∀ k : Nat, small header.coeffProbs[k]!) {w y x : Nat} (hx : x < w) {mbs : Array MbHeader} {known known2 : Array Residue} {s : Reading}
    (same : Same w (y * w + x) mbs known s) (left : ∀ b, b < 25 → s.left b = before (neighbours w known (y * w + x)).2 known (rowBefore w (y * w + x)) b)
    {d e : Decoder} (g : (coderOf d).good) (coder : s.coder = coderOf d) (h : readResidue header w mbs known (y * w + x) d = .ok (known2, e)) :
    let t := next header.coeffProbs d.data (fun x => levelKind mbs[y * w + x]!) s x
    Same w (y * w + (x + 1)) mbs known2 t ∧ t.coder = coderOf e ∧ (coderOf e).good ∧ e.data = d.data ∧
      (x + 1 < w → ∀ b, b < 25 → t.left b = before (neighbours w known2 (y * w + (x + 1))).2 known2 (rowBefore w (y * w + (x + 1))) b) := by
  have hw : 0 < w := by omega
  have place : (y * w + x) % w = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  have up := same.above (y * w + x) (Nat.le_refl _) (by omega)
  rw [place] at up
  -- The residue of the definition, and what the program finds
  obtain ⟨r, rfl, gives, coder2, g2, hd2⟩ : ∃ r, known2 = known.push r ∧
      let f := macroblock header.coeffProbs d.data (levelKind mbs[y * w + x]!) s.above[x]! s.left s.coder
      f.gives mbs[y * w + x]!.yMode.isSome r ∧ f.coder = coderOf e ∧ (coderOf e).good ∧ e.data = d.data := by
    unfold readResidue at h
    simp only [bind, StateT.bind, Except.bind] at h
    split at h
    · simp at h
    next a ha =>
    obtain ⟨r, o⟩ := a
    simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨r, rfl, ?_⟩
    generalize mbs[y * w + x]! = mb at ha ⊢
    cases skip : mb.skip
    · simp only [given, skip, Bool.not_false, ite_true] at ha
      have m := macroblocks_right _ _ _ _ _ _ _ _ _ hp g ha
      simp only at m
      simp only [macroblock, levelKind, skip, Bool.false_eq_true, ite_false, coder]
      rw [blocks_same _ _ _ _ up left]
      unfold before column rowBefore
      exact ⟨⟨m.1, has_y2 ha, m.2.2.2.2⟩, m.2.1, m.2.2.1, m.2.2.2.1⟩
    · simp only [given, skip, Bool.not_true, Bool.false_eq_true, ite_false, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl⟩ := ha
      simp only [macroblock, levelKind, skip, ite_true, noLevels, coder]
      refine ⟨⟨rfl, ?_, ?_⟩, by trivial, g, by trivial⟩
      · cases mb.yMode.isSome <;> rfl
      · have none : ∀ hasY2 : Bool, ∀ i, i < 25 → Residue.block (.empty hasY2) ((Residue.empty hasY2).y2.getD []) i = [] := by decide
        intro i hi
        rw [none _ i hi]
        exact ⟨rfl, fun k _ => (placed_none _ k).symm⟩
  unfold next
  rw [ite_eq_right (by simp [same.complete])]
  simp only at gives coder2 ⊢
  generalize macroblock header.coeffProbs d.data (levelKind mbs[y * w + x]!) s.above[x]! s.left s.coder = f at gives coder2 ⊢
  have size := same.size
  have pushed (i : Nat) (hi : i < y * w + x) : (known.push r)[i]? = known[i]? := by simp [Array.getElem?_push, size, Nat.ne_of_lt hi]
  have last : (known.push r)[y * w + x]? = some r := by simp [← size]
  refine ⟨⟨gives.1, by simp [size]; omega, by simp [same.found]; omega, by simp [same.columns], ?_, ?_⟩, coder2, g2, hd2, ?_⟩
  · intro i hi
    by_cases here : i = y * w + x
    · subst here
      have a : (s.found.push f)[y * w + x]! = f := by simp [← same.found]
      have b : (known.push r)[y * w + x]! = r := by simp [getElem!_def, last]
      rw [a, b]; exact gives
    · have a : (s.found.push f)[i]! = s.found[i]! := by simp [getElem!_def, Array.getElem?_push, same.found, here]
      have b : (known.push r)[i]! = known[i]! := by simp only [getElem!_def, pushed i (by omega)]
      rw [a, b]; exact same.gives i (by omega)
  · intro i low high b hb
    by_cases below : i = y * w + x + w
    · -- This macroblock is above.
      subst below
      have m : (y * w + x + w) % w = x := by rw [Nat.add_mod_right, place]
      have one : (neighbours w (known.push r) (y * w + x + w)).1 = some r := by simp [neighbours, last, show ¬y * w + x + w < w by omega]
      have := keep_right gives known (column w (y * w + x)) (fun j hj => by have := column_less hj; omega) s.above[x]! _ up b hb
      rw [m, one, column_next hw]
      simpa [getElem!_def, same.columns, hx, levelKind, size] using this
    · have other : i % w ≠ x := by
        intro eq
        have a := Nat.div_add_mod i w
        have : i / w = y := by
          have low2 : y ≤ i / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
          have high2 : i / w < y + 2 := (Nat.div_lt_iff_lt_mul hw).mpr (by simp only [Nat.add_mul]; omega)
          rcases (show i / w = y ∨ i / w = y + 1 by omega) with one | one
          · exact one
          · rw [one, eq, Nat.mul_add, Nat.mul_comm] at a; omega
        rw [this, eq, Nat.mul_comm] at a
        omega
      have a : (s.above.set! x (keep (levelKind mbs[y * w + x]!).hasY2 s.above[x]! f.full))[i % w]! = s.above[i % w]! := by simp [getElem!_def, Ne.symm other]
      have n : (neighbours w (known.push r) i).1 = (neighbours w known i).1 := by
        simp only [neighbours]
        split
        · rfl
        · exact pushed _ (by omega)
      rw [a, n]
      have := same.above i (by omega) (by omega) b hb
      unfold before at this ⊢
      rwa [lastY2_push _ _ _ (fun j hj => by have := column_less hj; omega)]
  · intro more b hb
    have inside : ¬(y * w + (x + 1)) % w = 0 := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt more]; omega
    have one : (neighbours w (known.push r) (y * w + (x + 1))).2 = some r := by
      unfold neighbours
      rw [ite_eq_right inside]
      exact last
    have := keep_right gives known (rowBefore w (y * w + x)) (fun j hj => by have := rowBefore_less hj; omega) s.left _ left b hb
    rw [one, ← Nat.add_assoc, rowBefore_next more]
    simpa [levelKind, size] using this

/-- A row -/
theorem row_ok {header : Header} (hp : ∀ k : Nat, small header.coeffProbs[k]!) {w y : Nat} {mbs : Array MbHeader} {known known2 : Array Residue} {s : Reading}
    (same : Same w (y * w) mbs known s) {d e : Decoder} (g : (coderOf d).good) (n : Nat) (hn : n ≤ w)
    (h : (List.range n).foldlM (fun known x => readResidue header w mbs known (y * w + x)) known d = .ok (known2, e)) :
    let t := (List.range n).foldl (next header.coeffProbs d.data (fun x => levelKind mbs[y * w + x]!)) { s with coder := coderOf d, left := fun _ => false }
    Same w (y * w + n) mbs known2 t ∧ t.coder = coderOf e ∧ (coderOf e).good ∧ e.data = d.data ∧
      (n < w → ∀ b, b < 25 → t.left b = before (neighbours w known2 (y * w + n)).2 known2 (rowBefore w (y * w + n)) b) := by
  induction n generalizing known2 e with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨same.complete, same.size, same.found, same.columns, same.gives, same.above⟩, rfl, g, rfl, fun _ b hb => ?_⟩
    simpa [before, neighbours, rowBefore, lastY2] using (no_neighbour b hb).symm
  | succ n ih =>
    obtain ⟨old, o, ho, one⟩ := reads_last h
    obtain ⟨s1, c1, g1, d1, l1⟩ := ih (by omega) ho
    rw [List.range_succ, List.foldl_append]
    have := next_ok hp (by omega) s1 (l1 (by omega)) g1 c1 one
    rw [d1] at this
    exact this

theorem levelRows_right : LevelRows := by
  intro header w h mbs partitions residues hp some good read
  unfold readResidues at read
  simp only [bind, Except.bind] at read
  split at read
  · simp at read
  next last hlast =>
  simp only [pure, Except.pure, Except.ok.injEq] at read
  subst read
  have all (n : Nat) : ∀ last, (List.range n).foldlM (fun (x : Array Residue × Array Decoder) y => (do
        let (known, decoder) ← ((List.range w).foldlM (fun known x => readResidue header w mbs known (y * w + x)) x.1).run x.2[y % x.2.size]!
        return (known, x.2.set! (y % x.2.size) decoder) : Read _)) (#[], partitions) = .ok last →
      let t := (List.range n).foldl (init := (({ status := .complete, coder := (partitions.map coderOf)[0]!, above := .replicate w fun _ => false, left := fun _ => false, found := #[] } : Reading), partitions.map coderOf))
        fun (s, coders) y =>
          let k := y % coders.size
          let s := levelRow header.coeffProbs (partitions.map (·.data))[k]! (fun x => levelKind mbs[y * w + x]!) w s coders[k]!
          (s, coders.set! k s.coder)
      Same w (n * w) mbs last.1 t.1 ∧ last.2.size = partitions.size ∧ t.2 = last.2.map coderOf ∧
        ∀ k, k < partitions.size → (coderOf last.2[k]!).good ∧ last.2[k]!.data = partitions[k]!.data := by
    induction n with
    | zero =>
      intro last h
      simp only [List.range_zero, List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
      subst h
      refine ⟨⟨rfl, by simp, by simp, by simp, by simp, ?_⟩, rfl, rfl, fun k hk => ⟨good k hk, rfl⟩⟩
      intro i _ hi b hb
      have less : i < w := by simpa using hi
      have : 0 < w := by omega
      simpa [before, neighbours, column, lastY2, less, Nat.div_eq_of_lt less, getElem!_def, Nat.mod_lt i this] using (no_neighbour b hb).symm
    | succ n ih =>
      intro last h
      obtain ⟨old, ho, one⟩ := does_last h
      obtain ⟨s1, size, c1, k1⟩ := ih old ho
      simp only [bind, Except.bind, StateT.run] at one
      split at one
      · simp at one
      next r hr =>
      obtain ⟨known, e⟩ := r
      simp only [pure, Except.pure, Except.ok.injEq] at one
      subst one
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      generalize (List.range n).foldl _ _ = t at s1 c1 ⊢
      obtain ⟨s, coders⟩ := t
      simp only at s1 c1 ⊢
      subst c1
      have less : n % old.2.size < old.2.size := Nat.mod_lt _ (by omega)
      obtain ⟨g, data⟩ := k1 (n % old.2.size) (by omega)
      have row := row_ok hp s1 g w (Nat.le_refl _) hr
      have c : (old.2.map coderOf)[n % (old.2.map coderOf).size]! = coderOf old.2[n % old.2.size]! := by simp [less]
      have f : (partitions.map (·.data))[n % (old.2.map coderOf).size]! = old.2[n % old.2.size]!.data := by
        rw [data]; simp [← size, less]
      simp only [levelRow, c, f]
      obtain ⟨r1, r2, r3, r4, _⟩ := row
      refine ⟨by rw [Nat.add_mul, Nat.one_mul]; exact r1, by simp [size], ?_, ?_⟩
      · rw [r2]; simp
      · intro k hk
        by_cases here : k = n % old.2.size
        · subst here
          have : (old.2.set! (n % old.2.size) e)[n % old.2.size]! = e := by simp [less]
          rw [this]; exact ⟨r3, r4.trans data⟩
        · have : (old.2.set! (n % old.2.size) e)[k]! = old.2[k]! := by simp [getElem!_def, Ne.symm here]
          rw [this]; exact k1 k hk
  have done := (all h last hlast).1
  rw [Nat.mul_comm] at done
  exact ⟨done.complete, done.size, done.found, done.gives⟩

/-- info: 'Kotsubu.Spec.Vp8.Places.levelRows_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms levelRows_right

/- ---- Examples ---- -/

/-- A frame with any kinds of macroblocks, and what the statement says about it -/
def frameChain (probs : Array (Array (Array (Array Nat)))) (w h count size seed : Nat) : Seen :=
  let mbs := (Array.range (w * h)).map fun i =>
    let x := (seed * 7919 + i * 31 + 1) * 48271 % 2147483647 * 48271 % 2147483647 / 64
    { segment := 0, skip := x % 4 = 0, yMode := if x / 4 % 2 = 0 then none else some .dc, bModes := #[], uvMode := .dc : MbHeader }
  let header : Header := { segmentation := {}, simpleFilter := false, filterLevel := 0, sharpness := 0, deltas := {}, partitions := count, quant := ⟨0, 0, 0, 0, 0, 0⟩, coeffProbs := probs, probSkipFalse := none }
  match (Array.range count).mapM fun k => Decoder.start (noise (seed * 8 + k) size) with
  | .error _ => {}
  | .ok partitions =>
    let (s, _) := levelRows probs (partitions.map (·.data)) (fun i => levelKind mbs[i]!) w h (partitions.map coderOf)
    match readResidues header w h mbs partitions with
    | .error (.damaged "a level of 0 has another level behind it") => { wrong := 1 }
    | .error _ => { used := 1 }
    | .ok residues =>
      let same := (List.range (w * h)).all fun i =>
        let r := residues[i]!
        let hasY2 := mbs[i]!.yMode.isSome
        let f := s.found[i]!
        f.status = .complete && (List.range 25).all fun b =>
          f.full b = !(Residue.block r (r.y2.getD []) b).isEmpty &&
            (List.range 16).all fun k => f.levels b k = placed (if hasY2 ∧ 1 ≤ b ∧ b < 17 then 1 else 0) (Residue.block r (r.y2.getD []) b) k
      { holds := s.status = .complete && residues.size = w * h && s.found.size = w * h && same, count := w * h
        whole := (s.found.map fun f => (List.range 25).countP f.full).sum }

/-- Frames of up to 5 × 7 macroblocks with 1 to 8 partitions -/
def frames (probs : Nat → Array (Array (Array (Array Nat)))) (size : Nat) : Seen :=
  Seen.sum ((List.range 32).map fun seed => frameChain (probs seed) (1 + seed % 5) (1 + seed % 7) [1, 2, 4, 8][seed / 3 % 4]! size seed)

#guard frames (fun _ => defaultCoeffProbs) 700 == { count := 346, whole := 1023 }
#guard frames (fun seed => (Array.range 4).map fun i => strange (4 * seed + i)) 3000 == { count := 115, whole := 852, wrong := 19 }

end Kotsubu.Spec.Vp8.Places
