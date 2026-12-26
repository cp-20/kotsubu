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
