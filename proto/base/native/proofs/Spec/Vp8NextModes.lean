import Spec.Vp8SmallModes

/-! # The modes, skip bit and segment of a VP8 macroblock

The segment and skip bit depend on settings from the frame header. The
brightness tree chooses either one prediction or a further sixteen reads.
The color tree follows in both cases. -/

namespace Kotsubu.Spec.Vp8.Places

/-- Use a completed read at the start of a longer one. -/
theorem Reads.step {data : File} {r : Reader α} {p : StateM Coder β} {store : α → β} {valid : α → Prop}
    {k : α → Reader γ} {d e : Decoder} {y : γ} (a : Reads data r p store valid)
    (g : (coderOf d).good) (hd : d.data = data) (h : (r >>= k) d = .ok (y, e)) :
    ∃ x n, k x n = .ok (y, e) ∧ p (coderOf d) = (store x, coderOf n) ∧
      valid x ∧ (coderOf n).good ∧ n.data = data := by
  simp only [Bind.bind, StateT.bind, Except.bind] at h
  split at h
  · contradiction
  next pair hr =>
    obtain ⟨x, n⟩ := pair
    exact ⟨x, n, h, a g hd hr⟩

namespace Mode

variable {data : File}

def segment (p : Option (Array Nat)) : Reader Nat :=
  match p with
  | some probs => mbSegmentTree.read probs
  | none => pure 0

theorem segments {p : Option (Array Nat)} (valid : ∀ a ∈ p, a.size = 3 ∧ ∀ v ∈ a, v < 256) :
    Reads data (segment p) (nextSegment data p) id (· < 4) := by
  cases p with
  | none => exact Reads.result rfl (by decide)
  | some p =>
    intro d e x g hd h
    have lt := Updates.entry (valid p rfl).2 (by decide)
    simp only [segment, mbSegmentTree, Tree.read] at h
    simp only [nextSegment, id_eq]
    obtain ⟨b, m, h, eq, g, hd⟩ := step_ok (lt _) g hd h
    cases b <;> simp [eq] at h ⊢
    all_goals
      obtain ⟨b, n, h, eq, g, hd⟩ := step_ok (lt _) g hd h
      cases b <;> simp [eq] at h ⊢
    all_goals
      obtain ⟨rfl, rfl⟩ := h
      simp [g, hd]

def skip (p : Option Nat) : Reader Bool :=
  match p with
  | some q => readBool q
  | none => pure false

def skipBit (p : Option Nat) (data : File) (c : Coder) : Bool × Coder :=
  match p with
  | none => (false, c)
  | some q => bool data q c

theorem skipped {p : Option Nat} (v : ∀ q ∈ p, q < 256) :
    Reads data (skip p) (skipBit p data) id (fun _ => True) := by
  cases p with
  | none => exact Reads.result rfl trivial
  | some q => exact Reads.bit (v q rfl)

theorem color :
    Reads data (uvModeTree.read kfUvModeProb) (nextColor data) modeNumber (fun _ => True) := by
  intro d e x g hd h
  simp only [uvModeTree, Tree.read, show kfUvModeProb[0]! = 142 by rfl,
    show kfUvModeProb[1]! = 114 by rfl, show kfUvModeProb[2]! = 183 by rfl] at h
  simp only [nextColor]
  repeat' first
    | (obtain ⟨b, n, h, eq, g, hd⟩ := step_ok (by decide) g hd h
       cases b <;> simp [eq] at h ⊢)
    | (obtain ⟨rfl, rfl⟩ := h
       simp [modeNumber, MbMode.context, smallNumber, g, hd])

def brightness (data : File) (c : Coder) : Option Nat × Coder :=
  let (large, c) := bool data 145 c
  if large then
    let (b, c) := bool data 156 c
    let (bit, c) := bool data (if b then 128 else 163) c
    let v := if b then (if bit then 1 else 3) else (if bit then 2 else 0)
    (some v, c)
  else (none, c)

theorem luma :
    Reads data (kfYmodeTree.read kfYmodeProb) (brightness data) (·.map modeNumber) (fun _ => True) := by
  intro d e x g hd h
  simp only [kfYmodeTree, Tree.read, show kfYmodeProb[0]! = 145 by rfl,
    show kfYmodeProb[1]! = 156 by rfl, show kfYmodeProb[2]! = 163 by rfl, show kfYmodeProb[3]! = 128 by rfl] at h
  simp only [brightness]
  repeat' first
    | (obtain ⟨b, n, h, eq, g, hd⟩ := step_ok (by decide) g hd h
       cases b <;> simp [eq] at h ⊢)
    | (obtain ⟨rfl, rfl⟩ := h
       simp [modeNumber, MbMode.context, smallNumber, g, hd])

def subblocks (a l : Option MbHeader) (y : Option MbMode) : Reader (Array BMode) :=
  match y with
  | some m => pure (.replicate 16 m.context)
  | none => readBModes a l

def blocksOf (y : Option MbMode) (ms : Array BMode) : Squares :=
  ⟨bottom ms, rightEdge ms, if y.isNone then ms.map smallNumber else #[]⟩

def squares (data : File) (up side : Array Nat) (y : Option Nat) (c : Coder) : Squares × Coder :=
  match y with
  | some v => (⟨.replicate 4 v, .replicate 4 v, #[]⟩, c)
  | none => readSmall data up side c

theorem square_modes {a l : Option MbHeader} (fit : neighboursFit a l) (y : Option MbMode) :
    Reads data (subblocks a l y) (squares data (upOf a) (sideOf l) (y.map modeNumber))
      (blocksOf y) (fun ms => ms.size = 16) := by
  cases y with
  | none =>
    intro d e x g hd h
    subst data
    exact small_modes a l d e x fit g h
  | some mode =>
    have ok : Squares.mk (.replicate 4 (modeNumber mode)) (.replicate 4 (modeNumber mode)) #[] =
        blocksOf (some mode) (.replicate 16 mode.context) := by cases mode <;> decide +kernel
    exact Reads.result ok (by simp)

/-- Expose the five reads in the same order as the definition. -/
theorem calls (p : ModeProbs) (data : File) (up side : Array Nat) (c : Coder) :
    nextModes p data up side c =
    (let (s, c) := nextSegment data p.segments c
     let (sk, c) := skipBit p.skip data c
     let (y, c) := brightness data c
     let (ms, c) := squares data up side y c
     let (uv, c) := nextColor data c
     (⟨ms.up, ms.side, ⟨s, sk, y.getD 10, uv, ms.small⟩⟩, c)) := by
  delta nextModes brightness skipBit squares
  generalize bool = bit, nextSegment = seg, nextColor = uv, readSmall = small
  as_aux_lemma =>
    dsimp only
    cases he : p.skip <;> simp only
    all_goals split <;> simp_all

def readAll (h : Header) (a l : Option MbHeader) : Reader MbHeader := do
  let s ← segment (modeProbsOf h).segments
  let sk ← skip (modeProbsOf h).skip
  let y ← kfYmodeTree.read kfYmodeProb
  let ms ← subblocks a l y
  let color ← uvModeTree.read kfUvModeProb
  return ⟨s, sk, y, ms, color⟩

theorem same_after {r : Reader α} {f g : α → Reader β} (h : ∀ x, f x = g x) :
    (r >>= f) = (r >>= g) := by rw [funext h]

theorem grouped (h : Header) (a l : Option MbHeader) :
    macroblockHeader h a l = readAll h a l := by
  simp only [macroblockHeader, readAll, segment, skip, subblocks, modeProbsOf]
  cases h.segmentation.probs <;> cases h.probSkipFalse
  all_goals
    apply same_after
    intro s
    apply same_after
    intro sk
    apply same_after
    intro y
    cases y <;> rfl

end Mode

theorem next_modes : NextModes := by
  intro h a l d e mb valid fit g success
  rw [Mode.grouped, Mode.readAll] at success
  obtain ⟨s, d₁, success, es, hs, g, hd⟩ := (Mode.segments valid.1).step g rfl success
  obtain ⟨sk, d₂, success, ek, _, g, hd⟩ := (Mode.skipped valid.2).step g hd success
  obtain ⟨y, d₃, success, ey, _, g, hd⟩ := Mode.luma.step g hd success
  obtain ⟨ms, d₄, success, em, hm, g, hd⟩ := (Mode.square_modes fit y).step g hd success
  obtain ⟨uv, d₅, success, ec, _, g, hd⟩ := Mode.color.step g hd success
  simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at success
  obtain ⟨rfl, rfl⟩ := success
  refine ⟨?_, hm, hs, g, hd⟩
  simp only [Mode.calls, es, ek, ey, em, ec, id_eq]
  rfl

/-- info: 'Kotsubu.Spec.Vp8.Places.next_modes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms next_modes

end Kotsubu.Spec.Vp8.Places
