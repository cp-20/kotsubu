import Std

/- A model of the arithmetic state in writer.h. The C writer keeps
   range = interval width - 1, and pending in [-8,0]. Number pending
   from zero here by setting room = pending + 8. Byte emission and
   the correctness of CLZ in the compiler are checked separately. -/
namespace Proxy.Word

def shift (width : Nat) := 7 - width.log2

-- For nonzero u32 inputs, clz returns 31 - floor(log₂ width).
theorem clzShift (width : Nat) : 31 - width.log2 - 24 = shift width := by
  unfold shift
  omega

set_option maxRecDepth 4096 in
private theorem normalized (w : Nat) (lo : 1 ≤ w) (hi : w ≤ 254) :
    128 ≤ w * 2 ^ shift w ∧ w * 2 ^ shift w ≤ 254 ∧ shift w ≤ 7 := by
  have table : ∀ x : Fin 255, 1 ≤ x.val →
      128 ≤ x.val * 2 ^ shift x.val ∧ x.val * 2 ^ shift x.val ≤ 254 ∧
      shift x.val ≤ 7 := by decide
  exact table ⟨w, by omega⟩ lo

def splitAt (r p : Nat) := (r * p) / 256 + 1

theorem uniform (r : Nat) : splitAt r 128 = r / 2 + 1 := by
  unfold splitAt
  omega

theorem initial : 0 + 254 + 1 ≤ 2 ^ (9 + 0) := by decide

/- Either side of the split is nonempty. The update below is generic in
   the offset and width, covering both the true and the false branch. -/
theorem branches (r p : Nat) (lo : 127 ≤ r) (hi : r ≤ 254) (prob : p ≤ 255) :
    let s := splitAt r p
    (1 ≤ s ∧ s ≤ 254 ∧ 0 + s ≤ r + 1) ∧
    (1 ≤ r + 1 - s ∧ r + 1 - s ≤ 254 ∧ s + (r + 1 - s) ≤ r + 1) := by
  have h := Nat.mul_le_mul_left r prob
  simp only [splitAt]
  omega

/- A normalized interval always fits the 32-bit accumulator. One call to
   live_emit_byte suffices, and its argument has at most nine bits.
   Both branches reestablish the input bound, including a pending carry. -/
theorem step (room low r offset width : Nat)
    (pending : room ≤ 8) (valid : low + r + 1 ≤ 2 ^ (9 + room))
    (part : offset + width ≤ r + 1) (pos : 1 ≤ width) (small : width ≤ 254) :
    let s := room + shift width
    let v := (low + offset) * 2 ^ shift width
    let w := width * 2 ^ shift width
    128 ≤ w ∧ w ≤ 254 ∧ s ≤ 15 ∧ v < 2 ^ 24 ∧
    (s ≤ 8 → v + w ≤ 2 ^ (9 + s)) ∧
    (8 < s → s - 8 ≤ 8 ∧ v / 2 ^ s < 512 ∧ v % 2 ^ s + w ≤ 2 ^ (9 + (s - 8))) := by
  obtain ⟨lower, upper, count⟩ := normalized width pos small
  let s := room + shift width
  let v := (low + offset) * 2 ^ shift width
  let w := width * 2 ^ shift width
  have total : v + w ≤ 2 ^ (9 + s) := by
    have a : low + offset + width ≤ 2 ^ (9 + room) := by omega
    unfold v w s
    rw [← Nat.add_mul, ← Nat.add_assoc, Nat.pow_add _ (9 + room)]
    exact Nat.mul_le_mul_right _ a
  have bound : 9 + s ≤ 24 := by unfold s; omega
  have fits := Nat.pow_le_pow_right Nat.zero_lt_two bound
  refine ⟨lower, upper, by omega, by omega, fun _ => total, ?_⟩
  intro flush
  refine ⟨by omega, ?_, ?_⟩
  · apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s)).mpr
    rw [Nat.pow_add] at total
    omega
  · have a : 2 ^ 9 ≤ 2 ^ s := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have b := Nat.mod_lt v (Nat.two_pow_pos s)
    change v % 2 ^ s + w ≤ 2 ^ (9 + (s - 8))
    rw [show 9 + (s - 8) = s + 1 by omega, Nat.pow_succ]
    omega

/- Reference normalization from libwebp's kNorm and kNewRange. The test
   driver compares all 128 entries of both tables with the C dependency.
   A zero shift for r ≥ 127 models the reference writer's skipped branch. -/
def norm (r : Nat) :=
  if r < 1 then 7 else if r < 3 then 6 else if r < 7 then 5 else
  if r < 15 then 4 else if r < 31 then 3 else if r < 63 then 2 else
  if r < 127 then 1 else 0

def newRange (r : Nat) := (r + 1) * 2 ^ norm r - 1

set_option maxRecDepth 4096 in
private theorem lookup (r : Nat) (hi : r ≤ 253) :
    shift (r + 1) = norm r ∧ (63 ≤ r → r < 127 → norm r = 1) ∧
    (127 ≤ r → norm r = 0) := by
  have h : ∀ k : Fin 254, shift (k.val + 1) = norm k.val ∧
      (63 ≤ k.val → k.val < 127 → norm k.val = 1) ∧
      (127 ≤ k.val → norm k.val = 0) := by decide
  exact h ⟨r, by omega⟩

/- The reversed list records every argument to the unchanged C carry
   handler, including the ninth bit and any pending 0xff bytes. -/
structure State where
  room : Nat
  low : Nat
  r : Nat
  emitted : List Nat

def Valid (s : State) :=
  s.room ≤ 8 ∧ 127 ≤ s.r ∧ s.r ≤ 254 ∧ s.low + s.r + 1 ≤ 2 ^ (9 + s.room)

-- The C code subtracts the shifted byte. It cannot borrow, and the
-- result is exactly the remainder used in the model.
theorem clearByte (low room : Nat) :
    low / 2 ^ room * 2 ^ room ≤ low ∧
    low - low / 2 ^ room * 2 ^ room = low % 2 ^ room := by
  have h := Nat.mod_add_div' low (2 ^ room)
  omega

def commit (s : State) (room low r : Nat) : State :=
  if 8 < room then
    ⟨room - 8, low % 2 ^ room, r, low / 2 ^ room :: s.emitted⟩
  else ⟨room, low, r, s.emitted⟩

def piece (s : State) (off width : Nat) :=
  commit s (s.room + shift width) ((s.low + off) * 2 ^ shift width)
    (width * 2 ^ shift width - 1)

private theorem pieceValid (s : State) (h : Valid s) (off width : Nat)
    (part : off + width ≤ s.r + 1) (lo : 1 ≤ width) (hi : width ≤ 254) :
    Valid (piece s off width) := by
  obtain ⟨a,b,_,_,stay,send⟩ := step s.room s.low s.r off width h.1 h.2.2.2 part lo hi
  unfold piece commit
  split
  · rename_i emit
    obtain ⟨bound,_,smaller⟩ := send emit
    simp only [Valid]
    omega
  · rename_i hold
    have bound := stay (by omega)
    simp only [Valid]
    omega

def oldPiece (s : State) (off r : Nat) (half : Bool) :=
  if r < 127 then
    let k := if half then 1 else norm r
    commit s (s.room + k) ((s.low + off) * 2 ^ k) (newRange r)
  else {s with low := s.low + off, r := r}

private theorem samePiece (s : State) (h : Valid s) (off r : Nat) (half : Bool)
    (hi : r ≤ 253) (sign : half = true → 63 ≤ r) :
    oldPiece s off r half = piece s off (r + 1) := by
  obtain ⟨eq, one, zero⟩ := lookup r hi
  by_cases small : r < 127
  · have k : (if half then 1 else norm r) = norm r := by
      split
      · rename_i uniformBit
        exact (one (sign uniformBit) small).symm
      · rfl
    simp only [oldPiece, ite_eq_left small, k, newRange, piece, eq]
  · have k := zero (by omega)
    have room := h.1
    simp [oldPiece, small, piece, eq, k, commit, Nat.not_lt.mpr room]

-- none denotes VP8PutBitUniform. Other calls use an 8-bit probability.
abbrev Probability := Option (Fin 256)
def pval (p : Probability) := (p.getD ⟨128, by decide⟩).val
def oldSplit (r : Nat) (p : Probability) := match p with
  | none => r / 2
  | some prob => r * prob.val / 256

def original (s : State) (bit : Bool) (p : Probability) :=
  let c := oldSplit s.r p
  if bit then oldPiece s (c + 1) (s.r - (c + 1)) p.isNone
  else oldPiece s 0 c p.isNone

def optimized (s : State) (bit : Bool) (p : Probability) :=
  let c := splitAt s.r (pval p)
  if bit then piece s c (s.r + 1 - c) else piece s 0 c

theorem transition (s : State) (h : Valid s) (bit : Bool) (p : Probability) :
    original s bit p = optimized s bit p ∧ Valid (optimized s bit p) := by
  have lo := h.2.1
  have hi := h.2.2.1
  have prob : pval p ≤ 255 := Nat.le_of_lt_succ (p.getD ⟨128, by decide⟩).isLt
  have eq : splitAt s.r (pval p) = oldSplit s.r p + 1 := by
    cases p with
    | none => exact uniform s.r
    | some _ => rfl
  have side := branches s.r (pval p) lo hi prob
  dsimp only at side
  rw [eq] at side
  have sign : p.isNone = true →
      63 ≤ oldSplit s.r p ∧ 63 ≤ s.r - (oldSplit s.r p + 1) := by
    cases p <;> simp [oldSplit] <;> omega
  cases bit <;> simp only [original, optimized, eq, Bool.false_eq_true, ↓reduceIte]
  · exact ⟨samePiece s h _ _ _ (by omega) (fun q => (sign q).1),
           pieceValid s h _ _ (by omega) (by omega) (by omega)⟩
  · rw [show s.r + 1 - (oldSplit s.r p + 1) = s.r - (oldSplit s.r p + 1) + 1 by omega]
    exact ⟨samePiece s h _ _ _ (by omega) (fun q => (sign q).2),
           pieceValid s h _ _ (by omega) (by omega) (by omega)⟩

def run (f : State → Bool → Probability → State) (s : State) : List (Bool × Probability) → State
  | [] => s
  | d :: ds => run f (f s d.1 d.2) ds

theorem allDecisions (s : State) (h : Valid s) (ds : List (Bool × Probability)) :
    run original s ds = run optimized s ds ∧ Valid (run optimized s ds) := by
  induction ds generalizing s with
  | nil => exact ⟨rfl, h⟩
  | cons d ds ih =>
    obtain ⟨eq, next⟩ := transition s h d.1 d.2
    simp only [run, eq]
    exact ih _ next

theorem fromStart (ds : List (Bool × Probability)) :
    run original ⟨0, 0, 254, []⟩ ds = run optimized ⟨0, 0, 254, []⟩ ds :=
  (allDecisions ⟨0, 0, 254, []⟩ ⟨by decide, by decide, by decide, initial⟩ ds).1

end Proxy.Word

def main : IO Unit := do
  for i in [:128] do
    IO.println s!"{Proxy.Word.norm i} {Proxy.Word.newRange i}"
