import Spec.Vp8NextModes

/-! # The left and upper neighbours across the rows of a VP8 frame

Split the successful read of the definition at each multiple of the width.
Within a row the columns before x already contain the bottom edge of the
current row. The other columns still have the edge of the preceding row. -/

namespace Kotsubu.Spec.Vp8.Places
namespace RowsProof

def read (header : Header) (w : Nat) (known : Array MbHeader) (i : Nat) : Reader (Array MbHeader) := do
  let (a, l) := neighbours w known i
  return known.push (← macroblockHeader header a l)

def readRow (header : Header) (w : Nat) (known : Array MbHeader) (y : Nat) : Reader (Array MbHeader) :=
  (List.range w).foldlM (fun ms x => read header w ms (w * y + x)) known

theorem group (header : Header) (w h : Nat) :
    macroblockHeaders header w h = (List.range h).foldlM (readRow header w) #[] := by
  change (List.range (w * h)).foldlM (read header w) #[] = _
  induction h with
  | zero => simp
  | succ y ih =>
    rw [Nat.mul_succ, List.range_add, List.foldlM_append, ih, List.range_succ, List.foldlM_append]
    simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, List.foldlM_map, readRow]

def step (p : ModeProbs) (data : File) (pair : (Rows × Array Nat) × Coder) (x : Nat) :
    (Rows × Array Nat) × Coder :=
  let ((r, side), c) := pair
  let (m, c) := nextModes p data r.above[x]! side c
  ((⟨r.above.set! x m.up, r.modes.push m.next⟩, m.side), c)

def earlier (w y : Nat) (ms : Array MbHeader) (j : Nat) : Array Nat :=
  if w * y < w then dcEdge else bottom ms[w * y + j - w]!.bModes

structure Row (w y : Nat) (ms : Array MbHeader) (r : Rows) : Prop where
  size : ms.size = w * y
  valid : ∀ m ∈ ms, m.bModes.size = 16
  width : r.above.size = w
  modes : r.modes = ms.map modesOf
  top : ∀ j, j < w → r.above[j]! = earlier w y ms j

structure Column (w y x : Nat) (ms : Array MbHeader) (s : Rows × Array Nat) : Prop where
  size : ms.size = w * y + x
  valid : ∀ m ∈ ms, m.bModes.size = 16
  width : s.1.above.size = w
  modes : s.1.modes = ms.map modesOf
  top : ∀ j, j < w → s.1.above[j]! =
    if j < x then bottom ms[w * y + j]!.bModes else earlier w y ms j
  left : s.2 = if x = 0 then dcEdge else rightEdge ms[w * y + x - 1]!.bModes

variable {w y x : Nat} {ms : Array MbHeader} {r : Rows} {s : Rows × Array Nat}

theorem Row.start (h : Row w y ms r) : Column w y 0 ms (r, dcEdge) :=
  ⟨h.size, h.valid, h.width, h.modes, by simpa using h.top, rfl⟩

theorem Column.finish (h : Column w y w ms s) : Row w (y + 1) ms s.1 := by
  refine ⟨by rw [Nat.mul_succ, h.size], h.valid, h.width, h.modes, ?_⟩
  intro j hj
  rw [h.top j hj, ite_eq_left hj, earlier, Nat.mul_succ, ite_eq_right (by omega),
    show w * y + w + j - w = w * y + j by omega]

theorem first (w : Nat) : Row w 0 #[] ⟨.replicate w dcEdge, #[]⟩ := by
  refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  intro j hj
  simp [earlier, hj, show 0 < w by omega]

theorem Column.neighbours (h : Column w y x ms s) (hx : x < w) :
    let (a, l) := Vp8.neighbours w ms (w * y + x)
    neighboursFit a l ∧ s.1.above[x]! = upOf a ∧ s.2 = sideOf l := by
  have size := h.size
  have mod : (w * y + x) % w = x := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  have first_row : w * y + x < w ↔ w * y < w := by
    cases y with
    | zero => simp [hx, show 0 < w by omega]
    | succ y => rw [Nat.mul_succ]; omega
  have fit (i : Nat) : ∀ m ∈ ms[i]?, m.bModes.size = 16 := by
    intro m hmem
    apply h.valid
    exact Array.mem_of_getElem? hmem
  simp only [Vp8.neighbours, mod, first_row]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · split
    · simp
    · exact fit _
  · split
    · simp
    · exact fit _
  · rw [h.top x hx, ite_eq_right (by omega), earlier]
    split
    · rfl
    · have bound : w * y + x - w < ms.size := by omega
      rw [Array.getElem?_eq_getElem bound, getElem!_pos ms _ bound]
      rfl
  · rw [h.left]
    split
    · rfl
    · have bound : w * y + x - 1 < ms.size := by omega
      rw [Array.getElem?_eq_getElem bound, getElem!_pos ms _ bound]
      rfl

theorem Column.push (h : Column w y x ms s) (hx : x < w) (m : MbHeader) (hm : m.bModes.size = 16) :
    Column w y (x + 1) (ms.push m)
      (⟨s.1.above.set! x (bottom m.bModes), s.1.modes.push (modesOf m)⟩, rightEdge m.bModes) := by
  have size := h.size
  have width := h.width
  refine ⟨by simp [size, Nat.add_assoc], ?_, by simp [width], by simp [h.modes], ?_, ?_⟩
  · intro v hv
    rcases Array.mem_push.mp hv with mem | rfl
    · exact h.valid v mem
    · exact hm
  · intro j hj
    simp only [written s.1.above x _ (by omega)]
    by_cases eq : x = j
    · subst j
      rw [ite_eq_left rfl, ite_eq_left (by omega), pushed, ite_eq_left (by omega)]
    · rw [ite_eq_right eq, h.top j hj]
      by_cases lo : j < x
      · rw [ite_eq_left lo, ite_eq_left (by omega), pushed, ite_eq_right (by omega)]
      · rw [ite_eq_right lo, ite_eq_right (by omega)]
        unfold earlier
        split
        · rfl
        · rw [pushed, ite_eq_right (by omega)]
  · dsimp only
    rw [ite_eq_right (by omega), pushed, ite_eq_left (by omega)]

variable {header : Header} {data : File}

theorem each (valid : (modeProbsOf header).valid) (w y x : Nat) (hx : x < w)
    (ms : Array MbHeader) (s : Rows × Array Nat) (d e : Decoder) (vs : Array MbHeader)
    (h : Column w y x ms s) (g : (coderOf d).good) (hd : d.data = data)
    (success : read header w ms (w * y + x) d = .ok (vs, e)) :
    ∃ t, step (modeProbsOf header) data (s, coderOf d) x = (t, coderOf e) ∧
      Column w y (x + 1) vs t ∧ (coderOf e).good ∧ e.data = data := by
  simp only [read, bind, StateT.bind, Except.bind, pure, StateT.pure, Except.pure] at success
  split at success
  · contradiction
  next pair hr =>
    obtain ⟨m, next⟩ := pair
    simp only [Except.ok.injEq, Prod.mk.injEq] at success
    obtain ⟨rfl, rfl⟩ := success
    obtain ⟨fit, top, left⟩ := h.neighbours hx
    obtain ⟨eq, hm, _, gn, hn⟩ := next_modes header _ _ d next m valid fit g hr
    rw [hd, ← top, ← left] at eq
    refine ⟨_, ?_, h.push hx m hm, gn, hn.trans hd⟩
    simp only [step, eq, neighboursOf]

/-- Rearrange the pair to put the coder last, as in the other loops. -/
def pair (a : (Rows × Array Nat) × Coder) : Rows × Array Nat × Coder := (a.1.1, a.1.2, a.2)

theorem loop (p : ModeProbs) (data : File) (xs : List Nat) (s : (Rows × Array Nat) × Coder) :
    pair (xs.foldl (step p data) s) =
    (xs.foldl (init := pair s) fun (r, side, c) x =>
      let (m, c) := nextModes p data r.above[x]! side c
      ({ above := r.above.set! x m.up, modes := r.modes.push m.next }, m.side, c)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    rfl

theorem row_step (valid : (modeProbsOf header).valid) (w y : Nat)
    (ms : Array MbHeader) (r : Rows) (d e : Decoder) (vs : Array MbHeader)
    (h : Row w y ms r) (g : (coderOf d).good) (hd : d.data = data)
    (success : readRow header w ms y d = .ok (vs, e)) :
    ∃ t, readModes (modeProbsOf header) data r (coderOf d) = (t, coderOf e) ∧
      Row w (y + 1) vs t ∧ (coderOf e).good ∧ e.data = data := by
  obtain ⟨s, eq, ok, gn, hn⟩ := follow w data (fun a x => read header w a (w * y + x))
    (step (modeProbsOf header) data) (Column w y) h.start (each valid w y) g hd success
  refine ⟨_, ?_, ok.finish, gn, hn⟩
  have paired := loop (modeProbsOf header) data (List.range w) ((r, dcEdge), coderOf d)
  rw [eq] at paired
  unfold readModes
  rw [h.width]
  exact congrArg (fun q => (q.1, q.2.2)) paired.symm

theorem Row.finish (hr : Row w y ms r) (hy : 0 < y) : r = rowsOf w ms := by
  have size := hr.size
  have enough : w ≤ w * y := by
    cases y with
    | zero => omega
    | succ y => rw [Nat.mul_succ]; omega
  have top : r.above = (ms.extract (ms.size - w) ms.size).map (fun m => bottom m.bModes) := by
    have sz : r.above.size = ((ms.extract (ms.size - w) ms.size).map (fun m => bottom m.bModes)).size := by
      rw [hr.width, Array.size_map, Array.size_extract]
      omega
    apply Array.ext sz
    intro j hj _
    rw [← getElem!_pos r.above j hj, hr.top j (by rw [← hr.width]; exact hj),
      earlier, ite_eq_right (by omega), Array.getElem_map, Array.getElem_extract]
    rw [hr.width] at hj
    rw [show w * y + j - w = ms.size - w + j by omega,
      getElem!_pos ms (ms.size - w + j) (by omega)]
  rw [rowsOf, ← top, ← hr.modes]

end RowsProof

theorem mode_rows : ModeRows := by
  intro header w h d e ms _ height valid g success
  rw [RowsProof.group] at success
  obtain ⟨r, eq, ok, ge, he⟩ := follow h d.data (RowsProof.readRow header w)
    (fun pair _ => readModes (modeProbsOf header) d.data pair.1 pair.2) (RowsProof.Row w)
    (RowsProof.first w) (fun y _ => RowsProof.row_step valid w y) g rfl success
  rw [ok.finish height] at eq
  exact ⟨eq, ok.size, ge, he⟩

/-- info: 'Kotsubu.Spec.Vp8.Places.mode_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mode_rows

end Kotsubu.Spec.Vp8.Places
