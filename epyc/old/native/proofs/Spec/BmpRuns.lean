import Spec.BmpRows

/-! # Following the writes of a compressed bitmap to one pixel -/

namespace Kotsubu.Spec.Bmp.Places

open ReadFacts

theorem same_place {w x y u v : Nat} (hx : x < w) (hu : u < w) (eq : y * w + x = v * w + u) :
    x = u ∧ y = v := by
  rw [Nat.mul_comm y, Nat.mul_comm v] at eq
  have column := congrArg (· % w) eq
  have line := congrArg (· / w) eq
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hu] at column
  simp only [Nat.mul_add_div (show 0 < w by omega), Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hu, Nat.add_zero] at line
  exact ⟨column, line⟩

/-- The C cursor counts from the bottom by subtracting a width for each
    row. A delta past the top makes that offset negative and ends the run. -/
theorem signed_delta {w h y : Nat} (width : 0 < w) (below : y < h) (dy : Nat) :
    let line := ((h - 1 - y : Nat) : Int) * w - (dy : Int) * w
    if h ≤ y + dy then line < 0
    else line = ((h - 1 - min h (y + dy) : Nat) : Int) * w := by
  dsimp
  rw [← Int.sub_mul]
  split
  · exact Int.mul_neg_of_neg_of_pos (by omega) (by omega)
  · exact congrArg (· * (w : Int)) (by omega)

/-- Testing a clipped interval of linear addresses is precisely the
    two-dimensional test in paint. The offset within that run is x-first. -/
theorem run_hit {w h x y below first stop : Nat} (hx : x < w) (hy : y < h)
    (line : below < h) (right : stop ≤ w) :
    let row := (h - 1 - below) * w
    let watch := (h - 1 - y) * w + x
    (row + first ≤ watch ∧ watch < row + stop) ↔
      y = below ∧ first ≤ x ∧ x < stop ∧ watch - (row + first) = x - first := by
  dsimp
  rcases Nat.lt_trichotomy y below with lt | rfl | gt
  · have bound := Nat.mul_le_mul_right w (show (h - 1 - below) + 1 ≤ h - 1 - y by omega)
    rw [Nat.succ_mul] at bound
    omega
  · omega
  · have bound := Nat.mul_le_mul_right w (show (h - 1 - y) + 1 ≤ h - 1 - below by omega)
    rw [Nat.succ_mul] at bound
    omega

/-- The effect of drawing all colors in a run, clipped at the right edge.
    Rows and columns in this proof are counted from the bottom left. -/
theorem draw {w h x y : Nat} (hx : x < w) (p : Pen) (left : p.x ≤ w) (below : p.y < h)
    (size : p.pixels.size = w * h) (l : List Light) :
    let q := p.draw w l
    let stop := min w (p.x + l.length)
    q.x = stop ∧ q.y = p.y ∧ q.pixels.size = w * h ∧
      q.pixels[y * w + x]! = if y = p.y ∧ p.x ≤ x ∧ x < stop then l[x - p.x]! else p.pixels[y * w + x]! := by
  induction l generalizing p with
  | nil =>
    simp only [Pen.draw, List.length_nil, Nat.add_zero, Nat.min_eq_right left, size]
    split <;> simp_all <;> omega
  | cons c l ih =>
    rw [Pen.draw]
    split
    · rename_i room
      let a := p.pixels.set! (p.y * w + p.x) c
      obtain ⟨col, row, count, value⟩ := ih ⟨p.x + 1, p.y, a⟩ room below (by simp [a, size])
      dsimp only at col row count value ⊢
      rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm p.x l.length 1]
      refine ⟨col, row, count, ?_⟩
      rw [value]
      by_cases here : y = p.y ∧ x = p.x
      · obtain ⟨rfl, rfl⟩ := here
        have inside : p.y * w + p.x < p.pixels.size := by rw [size]; exact place room below
        rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.sub_self]
        exact Array.getElem!_set!_self _ _ _ inside
      · have different : p.y * w + p.x ≠ y * w + x := by
          intro eq
          obtain ⟨u, v⟩ := same_place hx room eq.symm
          exact here ⟨v, u⟩
        unfold a
        rw [Array.getElem!_set!_ne _ _ _ _ different]
        split
        · rw [ite_eq_left (by omega), show x - p.x = x - (p.x + 1) + 1 by omega]
          simp [List.getElem!_eq_getElem?_getD]
        · rw [ite_eq_right (by omega)]
    · dsimp only
      rw [List.length_cons, ite_eq_right (by omega)]
      exact ⟨by omega, rfl, size, rfl⟩

theorem index_eq (r : Run) (f : File) (bits k : Nat) (depth : bits = 4 ∨ bits = 8) :
    r.index f bits k = number f r.start bits (if r.repeated then k % (8 / bits) else k) := by
  have byte (i : Nat) : (f.get! i).toNat < 256 := UInt8.toNat_lt _
  rcases depth with rfl | rfl
  · simp only [Run.index, number, show 4 ≤ 8 by decide, ↓reduceIte]
    let j := if r.repeated then k % (8 / 4) else k
    have address : j * 4 / 8 = if r.repeated then 0 else k / 2 := by unfold j; split <;> omega
    have parity : j * 4 % 8 = k % 2 * 4 := by unfold j; split <;> omega
    have bound := byte (r.start + if r.repeated then 0 else k / 2)
    unfold j at address parity
    rw [address, parity]
    split <;> rename_i even
    · rw [even]; omega
    · rw [show k % 2 = 1 by omega]; omega
  · simp [Run.index, number, Nat.mod_eq_of_lt (byte _), Nat.mod_one]

def Run.indices (r : Run) (f : File) (bits : Nat) : List Nat :=
  (List.range r.count).map (r.index f bits)

def seen (colors : Colors) (i : Option Nat) : Light := (i.map colors.light).getD black

structure Tracks (h : Header) (colors : Colors) (x y : Nat) (p : Pen) (s : Cursor) : Prop where
  xSame : s.x = p.x
  ySame : s.y = p.y
  left : p.x ≤ h.w
  below : p.y ≤ h.h
  size : p.pixels.size = h.w * h.h
  saved : p.pixels[y * h.w + x]! = seen colors s.index

theorem painted {h : Header} {colors : Colors} {x y : Nat} {p : Pen} {s : Cursor}
    (hx : x < h.w) (same : Tracks h colors x y p s) (row : p.y < h.h)
    (f : File) (r : Run) (next : Nat) :
    Tracks h colors x y (p.draw h.w ((r.indices f h.bits).map colors.light)) (paint f h x y s r next) := by
  obtain ⟨sx, sy, left, below, size, saved⟩ := same
  obtain ⟨col, line, length, value⟩ := draw (y := y) hx p left row size ((r.indices f h.bits).map colors.light)
  simp only [Run.indices, List.length_map, List.length_range] at col line length value
  constructor
  · simp only [paint, sx, col, Run.indices]
  · simp only [paint, sy, line, Run.indices]
  · rw [Run.indices, col]; omega
  · rw [Run.indices, line]; exact below
  · exact length
  · rw [Run.indices, value]
    simp only [paint, sx, sy]
    split
    · have inside : x - p.x < r.count := by omega
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range inside,
        Option.map_some, Option.getD_some, seen]
    · exact saved

theorem repeated {bits : Nat} (depth : bits = 4 ∨ bits = 8) (f : File) (i n : Nat) :
    (List.range n).map (fun k => number f i bits (k % (8 / bits))) = (Run.mk n i true).indices f bits := by
  unfold Run.indices
  exact List.map_congr_left fun k _ => (index_eq ⟨n, i, true⟩ f bits k depth).symm

theorem absolute {bits : Nat} (depth : bits = 4 ∨ bits = 8) (f : File) (i n : Nat) :
    (List.range n).map (number f i bits) = (Run.mk n i false).indices f bits := by
  unfold Run.indices
  exact List.map_congr_left fun k _ => (index_eq ⟨n, i, false⟩ f bits k depth).symm

/-- The cursor and one chosen pixel suffice for all codes, including ones
    that skip whole rows and ones that end the picture early. -/
theorem run {f : File} {h : Header} {colors : Colors} {x y : Nat} (depth : h.bits = 4 ∨ h.bits = 8)
    (hx : x < h.w) (fuel : Nat) (p : Pen) (s : Cursor) (same : Tracks h colors x y p s)
    (out : Array Light) (ok : h.runs f colors fuel s.pos p = .ok out) :
    ∃ index, runs f h x y fuel s = some index ∧ out[y * h.w + x]! = seen colors index := by
  induction fuel generalizing p s with
  | zero => simp [Header.runs] at ok
  | succ fuel ih =>
    have sy := same.ySame
    have sx := same.xSame
    have le := same.below
    rw [Header.runs] at ok
    rw [runs]
    dsimp only
    by_cases over : p.y = h.h
    · rw [ite_eq_left over, pure_ok] at ok
      rw [ite_eq_left (by omega), ← ok]
      exact ⟨_, rfl, same.saved⟩
    rw [ite_eq_right over] at ok
    rw [ite_eq_right (show ¬h.h ≤ s.y by omega)]
    by_cases short : f.size < s.pos + 2
    · rw [ite_eq_left short, rule_ok, pure_ok] at ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
      rw [ite_eq_left short, ite_eq_left (by omega), ← ok.2]
      exact ⟨_, rfl, same.saved⟩
    rw [ite_eq_right short] at ok ⊢
    obtain ⟨pair, read, next⟩ := bind_ok.mp ok
    rw [code, byte_ok] at read
    obtain ⟨_, read⟩ := read
    rw [byte_ok] at read
    obtain ⟨_, read⟩ := read
    generalize (f.get! s.pos).toNat = n at read ⊢
    generalize (f.get! (s.pos + 1)).toNat = v at read ⊢
    match n, v with
    | n + 1, _ =>
      simp only [pure_ok, repeated depth] at read
      subst pair
      rw [ite_eq_left (by omega)]
      exact ih _ _ (painted hx same (by omega) f ⟨n + 1, s.pos + 1, true⟩ (s.pos + 2)) next
    | 0, 0 =>
      simp only [pure_ok] at read
      subst pair
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      exact ih { p with x := 0, y := p.y + 1 } { s with pos := s.pos + 2, x := 0, y := s.y + 1 }
        ⟨rfl, by simp [sy], Nat.zero_le _, by dsimp; omega, same.size, same.saved⟩ next
    | 0, 1 =>
      simp only [pure_ok] at read
      subst pair
      have done : p.pixels = out := pure_ok.mp next
      subst out
      exact ⟨_, rfl, same.saved⟩
    | 0, 2 =>
      simp only [byte_ok, pure_ok] at read
      obtain ⟨_, present, rfl⟩ := read
      dsimp only at next
      rw [rule_ok, decide_eq_true_eq] at next
      have right := next.1
      have inside : s.x + (f.get! (s.pos + 2)).toNat ≤ h.w := by omega
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, show ¬(2 : Nat) = 0 by decide,
        show ¬(2 : Nat) = 1 by decide, show ¬f.size < s.pos + 4 by omega, Nat.not_lt.mpr inside]
      exact ih { p with x := p.x + (f.get! (s.pos + 2)).toNat, y := min h.h (p.y + (f.get! (s.pos + 3)).toNat) }
        { s with pos := s.pos + 4, x := s.x + (f.get! (s.pos + 2)).toNat, y := min h.h (s.y + (f.get! (s.pos + 3)).toNat) }
        ⟨by simp [sx], by simp [sy], right, Nat.min_le_left .., same.size, same.saved⟩ next.2
    | 0, v + 3 =>
      let len := if h.bits = 4 then (v + 3 + 1) / 2 else v + 3
      have size : ((v + 3) * h.bits + 7) / 8 = len := by
        unfold len
        rcases depth with d | d <;> rw [d] <;> split <;> omega
      have padded : (len + 1) / 2 * 2 = len + len % 2 := by omega
      simp only [rule_ok, pure_ok, decide_eq_true_eq, size, padded, absolute depth] at read
      obtain ⟨enough, rfl⟩ := read
      have complete : ¬f.size < s.pos + 2 + len := by omega
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, Nat.succ_ne_zero, Nat.succ.injEq]
      rw [ite_eq_right complete]
      rw [← Nat.add_assoc (s.pos + 2) len] at next
      exact ih _ _ (painted hx same (by omega) f ⟨v + 3, s.pos + 2, false⟩
        (s.pos + 2 + len + len % 2)) next

theorem compressed {f : File} {h : Header} {colors : Colors} {g : Grid Light}
    (k : Known f h) (same : SameColors f h colors) (packed : (h.compression = 1 || h.compression = 2) = true)
    (ok : h.compressed f colors = .ok g) (x y : Nat) (hx : x < h.w) (hy : y < h.h) :
    RightPixel f h g x y := by
  have depth := (depths k).2 (by simpa using packed)
  rw [Header.compressed, bind_ok] at ok
  obtain ⟨out, result, eq⟩ := ok
  cases pure_ok.mp eq
  let bottom := h.h - 1 - y
  let start : Pen := { pixels := .replicate (h.w * h.h) black }
  have initial : Tracks h colors x bottom start { pos := h.start } := by
    refine ⟨rfl, rfl, Nat.zero_le _, Nat.zero_le _, Array.size_replicate, ?_⟩
    have inside := place hx (show bottom < h.h by unfold bottom; omega)
    simp only [start, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_replicate,
      inside, ite_true, Option.getD_some, seen, Option.map_none, Option.getD_none]
  obtain ⟨index, done, written⟩ := run depth hx f.size start _ initial out result
  unfold bottom at done written
  rw [RightPixel, pixel, ite_eq_left packed, done, grid_at _ hx hy, written]
  cases index with
  | none =>
    refine ⟨blackPixel, rfl, ?_⟩
    change blackPixel.same black.color = true
    simp [black_color, Color.same]
  | some i =>
    have agrees := same.2 i
    rw [color, ite_eq_left (by omega)] at agrees
    exact ⟨_, rfl, agrees⟩

theorem statement : Statement := by
  intro f m ok _ width height pixels x y hx hy
  rw [readBmp, bind_ok] at ok
  obtain ⟨h, parsed, next⟩ := ok
  obtain ⟨colors, found, next⟩ := bind_ok.mp next
  obtain ⟨layout_eq, k⟩ := known parsed
  have same := meaning found
  by_cases packed : (h.compression = 1 || h.compression = 2) = true
  · rw [ite_eq_left packed, bind_ok] at next
    obtain ⟨g, image, eq⟩ := next
    cases pure_ok.mp eq
    obtain ⟨c, value, correct⟩ := compressed k same packed image x y hx hy
    simp only [read, layout_eq, sizes k width height pixels same.1, ite_true, value, Option.map_some,
      right, decide_true, Bool.true_and, correct]
  · rw [ite_eq_right packed, bind_ok] at next
    obtain ⟨g, image, eq⟩ := next
    cases pure_ok.mp eq
    obtain ⟨c, value, correct⟩ := rows k same packed image x y hx hy
    simp only [read, layout_eq, sizes k width height pixels same.1, ite_true, value, Option.map_some,
      right, decide_true, Bool.true_and, correct]

/-- info: 'Kotsubu.Spec.Bmp.Places.statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms statement

end Kotsubu.Spec.Bmp.Places
