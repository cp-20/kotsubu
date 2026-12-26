import Spec.PngWindow

/-! # The actual stream of rows gives the pixels of Look.image

The definition contains arrays of rows, one for every pass including the
empty ones. Here the only input to the display is a flat stream of calls.
For an arbitrary pixel, collect all the rows that can write there. The
list always has length one, even for an interlaced image of height one. -/

namespace Kotsubu.Spec.Png.Places

open ReadFacts

def writesAt (s : Layout) (x y : Nat) (row : Task × File) : Bool :=
  let (p, j) := row.1
  sends s x y p ((x - p.column) / p.right) j

def display (s : Layout) (l : Look) (sent : Produced) : Image :=
  let bytes := Array.ofFn fun v : Fin 256 => l.amount v 255
  let amount (v largest : Nat) := if largest ≤ 255 then bytes[v * (255 / largest)]! else l.amount v largest
  let pixel (x y : Nat) : Light :=
    match (sent.filter (writesAt s x y)).head? with
    | some ((p, _), row) =>
      let column := (x - p.column) / p.right
      l.light amount <| (List.range l.header.type.samples).map fun k =>
        sample row l.header.depth (column * l.header.type.samples + k)
    | none => default
  .pixels (.make s.w s.h pixel)

private theorem rows_length {data above : File} {n i bytes step : Nat} {rs : List File}
    (ok : rows data bytes step n i above = .ok rs) : rs.length = n := by
  induction n generalizing i above rs with
  | zero => simp [rows, pure_ok] at ok; simp [← ok]
  | succ n ih =>
    rw [rows, byte_ok] at ok
    obtain ⟨_, ok⟩ := ok
    rw [rule_ok] at ok
    obtain ⟨_, ok⟩ := ok
    rw [part_ok] at ok
    obtain ⟨_, ok⟩ := ok
    obtain ⟨more, parsed, result⟩ := bind_ok.mp ok
    cases pure_ok.mp result
    exact congrArg Nat.succ (ih parsed)

private theorem from_pass {s : Layout} {x y : Nat} (hx : x < s.w) (hy : y < s.h)
    {p : Pass} (hp : p ∈ passes s.interlaced) (rs : List File) (j : Nat) :
    let k := (y - p.row) / p.down
    (numbered p j rs).filter (writesAt s x y) =
      if p.has x y ∧ j ≤ k then rs[k - j]?.toList.map (fun row => ((p,k),row)) else [] := by
  let k := (y - p.row) / p.down
  induction rs generalizing j with
  | nil => simp [numbered]
  | cons row rs ih =>
    have hit : writesAt s x y ((p,j),row) ↔ p.has x y ∧ j = k := by
      simp [writesAt, sends_iff hx hy hp, k]
    rw [show numbered p j (row :: rs) = ((p,j),row) :: numbered p (j+1) rs by simp [numbered],
      List.filter_cons, ih]
    simp only [hit]
    by_cases has : p.has x y
    · rcases Nat.lt_trichotomy j k with before | eq | after
      · have succ : k - j = (k - (j + 1)) + 1 := by omega
        simp [k] at before succ
        simp [has, k, Nat.ne_of_lt before, Nat.le_of_lt before, Nat.succ_le_of_lt before, succ]
      · subst j; simp [k, has, Nat.not_succ_le_self]
      · simp [k] at after
        simp [has, k, Nat.ne_of_gt after, Nat.not_le_of_lt after, show ¬j + 1 ≤ k by omega]
    · simp [has]

def chosenRow (y : Nat) (pass : Pass × Array File) : Task × File :=
  let j := (y - pass.1.row) / pass.1.down
  ((pass.1, j), pass.2[j]!)

private theorem sent_rows {s : Layout} {x y : Nat} (hx : x < s.w) (hy : y < s.h)
    {data : File} {bits i : Nat} {ps : List Pass} {found : Record}
    (order : ∀ p ∈ ps, p ∈ passes s.interlaced)
    (ok : allRows data s.w s.h bits ps i = .ok found) :
    (actual found).filter (writesAt s x y) = (found.filter (·.1.has x y)).map (chosenRow y) := by
  induction ps generalizing i found with
  | nil => simp [allRows, pure_ok] at ok; subst found; rfl
  | cons p ps ih =>
    obtain ⟨_, rs, more, one, next, rfl⟩ := all_cons ok
    have hp := order p (by simp)
    have rest := ih (fun p h => order p (by simp [h])) next
    rw [show actual ((p, rs.toArray) :: more) = numbered p 0 rs ++ actual more by simp [actual],
      List.filter_append, from_pass hx hy hp, rest, List.filter_cons]
    by_cases has : p.has x y
    · let j := (y - p.row) / p.down
      have hit := (sends_iff hx hy hp ((x - p.column) / p.right) j).mpr ⟨has, rfl, rfl⟩
      simp only [sends, Bool.and_eq_true, decide_eq_true_eq] at hit
      have bound : j < rs.length := by
        have positive : 0 < across s.w p := Nat.zero_lt_of_lt hit.1.1.1
        rw [rows_length one, lines, ite_eq_right (Nat.ne_of_gt positive)]
        exact hit.1.1.2
      have found : j < rs.toArray.size := by simpa using bound
      simp [has, chosenRow, ← show j = (y - p.row) / p.down from rfl,
        getElem!_pos rs.toArray j found, List.getElem?_eq_getElem bound]
    · simp [has]

/-- Read the pixels from calls alone. Each pixel has exactly one writer,
    and that writer gives the visible image from the definition. -/
theorem delivered {l : Look} {w h : Nat} {compressed data : File} {stop : Nat}
    {parts : Parts} {image : Image} (resizing : Bool)
    (inflated : inflate compressed 0 = .ok (data, stop)) (before : parts.flatten <+: data.data.toList)
    (ok : l.image w h compressed = .ok image) {spare : File} {r : Reader}
    (run : Reader.Run w (l.header.type.samples * l.header.depth)
      (Reader.start (schedule w h (passes l.header.interlaced)) spare parts) r)
    (finish : r.jobs = []) :
    let s : Layout := ⟨w, h, l.header.interlaced, resizing⟩
    (∀ x y, x < w → y < h → (r.sent.filter (writesAt s x y)).length = 1) ∧
      display s l r.sent = image := by
  rw [Look.image, bind_ok] at ok
  obtain ⟨pair, eq, ok⟩ := ok
  rw [inflated] at eq
  cases Except.ok.inj eq
  obtain ⟨found, rows, imageEq⟩ := bind_ok.mp ok
  cases pure_ok.mp imageEq
  let s : Layout := ⟨w, h, l.header.interlaced, resizing⟩
  have selected (x y : Nat) (hx : x < s.w) (hy : y < s.h) :=
    sent_rows (s := s) hx hy (fun _ h => h) rows
  obtain ⟨_, sent, _⟩ := Window.completed before rows run finish
  rw [sent]
  constructor
  · intro x y hx hy
    have one := exactly_one l.header.interlaced x y
    rw [← (covered rows).2, List.filter_map, List.length_map] at one
    rw [selected x y hx hy, List.length_map]
    exact one
  · simp only [display, Image.pixels.injEq]
    apply grid_eq
    intro x y hx hy
    rw [selected x y hx hy, List.head?_map, List.head?_filter]
    cases found.find? (·.1.has x y) with
    | none => rfl
    | some pair => cases pair; rfl

/-- info: 'Kotsubu.Spec.Png.Places.delivered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms delivered

end Kotsubu.Spec.Png.Places
