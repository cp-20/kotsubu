import Spec.PngRunsRows

/-! # Where the pixels of a run go

Each row that leaves the ring goes to the resizer or to the canvas. Here follows that a pixel is only written by its own
row, that no other row changes it, and that the rows which are handed over have them all. -/

namespace Kotsubu.Spec.Png.Runs

open Places Followed Same ReadFacts

deriving instance DecidableEq for Pass

/- ---- Passes ---- -/

/-- The last pass, which has all odd rows -/
def last : Pass := ⟨1, 0, 2, 1⟩

theorem steps_some : ∀ b, ∀ q ∈ passes b, 0 < q.down ∧ 0 < q.right := by decide
theorem no_twice : ∀ b, (passes b).Nodup := by decide
theorem only_last : ∀ q ∈ passes true, q ≠ last → q.row % 2 = 0 ∧ q.down % 2 = 0 := by decide

theorem writes_iff {s : Layout} {x y j : Nat} {q : Pass} {row : File} (hx : x < s.w) (hy : y < s.h) (hq : q ∈ passes s.interlaced) :
    writesAt s x y ((q, j), row) = true ↔ (q.column ≤ x ∧ (x - q.column) % q.right = 0) ∧ y = q.row + j * q.down := by
  have pos := (steps_some _ q hq).1
  simp only [writesAt]
  rw [sends_iff hx hy hq]
  simp only [Pass.has, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, true_and]
  constructor
  · rintro ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, rfl⟩
    refine ⟨⟨c, d⟩, ?_⟩
    have := Nat.div_add_mod (y - q.row) q.down
    rw [b, Nat.mul_comm] at this; omega
  · rintro ⟨⟨c, d⟩, rfl⟩
    rw [Nat.add_sub_cancel_left, Nat.mul_mod_left, Nat.mul_div_cancel _ pos]
    exact ⟨⟨⟨⟨Nat.le_add_right _ _, rfl⟩, c⟩, d⟩, rfl⟩

/-- A pixel is in one pass, and in one row of it. -/
theorem one_writer {s : Layout} {x y : Nat} {a b : Task × File} (hx : x < s.w) (hy : y < s.h) (ha : a.1.1 ∈ passes s.interlaced)
    (hb : b.1.1 ∈ passes s.interlaced) (wa : writesAt s x y a = true) (wb : writesAt s x y b = true) : a.1 = b.1 := by
  obtain ⟨⟨p, i⟩, r⟩ := a
  obtain ⟨⟨q, j⟩, t⟩ := b
  dsimp only at ha hb ⊢
  have ha' := (sends_iff hx hy ha _ _).mp wa
  have hb' := (sends_iff hx hy hb _ _).mp wb
  obtain ⟨one, only⟩ := List.length_eq_one_iff.mp (exactly_one s.interlaced x y)
  have pa : p ∈ (passes s.interlaced).filter (·.has x y) := List.mem_filter.mpr ⟨ha, ha'.1⟩
  have pb : q ∈ (passes s.interlaced).filter (·.has x y) := List.mem_filter.mpr ⟨hb, hb'.1⟩
  rw [only, List.mem_singleton] at pa pb
  subst pa; subst pb
  rw [ha'.2.2, hb'.2.2]

/-- The row and the pass of a pixel are there. -/
theorem row_there {s : Layout} {x y : Nat} (hx : x < s.w) (hy : y < s.h) : ∃ q ∈ passes s.interlaced, ∃ j, j < lines s.w s.h q ∧
    ∀ row, writesAt s x y ((q, j), row) = true := by
  obtain ⟨q, only⟩ := List.length_eq_one_iff.mp (exactly_one s.interlaced x y)
  have there : q ∈ (passes s.interlaced).filter (·.has x y) := by rw [only]; exact List.mem_singleton_self q
  obtain ⟨hq, has⟩ := List.mem_filter.mp there
  have hit := (sends_iff hx hy hq _ _).mpr ⟨has, rfl, rfl⟩
  refine ⟨q, hq, (y - q.row) / q.down, ?_, fun row => hit⟩
  simp only [sends, Bool.and_eq_true, decide_eq_true_eq] at hit
  unfold lines
  have positive : 0 < across s.w q := Nat.zero_lt_of_lt hit.1.1.1
  rw [ite_eq_right (Nat.ne_of_gt positive)]
  exact hit.1.1.2

/-- Behind the last pass, there is no other one. -/
theorem last_ends {before later : List Pass} (all : passes true = before ++ last :: later) : later = [] := by
  have at6 : ∀ i, (passes true)[i]? = some last → i = 6 := by
    intro i h
    have less : i < 7 := by
      by_cases less : i < 7
      · exact less
      · rw [List.getElem?_eq_none (by simpa [passes] using less)] at h; cases h
    revert h
    revert i
    decide
  have := at6 before.length (by rw [all]; simp)
  have size := congrArg List.length all
  simp only [List.length_append, List.length_cons] at size
  change 7 = _ at size
  exact List.eq_nil_of_length_eq_zero (by omega)

/- ---- What is known about the rows that went somewhere ---- -/

def Plan.layout (p : Plan) : Layout := ⟨p.info.w, p.info.h, p.info.interlaced, p.resizing⟩

/-- The pixels of a row of this pass -/
def shown (p : Plan) (q : Pass) (row : File) : List Color := (List.range (across p.info.w q)).map (stored p row)

/-- The pixel in column x, from its row -/
def pixel (p : Plan) (r : Task × File) (x : Nat) : Color := stored p r.2 ((x - r.1.1.column) / r.1.1.right)

/-- All pixels of row y are there, each one from its row. -/
def Has (p : Plan) (out : Produced) (y : Nat) (row : List (Option Color)) : Prop :=
  row.length = p.info.w ∧ ∀ x, x < p.info.w → ∃ r ∈ out, writesAt p.layout x y r = true ∧ row[x]? = some (some (pixel p r x))

theorem Has.more {p : Plan} {out : Produced} {y : Nat} {row : List (Option Color)} (has : Has p out y row) (new : Produced) : Has p (out ++ new) y row :=
  ⟨has.1, fun x hx => by obtain ⟨r, hr, a, b⟩ := has.2 x hx; exact ⟨r, List.mem_append_left _ hr, a, b⟩⟩

/-- What the resizer and the canvas have when these rows have left the ring -/
structure Taken (p : Plan) (m : Machine) (hands : List (Nat × List (Option Color))) (canvas : (y x : Nat) → Option Color) : Prop where
  handed : ∀ e ∈ hands, Has p m.out e.1 e.2
  count : hands.map (·.1) = List.range (if p.info.interlaced = false then m.ring.sent else if p.resizing ∧ m.pass = last then 2 * m.ring.sent else 0)
  canvas : p.info.interlaced = true → ∀ r ∈ m.out, (p.resizing = true → r.1.1 ≠ last) → ∀ x y, x < p.info.w → y < p.info.h →
    writesAt p.layout x y r = true → canvas y x = some (pixel p r x)

/-- A row that has all of its columns -/
theorem has_plain {p : Plan} {q : Pass} {j y : Nat} {row : File} {out : Produced} (there : ((q, j), row) ∈ out) (hq : q ∈ passes p.info.interlaced)
    (all : q.column = 0 ∧ q.right = 1) (hy : y < p.info.h) (is : y = q.row + j * q.down) : Has p out y ((shown p q row).map some) := by
  have wide : across p.info.w q = p.info.w := by unfold across; rw [all.1, all.2]; omega
  refine ⟨by simp [shown, wide], fun x hx => ⟨_, there, ?_, ?_⟩⟩
  · exact (writes_iff (s := p.layout) hx hy hq).mpr ⟨by rw [all.1, all.2]; omega, is⟩
  · simp [shown, wide, hx, pixel, all.1, all.2]

/-- A row of the canvas has all pixels if they come from rows that went there. -/
theorem has_canvas {p : Plan} {m : Machine} {handed : List (Nat × List (Option Color))} {canvas : (y x : Nat) → Option Color} {y : Nat}
    (t : Taken p m handed canvas) (lace : p.info.interlaced = true) (hy : y < p.info.h)
    (all : ∀ x, x < p.info.w → ∃ r ∈ m.out, writesAt p.layout x y r = true ∧ (p.resizing = true → r.1.1 ≠ last)) :
    Has p m.out y ((List.range p.info.w).map (canvas y)) := by
  refine ⟨by simp, fun x hx => ?_⟩
  obtain ⟨r, hr, hits, no⟩ := all x hx
  exact ⟨r, hr, hits, by simp [hx, t.canvas lace r hr no x y hx hy hits]⟩

/-- Rows of an even number are not in the last pass. -/
theorem even_row {p : Plan} {x y : Nat} {r : Task × File} (lace : p.info.interlaced = true) (hx : x < p.info.w) (hy : y < p.info.h)
    (hr : r.1.1 ∈ passes p.info.interlaced) (even : y % 2 = 0) (hits : writesAt p.layout x y r = true) : r.1.1 ≠ last := by
  obtain ⟨⟨q, j⟩, row⟩ := r
  intro is
  dsimp only at is hr
  subst is
  have := ((writes_iff (s := p.layout) hx hy hr).mp hits).2
  simp only [last] at this; omega

/- ---- The ring is emptied ---- -/

theorem find_range {c : Nat} {test : Nat → Bool} {k : Nat} (inside : k < c) (hit : test k = true) (only : ∀ j, test j = true → j = k) :
    (List.range c).find? test = some k := by
  cases found : (List.range c).find? test with
  | none => exact absurd hit (by simpa using List.find?_eq_none.mp found k (List.mem_range.mpr inside))
  | some j => rw [only j (List.find?_some found)]

/-- The rows in the ring as the reader sees them: with their numbers and their pixels -/
def ready (p : Plan) (m : Machine) : List (Nat × List Color) :=
  (List.range (m.ring.waiting + m.ring.again)).map fun k => (m.ring.sent + k, shown p m.pass (m.ring.supply k))

/-- What take_rows() does with them -/
theorem taken {p : Plan} {bits : Nat} {direct : Bool} {parts : Parts} {m : Machine} {handed : List (Nat × List (Option Color))}
    {canvas : (y x : Nat) → Option Color} (run : Machine.Run p.info.w p.info.h bits false direct (passes p.info.interlaced) parts m)
    (t : Taken p m handed canvas) :
    let rows := ready p m
    if p.info.interlaced = false then Taken p m.take (handed ++ rows.map fun (j, row) => (j, row.map some)) canvas
    else if m.pass = last ∧ p.resizing = true then
      Taken p m.take (handed ++ rows.flatMap fun (j, row) => [(2 * j, (List.range p.info.w).map (canvas (2 * j))), (2 * j + 1, row.map some)]) canvas
    else Taken p m.take handed fun y x => match rows.find? fun (j, _) => m.pass.row + j * m.pass.down = y with
      | some (_, row) => if m.pass.column ≤ x ∧ (x - m.pass.column) % m.pass.right = 0 then row[(x - m.pass.column) / m.pass.right]? else canvas y x
      | none => canvas y x := by
  intro rows
  obtain ⟨_, _, _, _, _, expected, g⟩ := Machine.good run
  have holds : Ring.Holds expected m.ring := by simpa [Machine.Storage] using g.storage
  have count := holds.count
  have inside := g.inside
  obtain ⟨before, all, sorts, there⟩ := Machine.order run
  obtain ⟨earlier, now⟩ := there rfl
  have hq : m.pass ∈ passes p.info.interlaced := by rw [all]; simp
  obtain ⟨_, _, _, low⟩ := pass_bounds hq p.info.w p.info.h
  have few : lines p.info.w p.info.h m.pass ≤ down p.info.h m.pass := by unfold lines; split; exact Nat.zero_le _; exact Nat.le_refl _
  have sent : m.take.ring.sent = m.ring.sent + (m.ring.waiting + m.ring.again) := by change m.ring.y = _; omega
  have out : m.take.out = m.out ++ (List.range (m.ring.waiting + m.ring.again)).map fun k => ((m.pass, m.ring.sent + k), m.ring.supply k) := rfl
  have new (k : Nat) (less : k < m.ring.waiting + m.ring.again) : ((m.pass, m.ring.sent + k), m.ring.supply k) ∈ m.take.out := by
    rw [out]; exact List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr less, rfl⟩)
  have fits (k : Nat) (less : k < m.ring.waiting + m.ring.again) : m.pass.row + (m.ring.sent + k) * m.pass.down < p.info.h := low _ (by omega)
  have olds : ∀ r ∈ m.out, r.1.1 ∈ passes p.info.interlaced ∧ (r.1.1 = m.pass → r.1.2 < m.ring.sent) := by
    intro r hr
    have twice := no_twice p.info.interlaced
    rw [all] at twice ⊢
    rcases sorts r hr with ⟨is, less⟩ | old
    · exact ⟨by rw [is]; simp, fun _ => less⟩
    · refine ⟨by simp [old], fun is => ?_⟩
      have := (List.nodup_append.mp twice).2.2 _ old m.pass (by simp)
      exact absurd is this
  by_cases plain : p.info.interlaced = false
  · -- All rows go to the resizer.
    rw [ite_eq_left plain]
    have single : m.pass = ⟨0, 0, 1, 1⟩ := by rw [plain] at hq; simpa [passes] using hq
    refine ⟨fun e he => ?_, ?_, fun lace => by rw [plain] at lace; cases lace⟩
    · rcases List.mem_append.mp he with old | he
      · rw [out]; exact (t.handed e old).more _
      · obtain ⟨_, hr, rfl⟩ := List.mem_map.mp he
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
        have less := List.mem_range.mp hk
        have low := fits k less
        refine has_plain (new k less) hq (by rw [single]; exact ⟨rfl, rfl⟩) ?_ ?_
        · rw [single] at low; simpa using low
        · rw [single]; simp
    · have old := t.count
      rw [ite_eq_left plain] at old
      rw [ite_eq_left plain, List.map_append, old, sent, List.range_add]
      simp [rows, ready, Function.comp_def]
  have lace : p.info.interlaced = true := by simpa using plain
  rw [ite_eq_right plain]
  by_cases pairs : m.pass = last ∧ p.resizing = true
  · -- The last pass goes to the resizer, with the even rows from the canvas.
    rw [ite_eq_left pairs]
    obtain ⟨is, resizing⟩ := pairs
    have none' : m.later = [] := by rw [lace, is] at all; exact last_ends all
    refine ⟨fun e he => ?_, ?_, fun _ r hr no x y hx hy hits => ?_⟩
    · rcases List.mem_append.mp he with old | he
      · rw [out]; exact (t.handed e old).more _
      · obtain ⟨_, hr, he⟩ := List.mem_flatMap.mp he
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
        have less := List.mem_range.mp hk
        have low := fits k less
        rw [is] at low
        simp only [last] at low
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · rw [out]
          refine Has.more (has_canvas t lace (by omega) fun x hx => ?_) _
          obtain ⟨q, hq', j, inside', hits⟩ := row_there (s := p.layout) (x := x) (y := 2 * (m.ring.sent + k)) hx (by change _ < p.info.h; omega)
          have other : q ≠ last := even_row (r := ((q, j), .empty)) lace hx (by omega) hq' (by omega) (hits .empty)
          have old : q ∈ before := by
            change q ∈ passes p.info.interlaced at hq'
            rw [all, none', is] at hq'
            simpa [other] using hq'
          obtain ⟨row, found⟩ := earlier q old j inside'
          exact ⟨_, found, hits row, fun _ => other⟩
        · refine has_plain (new k less) hq (by rw [is]; exact ⟨rfl, rfl⟩) (by dsimp only; omega) ?_
          rw [is]; simp only [last]; omega
    · have old := t.count
      rw [ite_eq_right plain, ite_eq_left ⟨resizing, is⟩] at old
      rw [ite_eq_right plain, ite_eq_left ⟨resizing, is⟩, List.map_append, old, sent, Nat.mul_add, List.range_add]
      congr 1
      simp only [rows, ready]
      generalize m.ring.waiting + m.ring.again = c
      induction c with
      | zero => rfl
      | succ c ih =>
        rw [List.range_succ, List.map_append, List.flatMap_append, List.map_append, ih, Nat.mul_succ, List.range_succ, List.range_succ]
        simp; omega
    · rw [out] at hr
      rcases List.mem_append.mp hr with old | hr
      · exact t.canvas lace r old no x y hx hy hits
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
        exact absurd is (no resizing)
  · -- They go to the canvas.
    rw [ite_eq_right pairs]
    refine ⟨fun e he => by rw [out]; exact (t.handed e he).more _, ?_, fun _ r hr no x y hx hy hits => ?_⟩
    · have old := t.count
      have no : ¬(p.resizing = true ∧ m.pass = last) := fun h => pairs ⟨h.2, h.1⟩
      rw [ite_eq_right plain, ite_eq_right no] at old
      have no' : ¬(p.resizing = true ∧ m.take.pass = last) := no
      rw [ite_eq_right plain, ite_eq_right no']; exact old
    · have pos := steps_some _ _ hq
      have search (k : Nat) (less : k < m.ring.waiting + m.ring.again) (is : y = m.pass.row + (m.ring.sent + k) * m.pass.down) :
          rows.find? (fun (j, _) => m.pass.row + j * m.pass.down = y) = some (m.ring.sent + k, shown p m.pass (m.ring.supply k)) := by
        simp only [rows, ready, List.find?_map]
        rw [find_range (k := k) less (by simp [Function.comp_def, is])]
        · rfl
        · intro j hj
          have : m.pass.row + (m.ring.sent + j) * m.pass.down = y := by simpa [Function.comp_def] using hj
          have := Nat.eq_of_mul_eq_mul_right pos.1 (show (m.ring.sent + j) * m.pass.down = (m.ring.sent + k) * m.pass.down by omega)
          omega
      rw [out] at hr
      rcases List.mem_append.mp hr with old | hr
      · have here := t.canvas lace r old no x y hx hy hits
        dsimp only
        split
        · next j row found =>
          split
          · next column =>
            -- Such a row would be the same as the old one.
            obtain ⟨k, hk, eq⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
            have is := List.find?_some found
            simp only [decide_eq_true_eq] at is
            cases eq
            have both := one_writer (s := p.layout) (b := ((m.pass, m.ring.sent + k), .empty)) hx hy (olds r old).1 hq hits
              ((writes_iff (s := p.layout) hx hy hq).mpr ⟨column, is.symm⟩)
            have := (olds r old).2 (by rw [both])
            rw [both] at this
            simp only at this; omega
          · exact here
        · exact here
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr
        obtain ⟨column, is⟩ := (writes_iff (s := p.layout) hx hy hq).mp hits
        dsimp only
        rw [search k (List.mem_range.mp hk) is]
        dsimp only
        rw [ite_eq_left column]
        have hit := (sends_iff (s := p.layout) hx hy hq _ _).mpr ((sends_iff (s := p.layout) hx hy hq _ _).mp hits)
        simp only [sends, Bool.and_eq_true, decide_eq_true_eq] at hit
        have narrow : (x - m.pass.column) / m.pass.right < across p.info.w m.pass := hit.1.1.1
        simp [shown, narrow, pixel]

/-- info: 'Kotsubu.Spec.Png.Runs.taken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms taken

end Kotsubu.Spec.Png.Runs
