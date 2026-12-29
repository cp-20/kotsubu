import Spec.JpegSteps

/-! # Why a JPEG scan that adds bits fits the reader's counter

An unseen level has fourteen chances to appear. Its first scan uses at least
one and each refinement uses one more. Count this progress over every level of
every component. A scan always has a component and a nonempty band. -/

namespace Kotsubu.Spec.Jpeg.TablesSame

open ReadFacts

private def earned (low : Option Nat) : Nat := 14 - low.getD 14

private def progress (c : Channel) (k : Nat) : Nat := earned (c.low k)

private def levels (c : Channel) : Nat := ((List.range 64).map (progress c)).sum

private def total (cs : List Channel) : Nat := (cs.map levels).sum

private theorem at_most {α : Type} (xs : List α) (f : α → Nat) (n : Nat) (limit : ∀ x, f x ≤ n) :
    (xs.map f).sum ≤ n * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
    have := limit x
    omega

private theorem increases {α : Type} (xs : List α) (f g : α → Nat) (more : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum ∧ ((∃ x ∈ xs, f x < g x) → (xs.map f).sum < (xs.map g).sum) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨le, lt⟩ := ih fun x mem => more x (List.mem_cons_of_mem _ mem)
    have head := more x (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨by omega, ?_⟩
    rintro ⟨a, mem, strict⟩
    rcases List.mem_cons.mp mem with rfl | there
    · omega
    · have := lt ⟨a, there, strict⟩
      omega

private theorem total_bound (cs : List Channel) : total cs ≤ 14 * 64 * cs.length := by
  apply at_most cs levels
  intro c
  simpa [levels] using at_most (List.range 64) (progress c) 14 (fun k => Nat.sub_le _ _)

private theorem start_adds {c d : Channel} {tables : Steps} {b : Band} {base : Bool}
    (start : c.start tables b base = .ok d) (range : b.first ≤ b.last ∧ b.last < 64)
    (bits : b.low ≤ 13 ∧ (b.high = 0 ∨ b.high = b.low + 1)) :
    levels c < levels d := by
  unfold Channel.start at start
  split at start
  case h_2 => cases start
  case h_1 steps found =>
    simp only [rule_ok, pure_ok] at start
    obtain ⟨-, -, -, each, rfl⟩ := start
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, decide_eq_true_eq] at each
    let added (k : Nat) := earned (if b.first ≤ k ∧ k ≤ b.last then some b.low else c.low k)
    have more (k : Nat) (hk : k < 64) (hit : b.first ≤ k ∧ k ≤ b.last) : progress c k < added k := by
      rcases each k hk with (no | no) | yes
      · exact absurd hit.1 no
      · exact absurd hit.2 no
      by_cases zero : b.high = 0 <;> simp [progress, added, earned, hit, yes, zero] <;> omega
    have weak (k : Nat) (hk : k ∈ List.range 64) : progress c k ≤ added k := by
      by_cases hit : b.first ≤ k ∧ k ≤ b.last
      · exact Nat.le_of_lt (more k (List.mem_range.mp hk) hit)
      · simp [progress, added, hit]
    have strict := (increases _ _ _ weak).2 ⟨b.first, List.mem_range.mpr (by omega), more _ (by omega) ⟨Nat.le_refl _, range.1⟩⟩
    simp only [levels, Bool.and_eq_true, decide_eq_true_eq]
    exact strict

/-- Every scan uses at least one of the available bits, even when it
    supplies only one low bit to one wave of one component. -/
theorem scan_adds {s : State} {frame next : Frame} {data : File} {coded : List File}
    (names : (frame.channels.map (·.id)).Nodup) (read : s.scan frame data coded = .ok next) :
    next.channels.length = frame.channels.length ∧ total frame.channels < total next.channels := by
  unfold State.scan at read
  simp only [bind_ok, rule_is, exists_const, pure_ok] at read
  obtain ⟨n, count, range, size, ids, readIds, sub, band, bandRead, started, starts, parts, -, -, final, decoded, rfl⟩ := read
  simp only [Bool.and_eq_true, decide_eq_true_eq] at range
  obtain ⟨fits, -, fields⟩ := scan_bytes count (of_decide_eq_true size) readIds bandRead range.1 sub
  have limits : (band.first ≤ band.last ∧ band.last < 64) ∧ (band.low ≤ 13 ∧ (band.high = 0 ∨ band.high = band.low + 1)) := by
    cases mode : frame.progressive with
    | false => rw [← fields]; simp [scanBand, mode]
    | true =>
      have b := fits.2.2.2 mode
      rw [fields] at b
      obtain ⟨where_, -, bits, later⟩ := b
      split at where_ <;> exact ⟨by omega, bits, later⟩
  have shapes := WalkFollowed.intervals_shape _ _ _ _ decoded
  have length : final.toList.length = started.length := by
    simpa [WalkFollowed.shape] using congrArg Array.size shapes
  let update := replaceChannel (started.zipWith withSquares final.toList)
  have selected (c : Channel) (here : c ∈ frame.channels) :
      if c.id ∈ ids then levels c < levels (update c) else levels c = levels (update c) := by
    have change := scan_channel names here starts length
    by_cases picked : c.id ∈ ids
    · rw [ite_eq_left picked] at change ⊢
      obtain ⟨d, grid, step, eq⟩ := change
      unfold update
      rw [eq]
      change levels c < levels d
      exact start_adds step limits.1 limits.2
    · rw [ite_eq_right picked] at change ⊢
      exact congrArg levels change.symm
  have weak (c : Channel) (here : c ∈ frame.channels) : levels c ≤ levels (update c) := by
    have := selected c here
    split at this <;> omega
  have one : ∃ id, id ∈ ids := by
    have len := (list_each readIds).1
    simp only [List.length_range] at len
    cases ids with
    | nil => simp at len; omega
    | cons id _ => exact ⟨id, by simp⟩
  obtain ⟨id, hit⟩ := one
  obtain ⟨c, here, same⟩ := List.mem_map.mp ((List.isSublist_iff_sublist.mp sub).subset hit)
  have strict := selected c here
  rw [ite_eq_left (show c.id ∈ ids by rw [same]; exact hit)] at strict
  change (frame.channels.map update).length = frame.channels.length ∧ total frame.channels < total (frame.channels.map update)
  simp only [List.length_map, true_and, total, List.map_map]
  exact (increases frame.channels levels (levels ∘ update) weak).2 ⟨c, here, strict⟩

private def Budget (s : State) : Prop :=
  s.scans ≤ (s.frame.map (fun f => total f.channels)).getD 0

private def count (seg : Segment) := if seg.marker = 0xda then 1 else 0

private theorem one {s after : State} {seg : Segment} {t : Header} (right : Agrees 0 0 0 t s)
    (budget : Budget s) (read : s.next seg = .ok after) :
    Budget after ∧ after.scans = s.scans + count seg ∧
    (seg.marker = 0xda → ∃ f, s.frame = some f ∧ s.scans < 14 * 64 * f.channels.length) := by
  unfold State.next at read
  dsimp only at read
  split at read
  case h_1 marker | h_2 marker =>
    simp only [bind_ok, pure_ok] at read
    obtain ⟨_, -, rfl⟩ := read
    simpa [Budget, count, marker] using budget
  case h_3 marker =>
    simp only [bind_ok, rule_is, pure_ok] at read
    obtain ⟨-, -, _, -, rfl⟩ := read
    simpa [Budget, count, marker] using budget
  case h_4 marker none | h_5 marker none | h_6 marker none =>
    simp only [bind_ok, pure_ok] at read
    obtain ⟨_, -, rfl⟩ := read
    simp [Budget, none] at budget
    simp [Budget, count, marker, budget]
  case h_7 f marker some =>
    simp only [bind_ok, pure_ok] at read
    obtain ⟨g, scan, rfl⟩ := read
    obtain ⟨same, more⟩ := scan_adds (right.frame f some).unique scan
    simp [Budget, some] at budget
    have bound := total_bound g.channels
    rw [same] at bound
    refine ⟨?_, by simp [count, marker], fun _ => ⟨f, some, by omega⟩⟩
    simp only [Budget, Option.map_some, Option.getD_some]
    omega
  case h_8 marker _ =>
    simp only [bind_ok, rule_is, pure_ok] at read
    obtain ⟨-, -, -, -, rfl⟩ := read
    simpa [count, marker] using budget
  case h_9 marker =>
    rw [pure_ok] at read
    subst read
    simpa [count, marker] using budget
  case h_10 =>
    split at read
    · next other =>
      rw [pure_ok] at read
      subst read
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at other
      simpa [count, show seg.marker ≠ 0xda by omega] using budget
    · repeat' split at read
      all_goals cases read

private theorem count_all : ∀ (segs : List Segment) (s last : State) (t : Header),
    (∀ seg ∈ segs, seg.data.size < 2 ^ 31) → Agrees 0 0 0 t s → Budget s →
    segs.foldlM WalkFollowed.step s = .ok last →
    Budget last ∧ (∃ u, Agrees 0 0 0 u last) ∧ last.scans = s.scans + (segs.filter (·.marker = 0xda)).length := by
  intro segs
  induction segs with
  | nil =>
    intro s last t _ right budget h
    simp only [List.foldlM_nil, pure_ok] at h
    subst last
    exact ⟨budget, ⟨t, right⟩, by simp⟩
  | cons seg segs ih =>
    intro s last t small right budget h
    rw [List.foldlM_cons, bind_ok] at h
    obtain ⟨next, first, rest⟩ := h
    unfold WalkFollowed.step at first
    simp only [bind_ok, pure_ok] at first
    obtain ⟨after, read, rfl⟩ := first
    obtain ⟨more, add, -⟩ := one right budget read
    have yes := observe_right (by decide) (by decide) (small seg (by simp)) right read
    obtain ⟨enough, final, many⟩ := ih { after with last := seg.marker } last _
      (fun x mem => small x (by simp [mem])) ⟨yes.table, yes.frame⟩ more rest
    refine ⟨enough, final, ?_⟩
    change last.scans = after.scans + _ at many
    by_cases tag : seg.marker = 0xda <;> simp [count, tag] at add ⊢ <;> omega

/-- Before any SOS the reader can count one more scan. A valid prefix
    cannot reach the limit while a still valid scan remains to be read. -/
theorem scan_limit {f : File} {i : Nat} {segs earlier rest : List Segment} {seg : Segment} {strict : Bool} {p : Photo}
    (parsed : segments f i f.size = .ok segs) (valid : photo segs strict = .ok p)
    (parts : segs = earlier ++ seg :: rest) (marker : seg.marker = 0xda) :
    ∃ s frame, earlier.foldlM WalkFollowed.step (initial segs strict) = .ok s ∧ s.frame = some frame ∧
      s.scans = (earlier.filter (·.marker = 0xda)).length ∧ s.scans < 14 * 64 * frame.channels.length := by
  obtain ⟨_, done, -⟩ := prefix_steps (earlier := earlier ++ [seg]) (rest := rest) parsed valid (by simp [parts])
  rw [List.foldlM_append, bind_ok] at done
  obtain ⟨s, before, single⟩ := done
  rw [List.foldlM_cons, bind_ok] at single
  obtain ⟨_, first, -⟩ := single
  unfold WalkFollowed.step at first
  rw [bind_ok] at first
  obtain ⟨_, read, -⟩ := first
  have small : ∀ x ∈ earlier, x.data.size < 2 ^ 31 := by
    intro x mem
    have := (headers_agree parsed).small x (by simp [parts, mem])
    omega
  obtain ⟨budget, ⟨_, right⟩, many⟩ := count_all earlier (initial segs strict) s (beginFile (following 0 0 0)) small
    ⟨file_right (following 0 0 0) default 0 0, fun _ h => by cases h⟩ (by simp [Budget, initial]) before
  obtain ⟨frame, seen, room⟩ := (one right budget read).2.2 marker
  exact ⟨s, frame, before, seen, by simpa [initial] using many, room⟩

/-- info: 'Kotsubu.Spec.Jpeg.TablesSame.scan_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scan_limit

end Kotsubu.Spec.Jpeg.TablesSame
