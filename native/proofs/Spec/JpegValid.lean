import Spec.JpegBroken
import Spec.JpegReady

/-! # All scans of a valid baseline file

What JpegReady.lean, JpegOrderFrom.lean and JpegBroken.lean say, for the bytes of a file that `readJpeg` accepts. -/

namespace Kotsubu.Spec.Jpeg.Broken

open ReadFacts WalkFollowed
open ScanPlaces (at0)

/-- Where the data of each scan begins, and that no segment has more data than the file -/
theorem segments_coded {f : File} : ∀ (most i : Nat) (all : List Segment), segments f i most = .ok all → ∀ s ∈ all,
    (s.coded.map (·.size)).sum ≤ f.size ∧ (s.marker = 0xda → ∃ i stop, i ≤ f.size ∧ allCoded f i 0 f.size = .ok (s.coded, stop))
  | 0, _, _, h => by simp [segments, missing] at h
  | most + 1, i, all, h => by
    rw [segments] at h
    simp only [bind_ok] at h
    obtain ⟨⟨code, i⟩, -, h⟩ := h
    dsimp only at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      intro s hs
      cases hs
    · simp only [bind_ok, rule_is, exists_const, decide_eq_true_eq] at h
      obtain ⟨-, length, -, least, data, there, h⟩ := h
      have inside : i + length ≤ f.size := by
        unfold part at there
        simp only [bind_ok, rule_is, decide_eq_true_eq] at there
        obtain ⟨-, inside, -⟩ := there
        omega
      have parts : ∃ coded next others, (code = 0xda → allCoded f (i + length) 0 f.size = .ok (coded, next)) ∧ (code ≠ 0xda → coded = []) ∧
          segments f next most = .ok others ∧ all = { marker := code, data, coded } :: others := by
        split at h
        · next yes =>
          simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
          obtain ⟨⟨coded, next⟩, scan, others, rest, same⟩ := h
          exact ⟨coded, next, others, fun _ => scan, fun no => absurd yes no, rest, same.symm⟩
        · next no =>
          simp only [bind_ok, pure, Except.pure, Except.ok.injEq] at h
          obtain ⟨⟨coded, next⟩, scan, others, rest, same⟩ := h
          rw [Prod.mk.injEq] at scan
          exact ⟨coded, next, others, fun yes => absurd yes no, fun _ => scan.1.symm, rest, same.symm⟩
      obtain ⟨coded, next, others, scan, none, rest, same⟩ := parts
      subst same
      intro s hs
      rcases List.mem_cons.mp hs with same | other
      · subst same
        by_cases is_scan : code = 0xda
        · have := allCoded_size _ _ _ _ _ (scan is_scan)
          exact ⟨by simp only; omega, fun _ => ⟨i + length, next, inside, scan is_scan⟩⟩
        · rw [none is_scan]
          exact ⟨by simp, fun yes => absurd yes is_scan⟩
      · exact segments_coded most next others rest s other

/-- **For each scan of a valid baseline file**, there is a right order of its squares, with the data that the definition finds in
    the file. Whatever the reader does in this scan like `Both`, its two programs find no fault, and it has no reason to refuse
    the file. -/
theorem scans_valid {f : File} {first : Nat} {all front back : List Segment} {segment : Segment} {strict : Bool} {p : Photo} (small : f.size < 2 ^ 31)
    (read : segments f first f.size = .ok all) (valid : photo all strict = .ok p) (sequential : p.progressive = false) (bits : p.bits = 8)
    (parts : all = front ++ segment :: back) (scan : segment.marker = 0xda) :
    ∃ s frame next band channels parts final i,
      front.foldlM step { strict, coded := (all.flatMap fun s => s.coded.map (·.size)).sum, lines := linesBehind all } = .ok s ∧ s.frame = some frame ∧
      s.scan frame segment.data segment.coded = .ok next ∧ (orderOf s frame band channels parts segment.coded).Right final ∧
      s.parts frame band channels segment.data = .ok parts ∧ Started s frame segment.data band channels parts ∧
      next = afterScan frame channels final ∧
      ∀ (component : Nat → Nat) (any : WalkFollowed.Any) (data : Nat → Nat) (any' : ScanFollowed.Any) (j k m : Nat) (t : ScanFollowed.State) (w : WalkFollowed.State),
        Numbers (orderOf s frame band channels parts segment.coded) component → (∀ i, i < f.size → data i = at0 f i) →
        any'.scanByte = k → k < 2 ^ 31 → any'.mark = m → m < 2 ^ 31 →
        Both (orderOf s frame band channels parts segment.coded) component any f data any' i j t w →
        w.saidWalk.status = 0 ∧ t.saidScan.status ≠ 3 := by
  have each := segments_coded _ _ _ read
  have sizes : ∀ segment ∈ all, 8 * (segment.coded.map (·.size)).sum < 2 ^ 64 := by
    intro x hx
    have := (each x hx).1
    omega
  have here : segment ∈ all := by simp [parts]
  obtain ⟨s, frame, next, before, some, one, ready⟩ := scans_ready sizes valid sequential bits parts scan
  obtain ⟨band, channels, parts', final, right, chosen, began, -, same⟩ := scan_right ready (sizes _ here) one
  obtain ⟨i, stop, inside, coded⟩ := (each _ here).2 scan
  refine ⟨s, frame, next, band, channels, parts', final, i, before, some, one, right, chosen, began, same, ?_⟩
  intro component any data any' j k m t w numbers reads byte k_small mark m_small both
  have scanned : Scanned (orderOf s frame band channels parts' segment.coded) f data any' i :=
    ⟨reads, ⟨k, byte, k_small⟩, ⟨m, mark, m_small⟩, small, inside, stop, f.size, coded⟩
  have := never_broken right numbers scanned both
  exact ⟨this.1, this.2.1⟩

/-- info: 'Kotsubu.Spec.Jpeg.Broken.scans_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scans_valid

end Kotsubu.Spec.Jpeg.Broken
