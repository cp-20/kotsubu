import Spec.PngPull

/-! # The bytes and the order of the passes -/

namespace Kotsubu.Spec.Png.Places

open ReadFacts

theorem extent (limit first step : Nat) :
    count limit first step = (limit + step - 1 - first) / step := by
  unfold count
  by_cases inside : first ≤ limit
  · congr 1; omega
  by_cases pos : 0 < step
  · rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  · simp [show step = 0 by omega]

theorem count_across (w : Nat) (p : Pass) : count w p.column p.right = across w p := extent ..
theorem count_down (h : Nat) (p : Pass) : count h p.row p.down = down h p := extent ..

theorem used_cons (w h bits : Nat) (p : Pass) (ps : List Pass) :
    used w h bits (p :: ps) = lines w h p * stride w bits p + used w h bits ps := by
  simp [used]

theorem all_cons {data : File} {w h bits i : Nat} {p : Pass} {ps : List Pass} {found : Record}
    (ok : allRows data w h bits (p :: ps) i = .ok found) :
    i + lines w h p * stride w bits p ≤ data.size ∧
    ∃ rs more, rows data (stride w bits p - 1) ((bits + 7) / 8) (lines w h p) i
        ⟨.replicate (stride w bits p - 1) 0⟩ = .ok rs ∧
      allRows data w h bits ps (i + lines w h p * stride w bits p) = .ok more ∧
      (p, rs.toArray) :: more = found := by
  simp only [allRows, count_across, count_down, rule_ok, decide_eq_true_eq] at ok
  obtain ⟨space, found⟩ := ok
  obtain ⟨rs, result, next⟩ := bind_ok.mp found
  obtain ⟨more, done, eq⟩ := bind_ok.mp next
  refine ⟨space, rs, more, ?_, done, pure_ok.mp eq⟩
  simpa [stride, lines] using result

theorem covered {data : File} {w h bits i : Nat} {ps : List Pass} {found : Record}
    (ok : allRows data w h bits ps i = .ok found) :
    used w h bits ps ≤ data.size - i ∧ found.map Prod.fst = ps := by
  induction ps generalizing i found with
  | nil =>
    simp only [allRows, pure_ok] at ok
    simp [used, ← ok]
  | cons p ps ih =>
    obtain ⟨space, rs, more, _, next, rfl⟩ := all_cons ok
    obtain ⟨length, order⟩ := ih next
    rw [used_cons]
    exact ⟨by omega, by simp [order]⟩

theorem scan_prefix {data : File} {w h bits i : Nat} {ps : List Pass} {found : Record}
    (ok : allRows data w h bits ps i = .ok found)
    {parts : Parts} (before : parts.flatten <+: data.data.toList.drop i)
    (enough : used w h bits ps ≤ parts.flatten.length) :
    ∃ rest, scan w h bits ps parts = some (found, rest) ∧
      rest.flatten = parts.flatten.drop (used w h bits ps) := by
  induction ps generalizing i parts found with
  | nil =>
    simp only [allRows, pure_ok] at ok
    exact ⟨parts, by simp [scan, ← ok], by simp [used]⟩
  | cons p ps ih =>
    obtain ⟨_, rs, more, each, next, rfl⟩ := all_cons ok
    rw [used_cons] at enough
    have width : 1 + (stride w bits p - 1) = stride w bits p := by unfold stride; omega
    obtain ⟨rest, done, left⟩ := decode_rows each before (by rw [width]; omega)
    rw [width] at done left
    obtain ⟨tail, eq⟩ := before
    have unused : rest.flatten <+: data.data.toList.drop (i + lines w h p * stride w bits p) := by
      rw [← List.drop_drop, ← eq, List.drop_append_of_le_length (by omega), left]
      exact ⟨tail, rfl⟩
    obtain ⟨after, complete, suffix⟩ := ih next unused (by rw [left, List.length_drop]; omega)
    exact ⟨after, by simp [scan, done, complete], by rw [suffix, left, List.drop_drop, used_cons]⟩

theorem prefix_bytes : PrefixBytes := by
  intro data w h bits interlaced parts all before enough ok
  exact scan_prefix ok (by simpa using before) enough

theorem bytes : Bytes := by
  intro data w h bits interlaced parts all eq ok
  have length := (covered ok).1
  have enough : used w h bits (passes interlaced) ≤ parts.flatten.length := by simpa [eq] using length
  obtain ⟨rest, done, left⟩ := prefix_bytes data w h bits interlaced parts all (by rw [eq]; exact ⟨[], by simp⟩) enough ok
  exact ⟨rest, done, by rw [left, eq]⟩

end Kotsubu.Spec.Png.Places
