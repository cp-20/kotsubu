import Spec.WriterTree

/-! # Canonical codes for every valid writer table -/

namespace Kotsubu.Spec.Writer

theorem valid_bounds {k size table} (v : valid k size table) :
    ∀ p ∈ table, p.1 < size ∧ 1 ≤ p.2 ∧ p.2 ≤ k.limit := by
  simp only [valid, Bool.and_eq_true] at v
  intro p hp
  have h := List.all_eq_true.mp v.1.1 p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem valid_order {k size table} (v : valid k size table) (h : k ≠ .jpeg) :
    InOrder size table ∧ full k table := by
  have b := valid_bounds v
  simp only [valid, h, ite_false, Bool.and_eq_true, decide_eq_true_eq] at v
  exact ⟨⟨fun p hp => (b p hp).1, v.1.2, sorted_of_merge v.2.1⟩, v.2.2⟩

theorem valid_jpeg {size table} (v : valid .jpeg size table) :
    (∀ p ∈ table, 1 ≤ p.2 ∧ p.2 ≤ 16) ∧ space 16 table ≤ 2 ^ 16 ∧
    dht table = jpegTable (rows table 1 16) := by
  have inside : ∀ p ∈ table, 1 ≤ p.2 ∧ p.2 ≤ 16 := fun p hp => (valid_bounds v p hp).2
  simp only [valid, ite_true, Bool.and_eq_true] at v
  have h := v.2.2
  unfold reserved at h
  refine ⟨inside, ?_⟩
  cases e : table.getLast? with
  | none =>
    have := List.getLast?_eq_none_iff.mp e
    subst table
    exact ⟨by simp [space], jpeg_rows inside .nil⟩
  | some pair =>
    simp only [e, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨Nat.le.intro h.2, jpeg_rows inside (sorted_of_merge h.1.1)⟩

theorem not_jpeg {k : Kind} (h : k.format ≠ .jpeg) : k ≠ .jpeg := by
  rintro rfl
  exact h rfl

theorem is_jpeg {k : Kind} (h : k.format = .jpeg) : k = .jpeg := by
  cases k <;> simp_all [Kind.format]

theorem valid_other {k size table} (v : valid k size table) (h : k.format ≠ .jpeg)
    (single : k.format = .webp → table.length ≠ 1) :
    InOrder size table ∧ (∀ p ∈ table, 1 ≤ p.2 ∧ p.2 ≤ 15) ∧ space 15 table = 2 ^ 15 := by
  obtain ⟨order, full'⟩ := valid_order v (not_jpeg h)
  have limit : k.limit ≤ 15 := by cases k <;> simp_all [Kind.format, Kind.limit]
  have bound : ∀ p ∈ table, p.2 ≤ k.limit := fun p hp => (valid_bounds v p hp).2.2
  refine ⟨order, fun p hp => ⟨(valid_bounds v p hp).2.1, Nat.le_trans (bound _ hp) limit⟩,
    space_grow limit bound ?_⟩
  match table with
  | [] | _ :: _ :: _ => simpa [full] using full'
  | [(s, n)] =>
    simp only [full, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at full'
    exfalso
    apply single _ rfl
    rcases full'.2 with (rfl | rfl) | rfl <;> rfl

private theorem interval_paths (i x : Nat) (rs : List (List Nat)) :
    ((intervals x rs).zipIdx i |>.flatMap fun ((first, row), j) =>
      row.toList.mapIdx fun k s => (s, high (j + 1) (first + k))) =
      (series (i + 1) x rs).map entryPath := by
  induction rs generalizing i x with
  | nil => rfl
  | cons row rest ih =>
    rw [intervals, List.zipIdx_cons, List.flatMap_cons, series, List.map_append, ih]
    congr 1
    apply List.ext_getElem <;> simp [entryPath, consecutive]

theorem deflate_spec {size table} (order : InOrder size table) :
    specified .deflate size table = some ((series 1 0 (rows table 1 15)).map entryPath) := by
  unfold specified
  simp only [deflate_rows order]
  exact congrArg some (interval_paths 0 0 _)

theorem jpeg_spec {size table} (v : valid .jpeg size table) :
    specified .jpeg size table = some ((series 1 0 (rows table 1 16)).map entryPath) := by
  simp only [specified, (valid_jpeg v).2.2, jpeg_all]
  rfl

private theorem store_bits (f : Format) (e : Entry) :
    (fun (s, w) => (s, Word.bits w f)) (storeCode f e) = entryPath e := by
  obtain ⟨n, x, s⟩ := e
  by_cases h : f = .jpeg
  · subst f; simp [storeCode, entryPath, high]
  · simp [storeCode, entryPath, h, bits_low h, low_reverse]

private theorem ordinary {f : Format} {size width table}
    (single : f = .webp → table.length ≠ 1)
    (inside : ∀ p ∈ table, 1 ≤ p.2 ∧ p.2 ≤ width)
    (room : space width table ≤ 2 ^ width)
    (spec : specified f size table = some ((series 1 0 (rows table 1 width)).map entryPath)) :
    agrees f size table (number f table) := by
  have permutation := assign_perm inside
  have normal : number f table = (assign (first table) table).map (storeCode f) := by
    unfold number
    split
    · exact False.elim (single rfl rfl)
    · rfl
  simp only [agrees, normal, spec, Option.any_some, Bool.and_eq_true, List.isPerm_iff]
  constructor
  · apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨⟨n, x, s⟩, h, rfl⟩ := List.mem_map.mp hp
    have hx : x < 2 ^ n := series_fits inside room _ (permutation.mem_iff.mp h)
    by_cases hf : f = .jpeg
    · simp [storeCode, hf, hx]
    · simp [storeCode, hf, reverse_fits]
  · rw [List.map_map]
    have e : (fun (s, w) => (s, Word.bits w f)) ∘ (storeCode f) = entryPath :=
      funext (store_bits f)
    rw [e]
    exact permutation.symm.map _

theorem webp_one {size s n} (order : InOrder size [(s, n)]) (hn : 1 ≤ n ∧ n ≤ 15) :
    Vp8l.codeOf (listed size [(s, n)]).toList = .ok (.symbol s) := by
  have inside : ∀ p ∈ [(s, n)], 1 ≤ p.2 ∧ p.2 ≤ 15 := by simpa using hn
  have eq : labels 1 (rows [(s, n)] 1 15) = [(n, s)] :=
    List.perm_singleton.mp (labels_perm inside).symm
  unfold Vp8l.codeOf
  rw [webp_rows order, eq]
  rfl

theorem canonical : Canonical := by
  intro k size table v
  cases f : k.format with
  | jpeg =>
    have e := is_jpeg f
    subst k
    obtain ⟨inside, room, _⟩ := valid_jpeg v
    exact ordinary (by simp) inside room (jpeg_spec v)
  | deflate =>
    obtain ⟨order, inside, room⟩ := valid_other v (by simp [f]) (by simp [f])
    exact ordinary (by simp) inside (Nat.le_of_eq room) (deflate_spec order)
  | webp =>
    by_cases one : table.length = 1
    · obtain ⟨⟨s, n⟩, rfl⟩ := List.length_eq_one_iff.mp one
      have hl : k.limit ≤ 15 := by cases k <;> simp_all [Kind.format, Kind.limit]
      have h := (valid_bounds v (s, n) (by simp)).2
      have code := webp_one (valid_order v (not_jpeg (by simp [f]))).1
        ⟨h.1, Nat.le_trans h.2 hl⟩
      simp [agrees, number, specified, code, paths, Word.bits, Except.toOption, List.isPerm_iff]
    · obtain ⟨order, inside, room⟩ := valid_other v (by simp [f]) (fun _ => one)
      obtain ⟨tree, found, paths_eq⟩ := webp_paths order inside one room
      apply ordinary (fun _ => one) inside (Nat.le_of_eq room)
      simp [specified, found, paths_eq, Except.toOption]

end Kotsubu.Spec.Writer
