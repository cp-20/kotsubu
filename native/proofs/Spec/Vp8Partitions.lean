import Spec.Vp8StartBools

/-! # The VP8 token partitions

Follow the list of sizes in the file before taking the remainder for the
last partition. A successful start on every partition ensures that even
the last has a byte. All unused entries point just past the data. -/

namespace Kotsubu.Spec.Vp8.Places

namespace Partition

def add (pair : Array Span × Nat) (file : File) : Array Span × Nat :=
  let (spans, pos) := pair
  (spans.push ⟨pos, pos + file.size⟩, pos + file.size)

def step (f : File) (sizes last : Nat) (pair : Array Span × Nat) (i : Nat) :
    Option (Array Span × Nat) := do
  let (spans, pos) := pair
  let left := f.size - pos
  let n := if i < last then min (little24 f (sizes + 3 * i)) left else left
  guard (i ≠ last ∨ 0 < n)
  return (spans.push ⟨pos, pos + n⟩, pos + n)

variable {f : File} {sizes last pos i n : Nat} {files : List File} {ds : List Decoder}

/-- Use a read of a list one element at a time. -/
theorem map_cons {x : α} {xs : List α} {ys : List β} {read : α → Read β}
    (h : (x :: xs).mapM read = .ok ys) :
    ∃ y rest, read x = .ok y ∧ xs.mapM read = .ok rest ∧ ys = y :: rest := by
  rw [List.mapM_cons] at h
  obtain ⟨y, first, h⟩ := Plain.bind_ok h
  obtain ⟨rest, tail, h⟩ := Plain.bind_ok h
  exact ⟨y, rest, first, tail, (Except.ok.inj h).symm⟩

theorem starts (h : files.mapM Decoder.start = .ok ds) :
    files.map start = ds.map coderOf ∧ ∀ file ∈ files, 0 < file.size := by
  induction files generalizing ds with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst ds
    simp
  | cons file files ih =>
    obtain ⟨d, rest, read, tail, rfl⟩ := map_cons h
    obtain ⟨eq, _, _, size, _⟩ := start_bools file d read
    obtain ⟨map, nonempty⟩ := ih tail
    refine ⟨by simp [eq, map], ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | mem
    · exact size
    · exact nonempty v mem

theorem taken {file : File} (h : part f pos n = .ok file) :
    pos + n ≤ f.size ∧ file.size = n ∧ (Span.mk pos (pos + n)).data f = file := by
  obtain ⟨bound, slice⟩ := Plain.part_ok h
  refine ⟨bound, ?_, slice⟩
  rw [← slice, ByteArray.size_extract, Nat.min_eq_left bound]
  omega

theorem regular {spans : Array Span} {len : Nat} (before : i < last)
    (size : little f (sizes + 3 * i) 3 = .ok len)
    (past : sizes + 3 * last ≤ pos) (fit : pos + len ≤ f.size) :
    step f sizes last (spans, pos) i = some (spans.push ⟨pos, pos + len⟩, pos + len) := by
  rw [Plain.three f _ (by omega)] at size
  have eq := Except.ok.inj size
  have other : i ≠ last := by omega
  simp [step, before, eq, Nat.min_eq_left (by omega : len ≤ f.size - pos), guard, other]

theorem final_entry {spans : Array Span} (last sizes : Nat) (room : pos < f.size) :
    step f sizes last (spans, pos) last =
      some (spans.push ⟨pos, pos + (f.size - pos)⟩, pos + (f.size - pos)) := by
  simp [step, guard, show 0 < f.size - pos by omega]

theorem unused (f : File) (sizes n : Nat) (after : last < i) (spans : Array Span) :
    (List.range' i n).foldlM (step f sizes last) (spans, f.size) =
      some (spans ++ Array.replicate n ⟨f.size, f.size⟩, f.size) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_1_concat, List.foldlM_append, ih]
    have other : i + n ≠ last := by omega
    have later : ¬ i + n < last := by omega
    simp [step, guard, later, other, Array.replicate_succ, Array.push_append]


/-- The sizes and the payloads advance together. The prefix records the
    entries already written by the loop. -/
theorem slices {lengths : List Nat} (prefixSpans : Array Span)
    (count : i + n = last) (past : sizes + 3 * last ≤ pos)
    (lengths_ok : (List.range' i n).mapM (fun k => little f (sizes + 3 * k) 3) = .ok lengths)
    (read : tokenPartitions.go f pos lengths = .ok files)
    (nonempty : ∀ file ∈ files, 0 < file.size) :
    pos < f.size ∧ files.length = n + 1 ∧ ∃ spans,
      files.foldl add (prefixSpans, pos) = (spans, f.size) ∧
      spans.toList.map (·.data f) = prefixSpans.toList.map (·.data f) ++ files ∧
      (List.range' i (n + 1)).foldlM (step f sizes last) (prefixSpans, pos) = some (spans, f.size) := by
  induction n generalizing i pos lengths files prefixSpans with
  | zero =>
    simp only [List.range'_zero, List.mapM_nil, pure, Except.pure, Except.ok.injEq] at lengths_ok
    subst lengths
    rw [tokenPartitions.go] at read
    obtain ⟨file, slice, read⟩ := Plain.bind_ok read
    simp only [pure, Except.pure, Except.ok.injEq] at read
    subst files
    obtain ⟨fit, size, data⟩ := taken slice
    have nonzero := nonempty file (by simp)
    have room : pos < f.size := by omega
    have stop : pos + (f.size - pos) = f.size := by omega
    have eq : i = last := by omega
    refine ⟨room, rfl, prefixSpans.push ⟨pos, pos + (f.size - pos)⟩, ?_, ?_, ?_⟩
    · simp only [List.foldl_cons, List.foldl_nil, add, size, stop]
    · simp [data]
    · rw [eq, List.range'_succ, List.foldlM_cons, final_entry last sizes room]
      simp [stop]
  | succ n ih =>
    rw [List.range'_succ] at lengths_ok
    obtain ⟨len, rest, size, sizes_ok, rfl⟩ := map_cons lengths_ok
    rw [tokenPartitions.go] at read
    obtain ⟨file, slice, read⟩ := Plain.bind_ok read
    obtain ⟨tail, tail_ok, read⟩ := Plain.bind_ok read
    simp only [pure, Except.pure, Except.ok.injEq] at read
    subst files
    obtain ⟨fit, amount, data⟩ := taken slice
    obtain ⟨room, length, spans, written, contents, next⟩ :=
      ih (prefixSpans.push ⟨pos, pos + len⟩) (i := i + 1) (pos := pos + len) (by omega)
        (by omega) sizes_ok tail_ok (fun v hv => nonempty v (by simp [hv]))
    refine ⟨by omega, by simp [length], spans, ?_, ?_, ?_⟩
    · simp only [List.foldl_cons, add, amount]
      exact written
    · simpa [data] using contents
    · rw [List.range'_succ, List.foldlM_cons, regular (by omega) size past fit]
      exact next

theorem mask {count : Nat} (allowed : count ∈ [1, 2, 4, 8]) (y : Nat) :
    y &&& (count - 1) = y % count := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at allowed
  rcases allowed with rfl | rfl | rfl | rfl
  · exact Nat.and_two_pow_sub_one_eq_mod y 0
  · exact Nat.and_two_pow_sub_one_eq_mod y 1
  · exact Nat.and_two_pow_sub_one_eq_mod y 2
  · exact Nat.and_two_pow_sub_one_eq_mod y 3


theorem all_eight {count : Nat} (bound : count ≤ 8) (positive : 0 < count)
    (spans : Array Span) (room : sizes + 3 * (count - 1) < f.size)
    (ok : (List.range' 0 count).foldlM (step f sizes (count - 1)) (#[], sizes + 3 * (count - 1)) =
      some (spans, f.size)) :
    openParts f sizes (count - 1) = some ⟨f.size - (sizes + 3 * (count - 1)),
      spans ++ Array.replicate (8 - count) ⟨f.size, f.size⟩⟩ := by
  have range : List.range 8 = List.range' 0 count ++ List.range' count (8 - count) := by
    have eq := List.range'_append_1 (s := 0) (m := count) (n := 8 - count)
    rw [Nat.zero_add, show count + (8 - count) = 8 by omega] at eq
    exact List.range_eq_range'.trans eq.symm
  have loop : (List.range 8).foldlM (step f sizes (count - 1)) (#[], sizes + 3 * (count - 1)) =
      some (spans ++ Array.replicate (8 - count) ⟨f.size, f.size⟩, f.size) := by
    rw [range, List.foldlM_append, ok]
    exact unused f sizes (8 - count) (by omega) spans
  unfold openParts
  change (do guard (sizes + 3 * (count - 1) < f.size)
             let (arr, _) ← (List.range 8).foldlM (step f sizes (count - 1)) (#[], sizes + 3 * (count - 1))
             return Parts.mk (f.size - (sizes + 3 * (count - 1))) arr) = _
  simp [guard, room, loop]

theorem stop (files : List File) (spans : Array Span) (pos : Nat) :
    (files.foldl add (spans, pos)).2 = pos + (files.map (·.size)).sum := by
  induction files generalizing spans pos with
  | nil => simp
  | cons f rest ih =>
    simp only [List.foldl_cons, add, List.map_cons, List.sum_cons, ih, Nat.add_assoc]

theorem bytes (sizes : Nat) (files : List File) :
    (partsOf sizes files).bytes = (files.map (·.size)).sum := by
  change (files.foldl add (#[], sizes + 3 * (files.length - 1))).2 - (sizes + 3 * (files.length - 1)) = _
  rw [stop, Nat.add_sub_cancel_left]

end Partition

theorem token_partitions : TokenPartitions := by
  intro f sizes count files ds allowed read init
  obtain ⟨coders, nonempty⟩ := Partition.starts init
  have limits : 0 < count ∧ count ≤ 8 := by simp at allowed; omega
  unfold tokenPartitions at read
  obtain ⟨lengths, lens, ok⟩ := Plain.bind_ok read
  rw [List.range_eq_range'] at lens
  obtain ⟨room, size, spans, written, contents, next⟩ := Partition.slices #[]
    (last := count - 1) (by omega) (by omega) lens ok nonempty
  rw [show count - 1 + 1 = count by omega] at size next
  simp only [List.map_nil, List.nil_append] at contents
  have length := congrArg List.length contents
  rw [List.length_map, size] at length
  have actual : partsOf sizes files = ⟨f.size - (sizes + 3 * (count - 1)),
      spans ++ Array.replicate (8 - count) ⟨f.size, f.size⟩⟩ := by
    change (let first := sizes + 3 * (files.length - 1)
            let (arr, stop) := files.foldl Partition.add (#[], first)
            Parts.mk (stop - first) (arr ++ Array.replicate (8 - files.length) (Span.mk stop stop))) = _
    simp only [size, written]
  dsimp only
  rw [actual]
  refine ⟨Partition.all_eight limits.2 limits.1 spans room next, size, ?_, coders, Partition.mask allowed⟩
  simp only [Array.toList_append, List.take_append_of_le_length (by omega : count ≤ spans.toList.length),
    List.take_of_length_le (by omega : spans.toList.length ≤ count), contents]

/-- info: 'Kotsubu.Spec.Vp8.Places.token_partitions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms token_partitions

end Kotsubu.Spec.Vp8.Places
