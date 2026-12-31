import Spec.JpegPhysicalChunks

/-! # Entering and leaving a part of the emitted JPEG stream

A slice uses the code table of the entire scan. Its own symbol
counts may be different. Start reading at the bit length of all
earlier codewords and fields. Stop before any part of the suffix,
even when both boundaries land in the same stuffed byte. -/

namespace Kotsubu.Spec.Jpeg.PhysicalSlice
open Writer HeaderNames Decoded PhysicalCodes

variable {s : HeaderNames.Scan} {xs left right : List Input} {plan : List Schedule.Action}

theorem decode (use : Schedule.Plan s xs plan) (ready : ∀ t ∈ xs, Prepared s t)
    (file : File) (start : Nat) (feed : Feeds .jpeg file start (s.stream xs)) :
    Schedule.decode s.mode s.tables file start plan =
      .ok (xs.map (fun t => Issued.request (s.item t)), start + (s.stream xs).length) := by
  have every := usable ready
  obtain ⟨bits, emit, read⟩ := write_read_used (fun t ht => (every t ht).1)
    (List.all_eq_true.mpr fun t ht => (every t ht).2)
  rw [written ready] at emit
  cases emit
  simp only [Schedule.decode, Schedule.program use, read _ _ feed,
    read_bind, Schedule.recovered use ready, read_pure]

theorem interval (use : Schedule.Plan s xs plan) (ready : ∀ t ∈ xs, Prepared s t)
    (front back : List Bool) :
    Entropy.receive s (pack .jpeg ((front ++ s.stream xs) ++ back)) front.length plan =
      .ok (xs.map (fun t => Issued.request (s.item t)), front.length + (s.stream xs).length) := by
  have feed := (packed_feeds .jpeg ((front ++ s.stream xs) ++ back)).append.1.append.2
  rw [Nat.zero_add] at feed
  simp only [Entropy.receive, unpack_pack, read_bind, decode use ready _ _ feed]

theorem append (s : HeaderNames.Scan) (a b : List Input) : s.stream (a ++ b) = s.stream a ++ s.stream b := by
  rw [HeaderNames.Scan.stream, List.map_append, List.flatMap_append]
  rfl

attribute [local irreducible] Entropy.receive HeaderNames.Scan.stream Entropy.send Writer.pack

theorem receive {ws ns : List Nat} (h : Given s ws (left ++ xs ++ right))
    (total : ns.sum = ws.length) (use : Schedule.Plan s xs plan) {w : Writer.Buffer}
    (clean : w.held.Clean ∧ w.held.size < 8) (tail : List UInt8) (back : List Bool) :
    Entropy.receive s (PhysicalChunks.file s ws ns w tail back)
      ((w.bits .jpeg).length + (s.stream left).length) plan =
      .ok (xs.map (fun t => Issued.request (s.item t)),
        (w.bits .jpeg).length + (s.stream left).length + (s.stream xs).length) := by
  have ready : ∀ t ∈ xs, Prepared s t := fun t ht =>
    checked (accounted h).1 t (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr ht))))
  rw [PhysicalChunks.same total, PhysicalFile.file, Entropy.finish, (PhysicalFile.bits h clean tail).2.2,
    append, append, ← List.append_assoc, ← List.append_assoc, List.append_assoc _ (s.stream right) back,
    ← List.length_append]
  exact interval use ready _ _
/-- info: 'Kotsubu.Spec.Jpeg.PhysicalSlice.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decode

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalSlice.interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms interval

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalSlice.append' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms append

/-- info: 'Kotsubu.Spec.Jpeg.PhysicalSlice.receive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms receive

end Kotsubu.Spec.Jpeg.PhysicalSlice
