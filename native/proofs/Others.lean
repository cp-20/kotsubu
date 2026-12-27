import Memory

/- Proofs of the claims about the size of an animation, about the smaller file, and
   about the dictionary of a GIF file -/
namespace Kotsubu.Proofs
open Rules Claims Number

/- ---- The size of an animation ---- -/

theorem together_le (size : Nat → Nat → Nat) (most : Nat) (frames : List (Nat × Nat))
    (each : ∀ f ∈ frames, size f.1 f.2 ≤ most) : together size frames ≤ frames.length * most := by
  induction frames with
  | nil => simp [together]
  | cons f rest ih =>
    have own := each f (List.mem_cons_self ..)
    have others := ih fun g member => each g (List.mem_cons_of_mem _ member)
    simp only [together, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at *
    omega

theorem png_frame (w h : Nat) : storedFrame w h ≤ (4 * w + 1) * h * 101 / 100 + 256 := by
  simp only [storedFrame, stored]
  generalize (4 * w + 1) * h = bytes
  omega

theorem movies : Movies where
  webpFrame w h := by
    show 24 + 8 + (4 * w * h + plainHead) + 1 ≤ 4 * w * h + 128
    simp only [plainHead]
    omega
  enough frames w h few pixels := by
    show frames * (4 * w * h + 128) + 262144 + 1024 ≤ 12582912
    have same : frames * (4 * w * h) = 4 * (frames * (w * h)) := by
      rw [Nat.mul_assoc, Nat.mul_left_comm]
    rw [Nat.mul_add, same]
    simp only [mostFrames] at few
    omega
  pngFrame := png_frame
  webp frames w h profile inside small := by
    have most := together_le largestFrame (largestFrame w h) frames fun f member => by
      have pixels := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (inside f member).1) (inside f member).2
      show 4 * f.1 * f.2 + 128 ≤ 4 * w * h + 128
      omega
    omega
  png frames w h inside small := by
    have most := together_le storedFrame ((4 * w + 1) * h * 101 / 100 + 256) frames fun f member => by
      have own := png_frame f.1 f.2
      have pixels : (4 * f.1 + 1) * f.2 ≤ (4 * w + 1) * h :=
        Nat.mul_le_mul (by have := (inside f member).1; omega) (inside f member).2
      omega
    omega

/- ---- The smaller file ---- -/

theorem replaces_iff (current offer : Nat) : replaces current offer = 1 ↔ 0 < offer ∧ offer < current := by
  show ordered [(1, offer), (offer + 1, current)] = 1 ↔ _
  simp [ordered_iff, Nat.lt_iff_add_one_le]

theorem choose_cases (current offer : Nat) :
    (choose current offer = offer ∧ 0 < offer ∧ offer < current) ∨
    (choose current offer = current ∧ ¬ (0 < offer ∧ offer < current)) := by
  simp only [choose, replaces_iff]
  split
  · exact .inl ⟨rfl, ‹_›⟩
  · exact .inr ⟨rfl, ‹_›⟩

theorem choose_most (current : Nat) (offers : List Nat) : offers.foldl choose current ≤ current := by
  induction offers generalizing current with
  | nil => exact Nat.le_refl _
  | cons offer rest ih =>
    refine Nat.le_trans (ih _) ?_
    have := choose_cases current offer
    omega

theorem least (original : Nat) (offers : List Nat) (one : Nat) (member : one ∈ original :: offers) (some : 0 < one) :
    offers.foldl choose original ≤ one := by
  induction offers generalizing original with
  | nil => simp_all
  | cons offer rest ih =>
    rw [List.foldl_cons]
    have next := choose_cases original offer
    have := choose_most (choose original offer) rest
    simp only [List.mem_cons] at member
    rcases member with rfl | rfl | later
    · omega
    · omega
    · exact ih _ (List.mem_cons_of_mem _ later)

theorem one_of_them (original : Nat) (offers : List Nat) : offers.foldl choose original ∈ original :: offers := by
  induction offers generalizing original with
  | nil => simp
  | cons offer rest ih =>
    rw [List.foldl_cons]
    rcases choose_cases original offer with ⟨same, _⟩ | ⟨same, _⟩ <;> rw [same]
    · exact List.mem_cons_of_mem _ (ih offer)
    · have := ih original
      simp only [List.mem_cons] at this ⊢
      exact this.elim .inl fun h => .inr (.inr h)

theorem smaller : Smaller where
  least := least
  one := one_of_them

/- ---- The dictionary ---- -/

/-- The phrase of an entry is in the output, where the entry says. -/
def Valid (output : Bytes) (e : Entry) : Prop :=
  ∃ left right : Bytes, output = left ++ e.phrase ++ right ∧ e.first = left.length ∧
    e.last + 1 = e.first + e.phrase.length

theorem lookup {output : Bytes} {e : Entry} (ok : Valid output e) :
    between output e.first e.last = e.phrase ∧ e.last < output.length := by
  obtain ⟨left, right, rfl, start, count⟩ := ok
  constructor
  · rw [between, count, Nat.add_sub_cancel_left, start, List.append_assoc]
    simp
  · simp only [List.length_append]
    omega

theorem valid {output : Bytes} {entries : List Entry} (steps : Decoding output entries) :
    ∀ e ∈ entries, Valid output e := by
  induction steps with
  | clear => simp
  | @insert past before _ _ _ next rest ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | old
    · exact ⟨past, rest, by simp [entry, List.append_assoc], rfl, by simp [entry, Nat.add_assoc]⟩
    · obtain ⟨left, right, same, a, b⟩ := ih e old
      exact ⟨left, right ++ next :: rest, by rw [same]; simp [List.append_assoc], a, b⟩
  | keep _ more ih =>
    intro e member
    obtain ⟨left, right, same, a, b⟩ := ih e member
    exact ⟨left, right ++ more, by rw [same]; simp [List.append_assoc], a, b⟩

theorem own (past rest : Bytes) (first : UInt8) :
    let output := past ++ first :: rest
    between (output ++ [first]) past.length output.length = (first :: rest) ++ [first] := by
  simp only [between]
  simp [List.append_assoc, Nat.add_assoc]
  exact List.take_of_length_le (by simp)

theorem dictionary : Dictionary where
  phrases _ _ steps e member := lookup (valid steps e member)
  own := own

end Kotsubu.Proofs
