import Memory

/- Proofs of the claims about weights, about the size of an animation, about the smaller file, and
   about the dictionary of a GIF file -/
namespace Kotsubu.Proofs
open Rules Claims Number

/- ---- Weights ---- -/

/-- Fewer than so many old samples fit between two places whose distance is times * num / den. -/
theorem between_places {num den unit times : Nat} {low high wrong first last : Int} (one : 0 < unit) (some : 0 < den)
    (distance : (high - low) * den = times * (num * unit)) (few : 2 * (wrong * den) < times * unit)
    (start : low - wrong ≤ unit * first) (stop : unit * last ≤ high + wrong) :
    last - first < times * ((num / den : Nat) + 1) := by
  have near : num + 1 ≤ den * (num / den + 1) := Nat.lt_mul_div_succ num some
  generalize num / den = whole at *
  have near : (num : Int) + 1 ≤ den * (whole + 1) := by exact_mod_cast near
  have den0 : (0 : Int) < den := by exact_mod_cast some
  have unit0 : (0 : Int) < unit := by exact_mod_cast one
  have inside : unit * (last - first) ≤ (high - low) + 2 * wrong := by rw [Int.mul_sub]; omega
  have inside := Int.mul_le_mul_of_nonneg_right inside (Int.le_of_lt den0)
  rw [Int.add_mul, distance, Int.mul_assoc 2] at inside
  have less : unit * (last - first) * den < times * unit * (num + 1) := by
    have : (times : Int) * unit * (num + 1) = times * (num * unit) + times * unit := by
      rw [Int.mul_add, Int.mul_one, Int.mul_assoc, Int.mul_comm (unit : Int) num]
    omega
  have more := Int.mul_le_mul_of_nonneg_left near (Int.mul_nonneg (Int.natCast_nonneg times) (Int.le_of_lt unit0))
  have less := Int.lt_of_lt_of_le less more
  have order : (times : Int) * unit * (den * (whole + 1)) = unit * den * (times * (whole + 1)) := by ac_rfl
  have same : (unit : Int) * (last - first) * den = unit * den * (last - first) := by ac_rfl
  rw [order, same] at less
  exact Int.lt_of_mul_lt_mul_left less (Int.le_of_lt (Int.mul_pos unit0 den0))

theorem area_window (i old new : Nat) (some : 0 < new) :
    ((i + 1) * old + new - 1) / new - i * old / new ≤ old / new + 2 := by
  have low := Nat.div_add_mod (i * old) new
  have lowRest := Nat.mod_lt (i * old) some
  have step := Nat.div_add_mod old new
  have stepRest := Nat.mod_lt old some
  have high : (i + 1) * old + new - 1 < new * (i * old / new + old / new + 3) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.one_mul]
    omega
  have less := Nat.div_lt_of_lt_mul high
  clear high step low lowRest stepRest
  generalize i * old / new = a at *
  generalize old / new = b at *
  generalize ((i + 1) * old + new - 1) / new = c at *
  omega

theorem weights : Weights where
  areas i old new some := area_window i old new some
  lanczos num den unit center radius wrong first last more one _ some size few start stop extra := by
    rw [Int.mul_assoc] at size
    have := between_places (num := num) (times := 6) one some (by rw [show center + radius - (center - radius) = 2 * radius by omega, Int.mul_assoc]; omega)
      (by omega) start stop
    show _ ≤ ((3 * (num / den) + 4 : Nat) : Int)
    generalize num / den = whole at *
    omega
  twos num den unit center radius step wrong first last more one _ some size next few start stop extra := by
    rw [Int.mul_assoc] at size
    have := between_places (num := num) (times := 7) one some
      (by rw [show center + step + radius - (center - radius) = 2 * radius + step by omega, Int.add_mul, Int.mul_assoc]; omega)
      (by omega) start stop
    show _ ≤ (((7 * (num / den) + 11) / 2 : Nat) : Int)
    generalize num / den = whole at *
    omega
  short unit center step wrong first last one _ less few start := by
    have unit0 : (0 : Int) < unit := by exact_mod_cast one
    refine ⟨fun stop => ?_, fun stop => ?_⟩
    · have : unit * (last - first) < unit * 7 := by rw [Int.mul_sub]; omega
      have := Int.lt_of_mul_lt_mul_left this (Int.le_of_lt unit0)
      show _ ≤ ((3 * 0 + 4 : Nat) : Int)
      omega
    · have : unit * (last - first) < unit * 8 := by rw [Int.mul_sub]; omega
      have := Int.lt_of_mul_lt_mul_left this (Int.le_of_lt unit0)
      show _ ≤ (((7 * 0 + 11) / 2 : Nat) : Int)
      omega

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
