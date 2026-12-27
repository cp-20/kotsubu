import Claims

/- Proofs of the claims about malloc() -/
namespace Kotsubu.Proofs
open Rules Claims Allocator

/- ---- Regions ---- -/

def isFree (r : Region) : Bool := match r.owner with
  | .free _ => true
  | _ => false

def isSystem (r : Region) : Bool := match r.owner with
  | .system => true
  | _ => false

/-- Whether the first region is the only one of emmalloc itself -/
def onlyFirst : List Region → Bool
  | [] => false
  | r :: rest => isSystem r && !rest.any isSystem

/-- How many bytes a block with the alignment 16 at this place would give to the region in
    front of it -/
def shift (address : Nat) : Nat := (16 - (address + 4) % 16) % 16

/-- What is always true for a region, where `free` tells whether the one in front of it is
    free, and the numbers and turns up to now are smaller than `next` and `clock` -/
def Own (next : Nat) (clock : Int) (free : Bool) (address : Nat) (r : Region) : Prop :=
  r.size % 4 = 0 ∧ 16 ≤ r.size ∧ match r.owner with
    | .system => r.size + shift (address + r.size) ≤ 28
    | .free turn => free = false ∧ turn < clock
    | .used block => block.number < next ∧ block.bytes + 8 ≤ r.size ∧
        r.size + shift (address + r.size) ≤ block.bytes + 40 ∧ (address + 4) % 8 = 0

def Sound (next : Nat) (clock : Int) : Bool → Nat → List Region → Prop
  | _, _, [] => True
  | free, address, r :: rest => Own next clock free address r ∧ Sound next clock (isFree r) (address + r.size) rest

/-- Whether the last one of these regions is free -/
def lastFree (free : Bool) : List Region → Bool
  | [] => free
  | r :: rest => lastFree (isFree r) rest

theorem total_append (a b : List Region) : total (a ++ b) = total a + total b := by
  induction a with
  | nil => simp [total]
  | cons r rest ih => simp only [List.cons_append, total, ih]; omega

theorem last_free_append (free : Bool) (a b : List Region) : lastFree free (a ++ b) = lastFree (lastFree free a) b := by
  induction a generalizing free with
  | nil => rfl
  | cons r rest ih => exact ih _

/-- The regions on both sides of a place only depend on each other in this way. -/
theorem sound_append (a b : List Region) : Sound next clock free address (a ++ b) ↔
    Sound next clock free address a ∧ Sound next clock (lastFree free a) (address + total a) b := by
  induction a generalizing free address with
  | nil => simp [Sound, lastFree, total]
  | cons r rest ih => simp only [List.cons_append, Sound, ih, lastFree, total, Nat.add_assoc, and_assoc]

theorem sound_later (h : Sound next clock free address l) (a : next ≤ next') (b : clock ≤ clock') :
    Sound next' clock' free address l := by
  induction l generalizing free address with
  | nil => trivial
  | cons r rest ih =>
    refine ⟨⟨h.1.1, h.1.2.1, ?_⟩, ih h.2⟩
    have own := h.1.2.2
    split <;> simp_all <;> omega

theorem sound_behind_used (h : Sound next clock free address l) : Sound next clock false address l := by
  cases l with
  | nil => trivial
  | cons r rest =>
    refine ⟨⟨h.1.1, h.1.2.1, ?_⟩, h.2⟩
    have own := h.1.2.2
    split <;> simp_all

/-- What counts for these regions. For a block whose number is below `limit`, that's its
    bytes, 40 more, and the free space in front of it, but not more than `most` of that. The
    regions of other blocks count as free. `run` is the free space so far. -/
def load (limit most : Nat) : Nat → List Region → Nat
  | _, [] => 0
  | run, r :: rest => match r.owner with
    | .system => min run most + 28 + load limit most 0 rest
    | .free _ => load limit most (run + r.size) rest
    | .used block =>
      if block.number < limit then min run most + (block.bytes + 40) + load limit most 0 rest
      else load limit most (run + r.size) rest

theorem load_run (more : Nat) (l : List Region) :
    load limit most run l ≤ load limit most (run + more) l ∧
    load limit most (run + more) l ≤ min more most + load limit most run l := by
  induction l generalizing run with
  | nil => simp [load]
  | cons r rest ih =>
    simp only [load]
    have := @ih (run + r.size)
    rw [Nat.add_right_comm] at this
    split
    · omega
    · exact this
    · split
      · omega
      · exact this

theorem load_longer (l : List Region) (h : run ≤ run') : load limit most run l ≤ load limit most run' l := by
  obtain ⟨more, rfl⟩ := Nat.exists_eq_add_of_le h
  exact (load_run more l).1

/-- A region as a block costs at least as much as free space. -/
theorem load_freed (more : Nat) (l : List Region) (h : size ≤ bytes + 40) :
    load limit most (run + size + more) l ≤ min run most + (bytes + 40) + load limit most more l := by
  have a := (@load_run limit most more (run + size) l).2
  rw [Nat.add_comm more] at a
  omega

theorem load_smaller (h : Sound next clock free address l) (less : limit ≤ limit') :
    load limit most run l ≤ load limit' most run l := by
  induction l generalizing free address run with
  | nil => exact Nat.le_refl _
  | cons r rest ih =>
    have own := h.1.2.2
    have later := fun run => @ih _ _ run h.2
    simp only [load]
    split
    · have := later 0
      omega
    · exact later _
    · rename_i block same
      simp only [same] at own
      split
      · have := later 0
        rw [ite_eq_left (by omega)]
        omega
      · split
        · have a := @load_freed r.size block.bytes limit most run 0 rest (by omega)
          have := later 0
          simp only [Nat.add_zero] at a
          omega
        · exact later _

/-- To compare two heaps, it's enough to look at the regions behind the first difference. -/
theorem load_append (a : List Region) (h : ∀ run, load limit most run b ≤ load limit most run c + more) :
    load limit most run (a ++ b) ≤ load limit most run (a ++ c) + more := by
  induction a generalizing run with
  | nil => exact h run
  | cons r rest ih =>
    simp only [List.cons_append, load]
    split
    · have := @ih 0
      omega
    · exact ih
    · split
      · have := @ih 0
        omega
      · exact ih

/- ---- Places ---- -/

theorem placed_append (a b : List Region) :
    placed address (a ++ b) = placed address a ++ placed (address + total a) b := by
  induction a generalizing address with
  | nil => simp [placed, total]
  | cons r rest ih => simp only [List.cons_append, placed, total, ih, Nat.add_assoc]

theorem split_at (h : (target, r) ∈ placed address l) : ∃ a b, l = a ++ r :: b ∧ address + total a = target := by
  induction l generalizing address with
  | nil => simp [placed] at h
  | cons s rest ih =>
    simp only [placed, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨[], rest, rfl, by simp [total]⟩
    · obtain ⟨a, b, rfl, same⟩ := ih h
      exact ⟨s :: a, b, rfl, by simp only [total]; omega⟩

theorem sound_total (h : Sound next clock free address l) : total l % 4 = 0 := by
  induction l generalizing free address with
  | nil => rfl
  | cons r rest ih =>
    have := ih h.2
    have := h.1.1
    simp only [total]
    omega

/- ---- A new block ---- -/

/-- The alignments that the code asks for -/
def Known (align : Nat) : Prop := align = 8 ∨ align = 16

theorem payload_facts (bytes : Nat) : payload bytes % 4 = 0 ∧ 8 ≤ payload bytes ∧ bytes ≤ payload bytes ∧
    payload bytes ≤ bytes + 8 := by
  simp only [payload, roundUp]
  split <;> omega

theorem start_facts (known : Known align) (four : address % 4 = 0) :
    address + 4 ≤ start align address ∧ start align address ≤ address + align ∧ start align address % 8 = 0 ∧
    start align address - 4 - address + shift (address + (start align address - 4 - address)) = shift address := by
  rcases known with rfl | rfl <;> simp only [start, roundUp, shift] <;> omega

/-- The two regions that `put` changes, and what they become -/
def changed (align room : Nat) (block : Block) (turn : Int) (target : Nat) (before found : Region) : List Region :=
  let skipped := start align target - 4 - target
  let size := found.size - skipped
  ⟨before.size + skipped, before.owner⟩ ::
    if room + 24 ≤ size then [⟨room + 8, .used block⟩, ⟨size - (room + 8), .free turn⟩]
    else [⟨size, .used block⟩]

theorem put_at (a : List Region) (positive : 0 < before.size) (same : address + total a + before.size = target) :
    put align room block turn target address (a ++ before :: found :: b) =
      a ++ (changed align room block turn target before found ++ b) := by
  induction a generalizing address with
  | nil =>
    simp only [total, Nat.add_zero] at same
    simp only [List.nil_append, put, same, ite_true, changed]
    split <;> rfl
  | cons x rest ih =>
    simp only [total] at same
    have other : ¬ address + x.size = target := by omega
    have later := ih (address := address + x.size) (by omega)
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, put, other, ite_false] at *
      rw [later]
    | cons y rest =>
      simp only [List.cons_append, put, other, ite_false] at *
      rw [later]

/-- What a new block does to the regions, whose places the numbers `next` and up are free -/
theorem changed_facts (known : Known align) (four : first % 4 = 0)
    (sound : Sound next clock false first (a ++ before :: found :: b)) (free : found.owner = .free turn)
    (same : first + total a + before.size = target) (fit : fits align (payload bytes) target found.size = true) :
    let l := a ++ (changed align (payload bytes) ⟨next, bytes⟩ clock target before found ++ b)
    Sound (next + 1) (clock + 1) false first l ∧ total l = total (a ++ before :: found :: b) ∧
    (∀ limit most run, load limit most run l ≤
      load limit most run (a ++ before :: found :: b) + if next < limit then bytes + 40 else 0) ∧
    (∃ part, (start align target - 4, part) ∈ placed first l ∧ part.block = some ⟨next, bytes⟩) := by
  have ⟨sa, sb, sf, rest⟩ := (sound_append _ _).mp sound
  have ta := sound_total sa
  rcases before with ⟨size, owner⟩
  rcases found with ⟨room, _⟩
  cases free
  have ⟨before4, before16, own⟩ := sb
  have ⟨found4, found16, notFree, late⟩ := sf
  simp only [fits, decide_eq_true_eq] at fit
  simp only at same found4 found16 notFree late before4 before16 own rest
  have target4 : target % 4 = 0 := by omega
  have ⟨from4, to, eight, moved⟩ := start_facts known target4
  have ⟨p4, p8, enough, tight⟩ := payload_facts bytes
  have start4 : start align target % 4 = 0 := by omega
  generalize starts : start align target = begin at *
  generalize payload bytes = need at *
  have small : ∀ e, e % 4 = 0 → shift e ≤ 12 := fun e _ => by simp only [shift]; omega
  -- The region in front, which gets the bytes that the alignment leaves out
  have front : Own (next + 1) (clock + 1) (lastFree false a) (first + total a) ⟨size + (begin - 4 - target), owner⟩ := by
    refine ⟨by simp only; omega, by simp only; omega, ?_⟩
    have place : first + total a + (size + (begin - 4 - target)) = target + (begin - 4 - target) := by omega
    cases owner with
    | system => simp only [place] at *; rw [same] at own; omega
    | free _ => simp [isFree] at notFree
    | used block => simp only [place] at *; rw [same] at own; omega
  have front_used : isFree ⟨size + (begin - 4 - target), owner⟩ = false := by
    cases owner <;> simp_all [isFree]
  have behind := sound_later (sound_behind_used rest) (Nat.le_add_right next 1) (by omega : clock ≤ clock + 1)
  have later := sound_later sa (Nat.le_add_right next 1) (by omega : clock ≤ clock + 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (sound_append _ _).mpr ⟨later, ?_⟩
    simp only [changed, starts]
    split
    · rename_i split
      refine ⟨front, ?_, ?_, ?_⟩
      · refine ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega, ?_, by simp only; omega⟩
        have := small (first + total a + (size + (begin - 4 - target)) + (need + 8)) (by omega)
        simp only
        omega
      · exact ⟨by simp only; omega, by simp only; omega, rfl, by omega⟩
      · have place : first + total a + (size + (begin - 4 - target)) + (need + 8) +
            (room - (begin - 4 - target) - (need + 8)) = first + total a + size + room := by omega
        simp only [place]
        exact sound_later rest (Nat.le_add_right next 1) (by omega)
    · rename_i whole
      refine ⟨front, ?_, ?_⟩
      · refine ⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega, ?_, by simp only; omega⟩
        have := small (first + total a + (size + (begin - 4 - target)) + (room - (begin - 4 - target))) (by omega)
        simp only
        omega
      · have place : first + total a + (size + (begin - 4 - target)) + (room - (begin - 4 - target)) =
            first + total a + size + room := by omega
        simp only [place]
        exact behind
  · simp only [changed, starts, total_append]
    split <;> simp only [total] <;> omega
  · intro limit most run
    refine load_append a fun run => ?_
    have own_limit : ∀ block, owner = .used block → block.number < next := fun block h => by
      subst h; exact own.1
    simp only [changed, starts]
    have x := fun (i j : Nat) (h : i ≤ j) => load_longer (limit := limit) (most := most) b h
    by_cases new : next < limit
    · simp only [new, ite_true]
      have y := x (room - (begin - 4 - target) - (need + 8)) room (by omega)
      have z := x 0 room (by omega)
      cases owner with
      | system => split <;> simp only [List.cons_append, List.nil_append, load, new, ite_true] <;> simp <;> omega
      | free _ => simp [isFree] at notFree
      | used block =>
        have old : block.number < limit := by have := own_limit block rfl; omega
        split <;> simp only [List.cons_append, List.nil_append, load, new, old, ite_true] <;> simp <;> omega
    · simp only [new, ite_false]
      cases owner with
      | system =>
        have y := x (0 + (need + 8) + (room - (begin - 4 - target) - (need + 8))) (0 + room)
        have z := x (0 + (room - (begin - 4 - target))) (0 + room) (by omega)
        split <;> simp only [List.cons_append, List.nil_append, load, new, ite_false] <;> omega
      | free _ => simp [isFree] at notFree
      | used block =>
        have y := x (0 + (need + 8) + (room - (begin - 4 - target) - (need + 8))) (0 + room)
        have z := x (0 + (room - (begin - 4 - target))) (0 + room) (by omega)
        have y' := x (run + (size + (begin - 4 - target)) + (need + 8) + (room - (begin - 4 - target) - (need + 8)))
          (run + size + room)
        have z' := x (run + (size + (begin - 4 - target)) + (room - (begin - 4 - target))) (run + size + room) (by omega)
        by_cases old : block.number < limit
        · split <;> simp only [List.cons_append, List.nil_append, load, new, old, ite_true, ite_false] <;> omega
        · split <;> simp only [List.cons_append, List.nil_append, load, new, old, ite_false] <;> omega
  · have place : begin - 4 = first + total a + (size + (begin - 4 - target)) := by omega
    simp only [changed, starts, placed_append]
    split
    · exact ⟨⟨need + 8, .used ⟨next, bytes⟩⟩, by simp [placed, ← place], rfl⟩
    · exact ⟨⟨room - (begin - 4 - target), .used ⟨next, bytes⟩⟩, by simp [placed, ← place], rfl⟩

theorem blocks_changed (found : Region) (h : x ∈ (changed align room block turn target before found).filterMap Region.block) :
    x ∈ [before].filterMap Region.block ∨ x = block := by
  simp only [changed] at h
  split at h <;> (cases before with | mk size owner => cases owner <;> simp_all [Region.block])

/- ---- Free regions ---- -/

/-- Like `Sound`, but free regions can follow each other -/
def Loose (next : Nat) (clock : Int) : Nat → List Region → Prop
  | _, [] => True
  | address, r :: rest => Own next clock false address r ∧ Loose next clock (address + r.size) rest

theorem own_loose (h : Own next clock free address r) : Own next clock false address r := by
  refine ⟨h.1, h.2.1, ?_⟩
  have own := h.2.2
  split <;> simp_all

theorem sound_loose (h : Sound next clock free address l) : Loose next clock address l := by
  induction l generalizing free address with
  | nil => trivial
  | cons r rest ih => exact ⟨own_loose h.1, ih h.2⟩

theorem loose_append (a b : List Region) : Loose next clock address (a ++ b) ↔
    Loose next clock address a ∧ Loose next clock (address + total a) b := by
  induction a generalizing address with
  | nil => simp [Loose, total]
  | cons r rest ih => simp only [List.cons_append, Loose, ih, total, Nat.add_assoc, and_assoc]

def headFree : List Region → Bool
  | [] => false
  | r :: _ => isFree r

theorem sound_behind (h : Sound next clock false address l) (used : headFree l = false) :
    Sound next clock free address l := by
  cases l with
  | nil => trivial
  | cons r rest =>
    refine ⟨⟨h.1.1, h.1.2.1, ?_⟩, h.2⟩
    have own := h.1.2.2
    split <;> simp_all [headFree, isFree]

theorem join_facts (l : List Region) : ∀ address, Loose next clock address l →
    Sound next clock false address (join l) ∧ headFree (join l) = headFree l ∧ total (join l) = total l ∧
    (join l).filterMap Region.block = l.filterMap Region.block ∧
    ∀ limit most run, load limit most run (join l) = load limit most run l := by
  fun_induction join l with
  | case1 a s b t rest ih =>
    intro address loose
    have ⟨x, y, more⟩ := loose
    have ⟨x4, x16, _, xt⟩ := x
    have ⟨y4, y16, _, yt⟩ := y
    simp only at x4 x16 xt y4 y16 yt more
    have := ih address ⟨⟨by simp only; omega, by simp only; omega, rfl, by omega⟩, by
      simp only [← Nat.add_assoc]; exact more⟩
    refine ⟨this.1, this.2.1, ?_, ?_, fun limit most run => ?_⟩
    · rw [this.2.2.1]; simp only [total]; omega
    · rw [this.2.2.2.1]; simp only [List.filterMap_cons, Region.block]
    · rw [this.2.2.2.2]; simp only [load, Nat.add_assoc]
  | case2 r rest other ih =>
    intro address loose
    have ⟨sound, head, sum, blocks, loads⟩ := ih _ loose.2
    refine ⟨⟨loose.1, ?_⟩, rfl, by simp only [total, sum], by simp only [List.filterMap_cons, blocks], ?_⟩
    · cases free : isFree r with
      | false => exact sound
      | true =>
        refine sound_behind sound (head.trans ?_)
        rcases r with ⟨a, _ | s | _⟩ <;> simp [isFree] at free
        rcases rest with _ | ⟨⟨b, _ | t | _⟩, rest⟩ <;> first | rfl | exact (other _ _ _ _ _ rfl rfl).elim
    · intro limit most run
      simp only [load, loads]
  | case3 => intro address _; exact ⟨trivial, rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem release_cases (l : List Region) (address : Nat) : release target turn address l = l ∨
    ∃ a r b, l = a ++ r :: b ∧ r.block.isSome ∧ address + total a + 4 = target ∧
      release target turn address l = a ++ ⟨r.size, .free turn⟩ :: b := by
  induction l generalizing address with
  | nil => exact .inl rfl
  | cons r rest ih =>
    simp only [release]
    split
    · rename_i has
      simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at has
      exact .inr ⟨[], r, rest, rfl, has.2, by simp only [total]; omega, rfl⟩
    · rcases ih (address + r.size) with same | ⟨a, s, b, rfl, block, place, rfl'⟩
      · exact .inl (by rw [same])
      · exact .inr ⟨r :: a, s, b, rfl, block, by simp only [total]; omega, by rw [rfl']; rfl⟩

/-- What free() does to the regions -/
theorem freed_facts (sound : Sound next clock false first l) :
    let l' := join (release target clock first l)
    Sound next (clock + 1) false first l' ∧ headFree l' = headFree (release target clock first l) ∧ total l' = total l ∧
    (∀ limit most run, load limit most run l' ≤ load limit most run l) ∧
    ∀ x ∈ l'.filterMap Region.block, x ∈ l.filterMap Region.block := by
  have now := sound_later sound (Nat.le_refl next) (by omega : clock ≤ clock + 1)
  rcases release_cases (turn := clock) (target := target) l first with same | ⟨a, r, b, rfl, block, _, same⟩
  · have ⟨x, y, z, w, v⟩ := join_facts l first (sound_loose now)
    simp only [same]
    exact ⟨x, y, z, fun _ _ _ => Nat.le_of_eq (v ..), fun _ h => w ▸ h⟩
  · have ⟨x, y, z⟩ := (loose_append _ _).mp (sound_loose now)
    have ⟨r4, r16, own⟩ := y
    have ⟨x, y, z, w, v⟩ := join_facts (next := next) (clock := clock + 1) (a ++ ⟨r.size, .free clock⟩ :: b) first
      ((loose_append _ _).mpr ⟨x, ⟨r4, r16, rfl, by omega⟩, z⟩)
    simp only [same]
    refine ⟨x, y, by rw [z]; simp only [total_append, total], fun limit most run => ?_, fun t h => ?_⟩
    · rw [v]
      refine load_append (more := 0) a fun run => ?_
      rcases r with ⟨size, _ | _ | held⟩ <;> simp [Region.block] at block
      simp only at own
      have freed := load_freed (limit := limit) (most := most) (run := run) (size := size) (bytes := held.bytes) 0 b
        (by omega)
      simp only [load]
      split <;> simp only [Nat.add_zero] at * <;> omega
    · rw [w] at h
      simp only [List.filterMap_append, List.filterMap_cons, Region.block, List.mem_append] at *
      rcases h with h | h
      · exact .inl h
      · right
        split
        · exact h
        · exact List.mem_cons_of_mem _ h

theorem release_system (l : List Region) (address : Nat) :
    (release target turn address l).any isSystem = l.any isSystem ∧
    onlyFirst (release target turn address l) = onlyFirst l := by
  induction l generalizing address with
  | nil => exact ⟨rfl, rfl⟩
  | cons r rest ih =>
    simp only [release]
    split
    · rename_i has
      rcases r with ⟨size, _ | t | held⟩ <;> simp [Region.has, Region.block] at has
      simp only [List.any_cons, onlyFirst, isSystem, and_self]
    · have ⟨same, _⟩ := ih (address + r.size)
      simp only [List.any_cons, onlyFirst, same, and_self]

theorem join_system (l : List Region) :
    (join l).any isSystem = l.any isSystem ∧ onlyFirst (join l) = onlyFirst l := by
  fun_induction join l with
  | case1 a s b t rest ih =>
    simp only [List.any_cons, onlyFirst, isSystem, Bool.false_or, Bool.false_and] at *
    exact ih
  | case2 r rest other ih => simp only [List.any_cons, onlyFirst, ih.1, and_self]
  | case3 => exact ⟨rfl, rfl⟩

theorem release_keeps (l : List Region) (address : Nat) (h : (place, r) ∈ placed address l) (other : place + 4 ≠ target) :
    (place, r) ∈ placed address (release target turn address l) := by
  induction l generalizing address with
  | nil => exact h
  | cons s rest ih =>
    simp only [placed, List.mem_cons] at h
    simp only [release]
    split
    · rename_i has
      simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at has
      rcases h with h | h
      · injection h with same _; omega
      · exact List.mem_cons_of_mem _ h
    · rcases h with h | h
      · rw [h]; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih _ h)

theorem join_keeps (l : List Region) : ∀ address, (place, r) ∈ placed address l → r.block.isSome →
    (place, r) ∈ placed address (join l) := by
  fun_induction join l with
  | case1 a s b t rest ih =>
    intro address h some
    refine ih address ?_ some
    simp only [placed, List.mem_cons] at h ⊢
    rcases h with h | h | h
    · injection h with _ h; subst h; simp [Region.block] at some
    · injection h with _ h; subst h; simp [Region.block] at some
    · right; rwa [← Nat.add_assoc]
  | case2 s rest other ih =>
    intro address h some
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih _ h some)
  | case3 => intro _ h _; exact h

/- ---- Heaps ---- -/

/-- What is true for every heap -/
structure Fine (h : Heap) : Prop where
  four : h.first % 4 = 0
  limit : h.limit = memory
  inside : h.finish ≤ memory
  sound : Sound h.next h.clock false h.first h.regions
  system : onlyFirst h.regions = true

theorem sound_placed (sound : Sound next clock free address l) (four : address % 4 = 0) (h : (place, r) ∈ placed address l) :
    place % 4 = 0 ∧ ∃ free, Own next clock free place r := by
  obtain ⟨a, b, rfl, rfl⟩ := split_at h
  have ⟨x, y⟩ := (sound_append _ _).mp sound
  have := sound_total x
  exact ⟨by omega, _, y.1⟩

theorem size_le_total {l : List Region} (h : r ∈ l) : r.size ≤ total l := by
  induction l with
  | nil => cases h
  | cons s rest ih =>
    simp only [total]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- The same blocks at the same places, and nothing else that counts. There can be more
    free space. -/
structure Same (h h' : Heap) : Prop where
  first : h'.first = h.first
  next : h'.next = h.next
  fine : Fine h'
  blocks : h'.blocks = h.blocks
  loads : ∀ limit most run, load limit most run h'.regions = load limit most run h.regions
  places : ∀ place r, (place, r) ∈ placed h.first h.regions → r.block.isSome → (place, r) ∈ placed h'.first h'.regions

theorem Same.trans (a : Same h h') (b : Same h' h'') : Same h h'' :=
  ⟨b.first.trans a.first, b.next.trans a.next, b.fine, b.blocks.trans a.blocks,
    fun l m r => (b.loads l m r).trans (a.loads l m r), fun p r i s => b.places p r (a.places p r i s) s⟩

/- ---- The search ---- -/

/-- What doesn't change when a free region goes to the end of its list -/
def key (g : Gap) : Nat × Nat × Bool := (g.address, g.list, g.fits)

theorem moved_facts (l : List Region) : ∀ address, total (moveBack moved turn address l) = total l ∧
    (moveBack moved turn address l).filterMap Region.block = l.filterMap Region.block ∧
    ((moveBack moved turn address l).any isSystem = l.any isSystem ∧
      onlyFirst (moveBack moved turn address l) = onlyFirst l) ∧
    (∀ limit most run, load limit most run (moveBack moved turn address l) = load limit most run l) ∧
    (∀ place r, (place, r) ∈ placed address l → r.block.isSome → (place, r) ∈ placed address (moveBack moved turn address l)) ∧
    ∀ align room, (gaps align room address (moveBack moved turn address l)).map key = (gaps align room address l).map key := by
  induction l with
  | nil => intro _; exact ⟨rfl, rfl, ⟨rfl, rfl⟩, fun _ _ _ => rfl, fun _ _ h _ => h, fun _ _ => rfl⟩
  | cons r rest ih =>
    intro address
    have ⟨a, b, ⟨c, _⟩, d, e, f⟩ := ih (address + r.size)
    have shape : ∃ owner, moveBack moved turn address (r :: rest) =
        ⟨r.size, owner⟩ :: moveBack moved turn (address + r.size) rest ∧
        (owner = r.owner ∨ ∃ s t, owner = .free s ∧ r.owner = .free t) := by
      rcases r with ⟨size, _ | t | held⟩
      · exact ⟨_, rfl, .inl rfl⟩
      · by_cases here : address ∈ moved
        · exact ⟨.free turn, by simp only [moveBack, here, ite_true], .inr ⟨_, _, rfl, rfl⟩⟩
        · exact ⟨.free t, by simp only [moveBack, here, ite_false], .inl rfl⟩
      · exact ⟨_, rfl, .inl rfl⟩
    obtain ⟨owner, same, kind⟩ := shape
    rw [same]
    rcases r with ⟨size, old⟩
    simp only at kind a b c d e f ⊢
    rcases kind with rfl | ⟨s, t, rfl, rfl⟩
    · refine ⟨by simp only [total, a], by simp only [List.filterMap_cons, b],
        ⟨by simp only [List.any_cons, c], by simp only [onlyFirst, c]⟩,
        fun limit most run => by simp only [load, d], fun place r h some => ?_, fun align room => ?_⟩
      · rcases List.mem_cons.mp h with h | h
        · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (e _ _ h some)
      · cases owner <;> simp only [gaps, List.map_cons, f]
    · refine ⟨by simp only [total, a], by simp only [List.filterMap_cons, Region.block, b],
        ⟨by simp only [List.any_cons, isSystem, c], by simp only [onlyFirst, isSystem, c]⟩,
        fun limit most run => by simp only [load, d], fun place r h some => ?_,
        fun align room => by simp only [gaps, List.map_cons, key, f]⟩
      rcases List.mem_cons.mp h with h | h
      · injection h with _ h; subst h; simp [Region.block] at some
      · exact List.mem_cons_of_mem _ (e _ _ h some)

theorem moved_sound (h : Sound next clock free address l) (less : turn < clock') (le : clock ≤ clock') :
    Sound next clock' free address (moveBack moved turn address l) := by
  induction l generalizing free address with
  | nil => trivial
  | cons r rest ih =>
    have ⟨⟨a, b, own⟩, others⟩ := h
    have later := ih others
    rcases r with ⟨size, _ | t | held⟩
    · exact ⟨⟨a, b, own⟩, later⟩
    · by_cases here : address ∈ moved
      · simp only [moveBack, here, ite_true]
        exact ⟨⟨a, b, own.1, less⟩, later⟩
      · simp only [moveBack, here, ite_false]
        exact ⟨⟨a, b, own.1, Int.lt_of_lt_of_le own.2 le⟩, later⟩
    · exact ⟨⟨a, b, own⟩, later⟩

theorem mem_gaps : g ∈ gaps align room address l ↔
    ∃ place size turn, (place, ⟨size, .free turn⟩) ∈ placed address l ∧
      g = ⟨place, listOf (size - 8), turn, fits align room place size⟩ := by
  induction l generalizing address with
  | nil => simp [gaps, placed]
  | cons r rest ih =>
    rcases r with ⟨size, _ | t | held⟩ <;>
      simp only [gaps, placed, List.mem_cons, ih, Prod.mk.injEq, Region.mk.injEq, reduceCtorEq, and_false, false_or,
        Owner.free.injEq]
    constructor
    · rintro (rfl | ⟨p, s, u, h, rfl⟩)
      · exact ⟨_, _, _, .inl ⟨rfl, rfl, rfl⟩, rfl⟩
      · exact ⟨_, _, _, .inr h, rfl⟩
    · rintro ⟨p, s, u, ⟨rfl, rfl, rfl⟩ | h, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨_, _, _, h, rfl⟩

/-- The order of the lists -/
def Before (a b : Gap) : Prop := a.list < b.list ∨ a.list = b.list ∧ b.turn ≤ a.turn

theorem lists_sorted (h : Heap) (align room : Nat) : (h.lists align room).Pairwise Before := by
  have := List.pairwise_mergeSort (le := fun a b : Gap => a.list < b.list || (a.list == b.list && b.turn ≤ a.turn))
    (by intro a b c; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega)
    (by intro a b; simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega)
    (gaps align room h.first h.regions)
  refine List.Pairwise.imp ?_ this
  intro a b h
  simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Before] using h

theorem mem_lists {h : Heap} : g ∈ h.lists align room ↔ g ∈ gaps align room h.first h.regions := by
  simp only [Heap.lists, List.mem_mergeSort]

theorem heads_subset (l : List Gap) : ∀ x ∈ heads l, x ∈ l := by
  fun_induction heads l with
  | case1 a b rest same ih =>
    intro x h
    rcases List.mem_cons.mp (ih x h) with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  | case2 a b rest other ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih x h)
  | case3 => intro x h; exact h

theorem heads_cover (l : List Gap) : ∀ x ∈ l, ∃ y ∈ heads l, y.list = x.list := by
  fun_induction heads l with
  | case1 a b rest same ih =>
    intro x h
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact ih _ (List.mem_cons_self ..)
    · have ⟨y, m, e⟩ := ih a (List.mem_cons_self ..)
      exact ⟨y, m, e.trans same⟩
    · exact ih x (List.mem_cons_of_mem _ h)
  | case2 a b rest other ih =>
    intro x h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨x, List.mem_cons_self .., rfl⟩
    · have ⟨y, m, e⟩ := ih x h
      exact ⟨y, List.mem_cons_of_mem _ m, e⟩
  | case3 => intro x h; exact ⟨x, h, rfl⟩

/-- The newest region of a list is its first one. -/
theorem heads_first (l : List Gap) : l.Pairwise Before → ∀ x ∈ l,
    (∀ y ∈ l, y.list = x.list → y = x ∨ y.turn < x.turn) → x ∈ heads l := by
  fun_induction heads l with
  | case1 a b rest same ih =>
    intro sorted x h first
    have ⟨from_a, sorted⟩ := List.pairwise_cons.mp sorted
    have ⟨_, others⟩ := List.pairwise_cons.mp sorted
    refine ih (List.pairwise_cons.mpr ⟨fun y m => from_a y (List.mem_cons_of_mem _ m), others⟩) x ?_ fun y m => first y ?_
    · simp only [List.mem_cons] at h ⊢
      rcases h with rfl | rfl | h
      · exact .inl rfl
      · have order := from_a x (List.mem_cons_self ..)
        rcases first a (List.mem_cons_self ..) same with e | less
        · exact .inl e.symm
        · simp only [Before] at order; omega
      · exact .inr h
    · rcases List.mem_cons.mp m with rfl | m
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
  | case2 a b rest other ih =>
    intro sorted x h first
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _
        (ih (List.pairwise_cons.mp sorted).2 x h fun y m => first y (List.mem_cons_of_mem _ m))
  | case3 => intro _ x h _; exact h

theorem last_list_subset (h : g ∈ lastList all) : g ∈ all := by
  simp only [lastList] at h
  split at h
  · exact (List.mem_filter.mp h).1
  · cases h

/-- A free region at this address where the block fits in -/
def Place (h : Heap) (align room target : Nat) : Prop :=
  ∃ size turn, (target, ⟨size, .free turn⟩) ∈ placed h.first h.regions ∧ fits align room target size = true

theorem place_of (h : Heap) (m : g ∈ gaps align room h.first h.regions) (f : g.fits = true) :
    Place h align room g.address := by
  obtain ⟨place, size, turn, inside, rfl⟩ := mem_gaps.mp m
  exact ⟨size, turn, inside, f⟩

/-- The free regions that the search tries first -/
def tried (h : Heap) (align room : Nat) : List Gap := heads ((h.lists align room).filter (listOf room ≤ ·.list))

/-- The heap after a search -/
def searched (h : Heap) (align room : Nat) : Heap :=
  { h with
    regions := moveBack (((tried h align room).takeWhile (!·.fits)).map (·.address)) (-h.clock) h.first h.regions
    clock := h.clock + 1 }

theorem search_is (h : Heap) : h.search align room =
    match (tried h align room).find? (·.fits) with
    | some gap => (some gap.address, searched h align room)
    | none =>
      let last := lastList ((searched h align room).lists align room)
      ((if last.any (30 ≤ ·.list) then (last.take 99).find? (·.fits) else none).map (·.address),
        searched h align room) := rfl

theorem searched_keys (h : Heap) (align room : Nat) :
    (gaps align room (searched h align room).first (searched h align room).regions).map key =
      (gaps align room h.first h.regions).map key :=
  (moved_facts h.regions h.first).2.2.2.2.2 align room

theorem searched_same (fine : Fine h) (align room : Nat) :
    Same h (searched h align room) ∧ (searched h align room).finish = h.finish := by
  have ⟨sum, blocks, ⟨_, system⟩, loads, places, _⟩ :=
    moved_facts (moved := ((tried h align room).takeWhile (!·.fits)).map (·.address)) (turn := -h.clock) h.regions h.first
  have finish : (searched h align room).finish = h.finish := by simp only [Heap.finish, searched, sum]
  refine ⟨⟨rfl, rfl, ⟨fine.four, fine.limit, by rw [finish]; exact fine.inside, ?_, ?_⟩, blocks, loads, places⟩, finish⟩
  · exact moved_sound fine.sound (by simp only [searched]; omega) (by simp only [searched]; omega)
  · simp only [searched, system]; exact fine.system

theorem search_facts (h : Heap) (align room : Nat) : ∃ answer, h.search align room = (answer, searched h align room) ∧
    (∀ target, answer = some target → Place (searched h align room) align room target) ∧
    (answer = none → ∀ g ∈ tried h align room, g.fits = false) := by
  rw [search_is]
  split
  · rename_i gap found
    refine ⟨_, rfl, fun target same => ?_, fun h => nomatch h⟩
    cases same
    have inside := (List.mem_filter.mp (heads_subset _ _ (List.mem_of_find?_eq_some found))).1
    have fit : gap.fits = true := List.find?_some found
    have := List.mem_map_of_mem (f := key) (mem_lists.mp inside)
    rw [← searched_keys] at this
    obtain ⟨g, place, same⟩ := List.mem_map.mp this
    simp only [key, Prod.mk.injEq] at same
    have := place_of (searched h align room) place (same.2.2.trans fit)
    rwa [same.1] at this
  · rename_i found
    refine ⟨_, rfl, fun target same => ?_, fun _ g m => ?_⟩
    · obtain ⟨g, found, rfl⟩ := Option.map_eq_some_iff.mp same
      split at found
      · have inside := List.mem_of_mem_take (List.mem_of_find?_eq_some found)
        exact place_of _ (mem_lists.mp (last_list_subset inside)) (List.find?_some found)
      · cases found
    · have := List.find?_eq_none.mp found g m
      simpa using this

/- ---- When the search fails ---- -/

theorem list_mono (h : a ≤ b) : listOf a ≤ listOf b := by
  have : leasts.countP (· ≤ a) ≤ leasts.countP (· ≤ b) :=
    List.countP_mono_left fun x _ h' => by simp only [decide_eq_true_eq] at *; omega
  simp only [listOf]
  omega

theorem start_le (known : Known align) (address : Nat) : start align address ≤ address + 4 + align - 1 := by
  rcases known with rfl | rfl <;> simp only [start, roundUp] <;> omega

/-- If a block has no place, all free regions are too small for it. -/
theorem none_fits (fine : Fine h) (known : Known align) (room4 : room % 4 = 0) (missed : ∀ g ∈ tried h align room, g.fits = false)
    (last : (searched h align room).searchLast align room = none) :
    ∀ place size turn, (place, ⟨size, .free turn⟩) ∈ placed h.first (searched h align room).regions → size ≤ room + align := by
  intro place size turn inside
  have sound := (searched_same fine align room).1.fine
  have ⟨place4, _, size4, size16, _⟩ := sound_placed sound.sound sound.four inside
  simp only at size4 size16
  refine Nat.le_of_not_lt fun large => ?_
  have align4 : align % 4 = 0 := by rcases known with rfl | rfl <;> rfl
  have few : 8 ≤ align := by rcases known with rfl | rfl <;> decide
  have fit : ∀ p s, p % 4 = 0 → room + align + 4 ≤ s → fits align room p s = true := fun p s p4 h => by
    have := (start_facts known p4).2.1
    simp only [fits, decide_eq_true_eq]
    omega
  have g_in := (mem_gaps (align := align) (room := room)).mpr ⟨place, size, turn, inside, rfl⟩
  have g_in : _ ∈ (searched h align room).lists align room := mem_lists.mpr g_in
  have sorted := lists_sorted (searched h align room) align room
  -- The last list
  simp only [Heap.searchLast, Option.map_eq_none_iff, List.find?_eq_none, Bool.not_eq_true] at last
  simp only [lastList] at last
  split at last
  · rename_i l found
    obtain ⟨before, same⟩ := List.getLast?_eq_some_iff.mp found
    have l_in : l ∈ (searched h align room).lists align room := by rw [same]; exact List.mem_append_right _ (List.mem_cons_self ..)
    have list_ne : listOf (size - 8) ≠ l.list := fun e => by
      have := last _ (List.mem_filter.mpr ⟨g_in, by simp only [e, decide_true]⟩)
      simp only [fit place size place4 (by omega)] at this
      cases this
    have less : listOf (size - 8) < l.list := by
      rw [same] at sorted g_in
      have order := (List.pairwise_append.mp sorted).2.2
      rcases List.mem_append.mp g_in with m | m
      · have := order _ m l (List.mem_cons_self ..)
        simp only [Before] at this
        omega
      · rcases List.mem_cons.mp m with m | m
        · exact absurd (congrArg Gap.list m) list_ne
        · cases m
    have := list_mono (a := room) (b := size - 8) (by omega)
    -- The first region of that list was tried.
    have k := List.mem_map_of_mem (f := key) (mem_lists.mp l_in)
    rw [searched_keys] at k
    obtain ⟨l', m, e⟩ := List.mem_map.mp k
    simp only [key, Prod.mk.injEq] at e
    have ⟨y, y_in, y_list⟩ := heads_cover ((h.lists align room).filter (listOf room ≤ ·.list)) l'
      (List.mem_filter.mpr ⟨mem_lists.mpr m, by simp only [decide_eq_true_eq]; omega⟩)
    have y_miss := missed y y_in
    obtain ⟨p, s, t, at_, rfl⟩ := mem_gaps.mp (mem_lists.mp (List.mem_filter.mp (heads_subset _ _ y_in)).1)
    have ⟨p4, _, s4, _, _⟩ := sound_placed fine.sound fine.four at_
    simp only at y_miss y_list s4
    have : size - 8 < s - 8 := Nat.lt_of_not_le fun le => by have := list_mono le; omega
    rw [fit p s p4 (by omega)] at y_miss
    cases y_miss
  · rename_i found
    rw [List.getLast?_eq_none_iff] at found
    rw [found] at g_in
    cases g_in

/- ---- When the heap grows ---- -/

theorem last_split : ∀ l : List Region, l = [] ∨ ∃ a r, l = a ++ [r]
  | [] => .inl rfl
  | x :: rest => .inr (match last_split rest with
    | .inl h => ⟨[], x, by rw [h]; rfl⟩
    | .inr ⟨a, r, h⟩ => ⟨x :: a, r, by rw [h]; rfl⟩)

/-- The free space behind the last region that isn't free -/
def tail : Nat → List Region → Nat
  | run, [] => run
  | run, r :: rest => match r.owner with
    | .free _ => tail (run + r.size) rest
    | _ => tail 0 rest

theorem tail_append (a b : List Region) : tail run (a ++ b) = tail (tail run a) b := by
  induction a generalizing run with
  | nil => rfl
  | cons r rest ih => rcases r with ⟨size, _ | t | held⟩ <;> simp only [List.cons_append, tail, ih]

theorem tail_none (last : lastFree free l = false) (start : free = false → run = 0) : tail run l = 0 := by
  induction l generalizing free run with
  | nil => exact start last
  | cons r rest ih =>
    simp only [lastFree] at last
    rcases r with ⟨size, _ | t | held⟩ <;> simp only [tail] <;> exact ih last (by simp [isFree])

/-- The heap is not longer than what counts for it, if free regions aren't larger than
    `most`. -/
theorem extent (h : Sound next clock free address l) (small : ∀ r ∈ l, isFree r = true → r.size ≤ most)
    (start : (free = true → run ≤ most) ∧ (free = false → run = 0)) :
    run + total l ≤ load next most run l + tail run l := by
  induction l generalizing free address run with
  | nil => simp only [total, load, tail]; omega
  | cons r rest ih =>
    have ⟨⟨_, _, own⟩, others⟩ := h
    have later := fun r h => small r (List.mem_cons_of_mem _ h)
    have first := small r (List.mem_cons_self ..)
    have run_le : run ≤ most := by
      cases free
      · rw [start.2 rfl]; exact Nat.zero_le _
      · exact start.1 rfl
    rcases r with ⟨size, _ | t | held⟩ <;> simp only at own
    · have := ih (run := 0) others later ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
      simp only [total, load, tail]
      omega
    · have zero := start.2 own.1
      have := ih (run := run + size) others later ⟨fun _ => by have := first rfl; simp only at this; omega, fun h => by cases h⟩
      simp only [total, load, tail]
      omega
    · have := ih (run := 0) others later ⟨fun _ => Nat.zero_le _, fun _ => rfl⟩
      have less := own.1
      simp only [total, load, tail, less, ite_true]
      omega

/-- With free regions of any size -/
theorem extent_all (h : Sound next clock false address l) : total l ≤ load next (total l) 0 l + tail 0 l := by
  have := extent (run := 0) (most := total l) h (fun r m _ => size_le_total m) ⟨fun h => (by cases h), fun _ => rfl⟩
  omega

theorem last_cases (sound : Sound next clock false address l) :
    (∃ a size turn, l = a ++ [⟨size, .free turn⟩] ∧ tail 0 l = size ∧ lastFree false a = false) ∨
    ((∀ size turn, l.getLast? ≠ some ⟨size, .free turn⟩) ∧ tail 0 l = 0 ∧ lastFree false l = false) := by
  rcases last_split l with rfl | ⟨a, r, rfl⟩
  · exact .inr ⟨fun _ _ h => (by cases h), rfl, rfl⟩
  · rcases r with ⟨size, _ | turn | held⟩
    · refine .inr ⟨fun s t h => ?_, by simp only [tail_append, tail], by simp only [last_free_append, lastFree, isFree]⟩
      simp at h
    · have ⟨_, ⟨_, _, own⟩, _⟩ := (sound_append _ _).mp sound
      refine .inl ⟨a, size, turn, rfl, ?_, own.1⟩
      simp only [tail_append, tail, tail_none own.1 (fun _ => rfl), Nat.zero_add]
    · refine .inr ⟨fun s t h => ?_, by simp only [tail_append, tail], by simp only [last_free_append, lastFree, isFree]⟩
      simp at h

theorem load_last (a : List Region) : load limit most run (a ++ [⟨size, .free turn⟩]) = load limit most run a := by
  induction a generalizing run with
  | nil => rfl
  | cons r rest ih => rcases r with ⟨s, _ | t | held⟩ <;> simp only [List.cons_append, load, ih]

theorem only_first_last (h : onlyFirst (a ++ [⟨size, .free turn⟩]) = true) : onlyFirst (a ++ [⟨size', .free turn'⟩]) = true := by
  cases a with
  | nil => simp [onlyFirst, isSystem] at h
  | cons r rest => simpa [onlyFirst, isSystem, List.any_append] using h

theorem free_places (h : (place, r) ∈ placed address (a ++ [⟨size, .free turn⟩])) (some : r.block.isSome) :
    (place, r) ∈ placed address a := by
  rw [placed_append] at h
  rcases List.mem_append.mp h with h | h
  · exact h
  · simp only [placed, List.mem_singleton] at h
    injection h with _ h; subst h; simp [Region.block] at some

theorem claim_facts (fine : Fine h) (claimed : h.claim bytes = some h') (least : 16 ≤ bytes) :
    Same h h' ∧ h'.finish = h.finish + roundUp bytes 8 ∧
    ∃ a, h'.regions = a ++ [⟨tail 0 h.regions + roundUp bytes 8, .free h.clock⟩] ∧
      ∀ r ∈ a, ∀ t : Int, r.owner = .free t → t < h.clock := by
  have ⟨r8, large⟩ : roundUp bytes 8 % 8 = 0 ∧ bytes ≤ roundUp bytes 8 := by simp only [roundUp]; omega
  have turns : ∀ r ∈ h.regions, ∀ t : Int, r.owner = .free t → t < h.clock := by
    intro r m t free
    obtain ⟨a, b, same⟩ := List.append_of_mem m
    have sound := fine.sound
    rw [same] at sound
    have own := ((sound_append _ _).mp sound).2.1.2.2
    rw [free] at own
    exact own.2
  simp only [Heap.claim] at claimed
  split at claimed
  · cases claimed
  rename_i enough
  have limit := fine.limit
  rcases last_cases fine.sound with ⟨a, size, turn, same, is, before⟩ | ⟨none, is, before⟩
  · simp only [same, List.getLast?_concat, List.dropLast_concat, Option.some.injEq] at claimed
    subst claimed
    have sound := fine.sound
    rw [same] at sound
    have ⟨sa, ⟨s4, s16, own⟩, _⟩ := (sound_append _ _).mp sound
    simp only at s4 s16
    have finish : ({ h with regions := a ++ [⟨size + roundUp bytes 8, .free h.clock⟩], clock := h.clock + 1 } : Heap).finish =
        h.finish + roundUp bytes 8 := by
      simp only [Heap.finish, same, total_append, total]; omega
    refine ⟨⟨rfl, rfl, ⟨fine.four, limit, by rw [finish]; omega, ?_, ?_⟩, ?_, ?_, ?_⟩, finish, a, by rw [is], ?_⟩
    · refine (sound_append _ _).mpr ⟨sound_later sa (Nat.le_refl _) (by simp only; omega), ⟨?_, ?_, before, ?_⟩, trivial⟩
      · simp only; omega
      · simp only; omega
      · simp only; omega
    · have := fine.system; rw [same] at this; exact only_first_last this
    · simp only [Heap.blocks, same, List.filterMap_append, List.filterMap_cons, Region.block]
    · intro l m r; simp only [same, load_last]
    · intro place r inside some
      rw [same] at inside
      simp only [placed_append]
      exact List.mem_append_left _ (free_places inside some)
    · intro r m; exact turns r (by rw [same]; exact List.mem_append_left _ m)
  · split at claimed
    · rename_i s t e; exact absurd e (none s t)
    simp only [Option.some.injEq] at claimed
    subst claimed
    have finish : ({ h with regions := h.regions ++ [⟨roundUp bytes 8, .free h.clock⟩], clock := h.clock + 1 } : Heap).finish =
        h.finish + roundUp bytes 8 := by
      simp only [Heap.finish, total_append, total]; omega
    refine ⟨⟨rfl, rfl, ⟨fine.four, limit, by rw [finish]; omega, ?_, ?_⟩, ?_, ?_, ?_⟩, finish, h.regions,
      by rw [is, Nat.zero_add], turns⟩
    · refine (sound_append _ _).mpr ⟨sound_later fine.sound (Nat.le_refl _) (by simp only; omega), ⟨?_, ?_, before, ?_⟩, trivial⟩
      · simp only; omega
      · simp only; omega
      · simp only; omega
    · have := fine.system
      simp only
      cases same : h.regions with
      | nil => rw [same] at this; cases this
      | cons r rest => rw [same] at this; simpa [onlyFirst, isSystem, List.any_append] using this
    · simp only [Heap.blocks, List.filterMap_append, List.filterMap_cons, Region.block, List.filterMap_nil, List.append_nil]
    · intro l m r; simp only [load_last]
    · intro place r inside _
      simp only [placed_append]
      exact List.mem_append_left _ inside

/-- The search finds new space at the end of the heap. -/
theorem search_finds (h : Heap) (same : h.regions = a ++ [⟨size, .free turn⟩]) (newest : ∀ r ∈ a, ∀ t : Int, r.owner = .free t → t < turn)
    (fit : fits align room (h.first + total a) size = true) (large : room ≤ size - 8) :
    ∃ target, h.search align room = (some target, searched h align room) ∧
      Place (searched h align room) align room target := by
  have ⟨answer, result, place, missed⟩ := search_facts h align room
  cases answer with
  | some target => exact ⟨target, result, place target rfl⟩
  | none =>
    refine absurd (missed rfl ⟨h.first + total a, listOf (size - 8), turn, true⟩ ?_) (by simp)
    have inside : ⟨h.first + total a, listOf (size - 8), turn, true⟩ ∈ gaps align room h.first h.regions :=
      mem_gaps.mpr ⟨_, size, turn, by rw [same, placed_append]; exact List.mem_append_right _ (List.mem_cons_self ..), by rw [fit]⟩
    refine heads_first _ ((lists_sorted h align room).filter _) _
      (List.mem_filter.mpr ⟨mem_lists.mpr inside, by simp only [decide_eq_true_eq]; exact list_mono large⟩) fun y m _ => ?_
    obtain ⟨p, s, t, at_, rfl⟩ := mem_gaps.mp (mem_lists.mp (List.mem_filter.mp m).1)
    rw [same, placed_append] at at_
    rcases List.mem_append.mp at_ with m | m
    · obtain ⟨b, c, rfl, _⟩ := split_at m
      exact .inr (newest _ (List.mem_append_right _ (List.mem_cons_self ..)) t rfl)
    · simp only [placed, List.mem_singleton, Prod.mk.injEq, Region.mk.injEq, Owner.free.injEq] at m
      obtain ⟨rfl, rfl, rfl⟩ := m
      exact .inl (by rw [fit])

theorem grow_is (fine : Fine h) (align room : Nat) :
    h.grow align room = h.claim (room + 48 + (if 8 < align then align else 0) - tail 0 h.regions) := by
  simp only [Heap.grow]
  rcases last_cases fine.sound with ⟨a, size, turn, same, is, _⟩ | ⟨none, is, _⟩
  · rw [is]; simp only [same, List.getLast?_concat]
  · rw [is]
    split
    · rename_i s t e
      exact absurd e (none s t)
    · rfl

theorem at_end (fine : Fine h) (align room : Nat) : (∀ target, h.atEnd align room = some target → Place h align room target) ∧
    (h.atEnd align room = none → tail 0 h.regions = 0 ∨ ∃ a turn, h.regions = a ++ [⟨tail 0 h.regions, .free turn⟩] ∧
      fits align room (h.first + total a) (tail 0 h.regions) = false) := by
  rcases last_cases fine.sound with ⟨a, size, turn, same, is, _⟩ | ⟨none, is, _⟩
  · have place : h.first + total (a ++ [⟨size, .free turn⟩]) - size = h.first + total a := by
      rw [total_append]; simp only [total]; omega
    have value : h.atEnd align room = if fits align room (h.first + total a) size then some (h.first + total a) else none := by
      simp only [Heap.atEnd, same, List.getLast?_concat, place]
    rw [value, is]
    split
    · rename_i fit
      refine ⟨fun target e => ?_, fun e => (by cases e)⟩
      cases e
      exact ⟨size, turn, by rw [same, placed_append]; exact List.mem_append_right _ (List.mem_cons_self ..), fit⟩
    · rename_i fit
      exact ⟨fun _ e => (by cases e), fun _ => .inr ⟨a, turn, same, by simpa using fit⟩⟩
  · have value : h.atEnd align room = Option.none := by
      simp only [Heap.atEnd]
    exact ⟨fun _ e => (by rw [value] at e; cases e), fun _ => .inl is⟩

/-- Finding a place for a block, or not -/
theorem find_facts (fine : Fine h) (known : Known align) (room4 : room % 4 = 0) :
    (∃ target h', h.find align room = (some target, h') ∧ Same h h' ∧ Place h' align room target ∧
      (h'.finish = h.finish ∨ ∃ most, h'.finish ≤ h.first + load h.next most 0 h.regions + room + 87)) ∨
    (∃ h', h.find align room = (none, h') ∧ Same h h' ∧ h'.finish = h.finish ∧
      memory < h.first + load h.next (room + align) 0 h.regions + room + align + 71) := by
  have ⟨answer, result, place, missed⟩ := search_facts h align room
  have ⟨same, finish⟩ := searched_same fine align room
  cases answer with
  | some target => exact .inl ⟨target, _, by simp only [Heap.find, result], same, place target rfl, .inl finish⟩
  | none =>
    have ⟨ended, not_ended⟩ := at_end same.fine align room
    cases last : (searched h align room).atEnd align room with
    | some target => exact .inl ⟨target, _, by simp only [Heap.find, result, last], same, ended target last, .inl finish⟩
    | none =>
      have small := not_ended last
      have tail_small : tail 0 (searched h align room).regions ≤ room + align + 6 := by
        rcases small with zero | ⟨a, turn, regions, miss⟩
        · omega
        · have start := start_le known ((searched h align room).first + total a)
          simp only [fits, decide_eq_false_iff_not] at miss
          omega
      have grown := grow_is same.fine align room
      have few : align ≤ 16 ∧ 8 ≤ align := by rcases known with rfl | rfl <;> omega
      cases larger : (searched h align room).grow align room with
      | some h2 =>
        have grows := larger
        rw [grown] at larger
        have extra : (if 8 < align then align else 0) ≤ 16 ∧ align ≤ 8 + (if 8 < align then align else 0) := by
          split <;> omega
        generalize (if 8 < align then align else 0) = more at larger extra
        have ⟨same2, finish2, a, regions2, newest⟩ := claim_facts same.fine larger (by omega)
        have ⟨r8, rl, rm⟩ : roundUp (room + 48 + more - tail 0 (searched h align room).regions) 8 % 8 = 0 ∧
            room + 48 + more - tail 0 (searched h align room).regions ≤
              roundUp (room + 48 + more - tail 0 (searched h align room).regions) 8 ∧
            roundUp (room + 48 + more - tail 0 (searched h align room).regions) 8 ≤
              room + 48 + more - tail 0 (searched h align room).regions + 7 := by
          simp only [roundUp]; omega
        have start := start_le known (h2.first + total a)
        have ⟨target, result2, place2⟩ := search_finds (align := align) (room := room) h2 regions2 newest
          (by simp only [fits, decide_eq_true_eq]; omega) (by omega)
        have ⟨same3, finish3⟩ := searched_same same2.fine align room
        refine .inl ⟨target, _, by simp only [Heap.find, result, last, grows, result2],
          (same.trans same2).trans same3, place2, .inr ⟨total (searched h align room).regions, ?_⟩⟩
        have long := extent_all same.fine.sound
        rw [same.loads, same.next] at long
        rw [finish3, finish2]
        simp only [Heap.finish, same.first]
        omega
      | none =>
        cases again : (searched h align room).searchLast align room with
        | some target =>
          refine .inl ⟨target, _, by simp only [Heap.find, result, last, larger, again], same, ?_, .inl finish⟩
          simp only [Heap.searchLast] at again
          obtain ⟨g, found, rfl⟩ := Option.map_eq_some_iff.mp again
          exact place_of _ (mem_lists.mp (last_list_subset (List.mem_of_find?_eq_some found))) (List.find?_some found)
        | none =>
          refine .inr ⟨_, by simp only [Heap.find, result, last, larger, again], same, finish, ?_⟩
          have fit := none_fits fine known room4 (missed rfl) again
          have long := extent (run := 0) (most := room + align) same.fine.sound (fun r m free => by
            obtain ⟨a, b, regions⟩ := List.append_of_mem m
            rcases r with ⟨size, _ | t | held⟩ <;> simp [isFree] at free
            refine fit (h.first + total a) size t ?_
            rw [regions, placed_append]
            exact List.mem_append_right _ (List.mem_cons_self ..)) ⟨fun h => (by cases h), fun _ => rfl⟩
          rw [same.loads, same.next] at long
          rw [grown] at larger
          have extra : (if 8 < align then align else 0) ≤ align := by split <;> omega
          generalize (if 8 < align then align else 0) = more at larger extra
          simp only [Heap.claim] at larger
          split at larger
          · rename_i full
            rw [same.fine.limit] at full
            simp only [Heap.finish, same.first, roundUp] at full
            omega
          · cases larger

/- ---- malloc() ---- -/

/-- What a call does that gets memory for a block -/
structure Added (h h' : Heap) (block : Block) : Prop where
  first : h'.first = h.first
  next : h'.next = h.next + 1
  fine : Fine h'
  blocks : ∀ b ∈ h'.blocks, b ∈ h.blocks ∨ b = block
  own : block ∈ h'.blocks
  loads : ∀ limit most, load limit most 0 h'.regions ≤
    load limit most 0 h.regions + if block.number < limit then block.bytes + 40 else 0

/-- The heap is as long as before, or not longer than what counts now. -/
def Short (h h' : Heap) (bytes : Nat) : Prop :=
  h'.finish = h.finish ∨ ∃ most, h'.finish ≤ h.first + load h.next most 0 h.regions + bytes + 95

/-- The block is at this address. -/
def Found (h : Heap) (address : Nat) (block : Block) : Prop :=
  address % 8 = 0 ∧ ∃ part, (address - 4, part) ∈ placed h.first h.regions ∧ part.block = some block

theorem Same.refl (fine : Fine h) : Same h h := ⟨rfl, rfl, fine, rfl, fun _ _ _ => rfl, fun _ _ h _ => h⟩

theorem Added.behind (added : Added h1 h2 ⟨h1.next, bytes⟩) (same : Same h h1) : Added h h2 ⟨h.next, bytes⟩ := by
  rw [← same.next]
  exact ⟨added.first.trans same.first, by rw [added.next, same.next], added.fine,
    fun b m => by rw [← same.blocks]; exact added.blocks b m, added.own,
    fun limit most => by rw [← same.loads]; exact added.loads limit most⟩

theorem placed_block (h : (p, r) ∈ placed address l) (same : r.block = some b) : b ∈ l.filterMap Region.block := by
  obtain ⟨a, c, rfl, _⟩ := split_at h
  exact List.mem_filterMap.mpr ⟨r, List.mem_append_right _ (List.mem_cons_self ..), same⟩

theorem placed_from (h : (p, r) ∈ placed address l) : address ≤ p := by
  obtain ⟨a, b, _, rfl⟩ := split_at h
  omega

theorem placed_unique (sound : Sound next clock free address l) (h : (p, r) ∈ placed address l)
    (h' : (p, r') ∈ placed address l) : r = r' := by
  induction l generalizing free address with
  | nil => cases h
  | cons s rest ih =>
    have positive := sound.1.2.1
    rcases List.mem_cons.mp h with h | h <;> rcases List.mem_cons.mp h' with h' | h'
    · injection h with _ h; injection h' with _ h'; rw [h, h']
    · injection h with e _; have := placed_from h'; omega
    · injection h' with e _; have := placed_from h; omega
    · exact ih sound.2 h h'

theorem only_first_changed (a b : List Region) (free : isSystem found = false) :
    onlyFirst (a ++ (changed align room block turn target before found ++ b)) = onlyFirst (a ++ before :: found :: b) := by
  have front : ∀ size, isSystem ⟨size, before.owner⟩ = isSystem before := fun _ => rfl
  have used : ∀ size block, isSystem ⟨size, .used block⟩ = false := fun _ _ => rfl
  have gap : ∀ size turn, isSystem ⟨size, .free turn⟩ = false := fun _ _ => rfl
  simp only [changed]
  cases a <;> split <;> simp only [List.nil_append, List.cons_append, onlyFirst, List.any_append, List.any_cons, front, used,
    gap, free, Bool.false_or]

theorem changed_keeps (a b : List Region) (free : isFree found = true) (few : start align target - 4 - target ≤ found.size)
    (inside : (place, r) ∈ placed address (a ++ before :: found :: b)) (some : r.block.isSome) :
    ∃ r', (place, r') ∈ placed address (a ++ (changed align room block turn target before found ++ b)) ∧ r'.block = r.block := by
  rw [placed_append] at inside ⊢
  rcases List.mem_append.mp inside with h | h
  · exact ⟨r, List.mem_append_left _ h, rfl⟩
  · simp only [placed, List.mem_cons] at h
    rcases h with h | h | h
    · injection h with e1 e2
      subst e1 e2
      exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
    · injection h with _ e
      subst e
      rcases r with ⟨size, _ | t | held⟩ <;> simp_all [Region.block, isFree]
    · refine ⟨r, List.mem_append_right _ ?_, rfl⟩
      rw [placed_append]
      refine List.mem_append_right _ ?_
      have : address + total a + total (changed align room block turn target before found) =
          address + total a + before.size + found.size := by
        simp only [changed]
        split <;> simp only [total] <;> omega
      rw [this]
      exact h

theorem request_facts (fine : Fine h) (known : Known align) (bytes : Nat) :
    (∃ address h', h.request align bytes = (some address, h') ∧ Added h h' ⟨h.next, bytes⟩ ∧ Short h h' bytes ∧
      Found h' address ⟨h.next, bytes⟩ ∧ ∀ place r, (place, r) ∈ placed h.first h.regions → r.block.isSome →
        ∃ r', (place, r') ∈ placed h'.first h'.regions ∧ r'.block = r.block) ∨
    (∃ h', h.request align bytes = (none, h') ∧ Same h h' ∧ h'.finish = h.finish ∧
      memory < h.first + load h.next (payload bytes + align) 0 h.regions + payload bytes + align + 71) := by
  have ⟨p4, _, _, tight⟩ := payload_facts bytes
  have max_is : max align 8 = align := by rcases known with rfl | rfl <;> rfl
  rcases find_facts fine known p4 with ⟨target, h1, result, same, ⟨size, turn, inside, fit⟩, finish⟩ |
      ⟨h1, result, same, finish, why⟩
  · obtain ⟨first, limit, regions, next, clock⟩ := h1
    obtain rfl : first = h.first := same.first
    obtain rfl : next = h.next := same.next
    simp only at inside
    obtain ⟨a, b, regions_are, place⟩ := split_at inside
    have system : onlyFirst regions = true := same.fine.system
    have sound : Sound h.next clock false h.first regions := same.fine.sound
    have loads_are : ∀ limit most run, load limit most run regions = load limit most run h.regions := same.loads
    have blocks_are : regions.filterMap Region.block = h.blocks := same.blocks
    have places : ∀ place r, (place, r) ∈ placed h.first h.regions → r.block.isSome → (place, r) ∈ placed h.first regions :=
      same.places
    have inside_memory : h.first + total regions + 16 ≤ memory := same.fine.inside
    have finish : h.first + total regions + 16 = h.finish ∨
        ∃ most, h.first + total regions + 16 ≤ h.first + load h.next most 0 h.regions + payload bytes + 87 := finish
    rcases last_split a with rfl | ⟨a, before, rfl⟩
    · rw [regions_are] at system; cases system
    rw [List.append_assoc] at regions_are
    simp only [List.cons_append, List.nil_append] at regions_are
    rw [total_append] at place
    simp only [total, Nat.add_zero] at place
    have place : h.first + total a + before.size = target := by omega
    have sound' := sound
    rw [regions_are] at sound' system
    have ⟨new_sound, sum, loads, part, at_, owner⟩ :=
      changed_facts (bytes := bytes) known same.fine.four sound' rfl place fit
    have before16 := ((sound_append _ _).mp sound').2.1.2.1
    have new : put align (payload bytes) ⟨h.next, bytes⟩ clock target h.first regions =
        a ++ (changed align (payload bytes) ⟨h.next, bytes⟩ clock target before ⟨size, .free turn⟩ ++ b) := by
      rw [regions_are]
      exact put_at a (by omega) place
    rw [← regions_are] at sum
    refine .inl ⟨start align target, ⟨h.first, limit, a ++ (changed align (payload bytes) ⟨h.next, bytes⟩ clock target before
      ⟨size, .free turn⟩ ++ b), h.next + 1, clock + 1⟩, by simp only [Heap.request, max_is, result, new], ?_, ?_, ?_, ?_⟩
    · refine ⟨rfl, rfl, ⟨fine.four, same.fine.limit, ?_, ?_, ?_⟩, ?_, placed_block at_ owner, ?_⟩
      · simp only [Heap.finish, sum]; exact inside_memory
      · exact sound_later new_sound (Nat.le_refl _) (by simp only; omega)
      · simp only
        rw [only_first_changed a b rfl]
        exact system
      · intro x m
        simp only [Heap.blocks, List.filterMap_append, List.mem_append] at m
        rw [← blocks_are, regions_are]
        rcases m with m | m | m
        · obtain ⟨r, i, e⟩ := List.mem_filterMap.mp m
          exact .inl (List.mem_filterMap.mpr ⟨r, List.mem_append_left _ i, e⟩)
        · rcases blocks_changed _ m with m | m
          · obtain ⟨r, i, e⟩ := List.mem_filterMap.mp m
            simp only [List.mem_singleton] at i
            exact .inl (List.mem_filterMap.mpr ⟨r, List.mem_append_right _ (by rw [i]; exact List.mem_cons_self ..), e⟩)
          · exact .inr m
        · obtain ⟨r, i, e⟩ := List.mem_filterMap.mp m
          exact .inl (List.mem_filterMap.mpr
            ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ i)), e⟩)
      · intro limit most
        have := loads limit most 0
        rw [← regions_are, loads_are] at this
        exact this
    · simp only [Short, Heap.finish, sum] at *
      rcases finish with same | ⟨most, less⟩
      · exact .inl same
      · exact .inr ⟨most, by omega⟩
    · have ⟨from4, _, eight, _⟩ := start_facts known (address := target)
        (by have := sound_total ((sound_append _ _).mp sound').1; have := fine.four; have := ((sound_append _ _).mp sound').2.1.1; omega)
      exact ⟨eight, part, at_, owner⟩
    · intro p r i some
      have i := places p r i some
      rw [regions_are] at i
      refine changed_keeps a b rfl ?_ i some
      simp only [fits, decide_eq_true_eq] at fit
      simp only
      omega
  · exact .inr ⟨h1, by simp only [Heap.request, max_is, result], same, finish, why⟩

/- ---- free() ---- -/

/-- What free() does, also if there is no block with this address -/
theorem free_facts (fine : Fine h) (target : Nat) :
    (h.free target).first = h.first ∧ (h.free target).next = h.next ∧ Fine (h.free target) ∧
    (h.free target).finish = h.finish ∧ (∀ b ∈ (h.free target).blocks, b ∈ h.blocks) ∧
    (∀ limit most run, load limit most run (h.free target).regions ≤ load limit most run h.regions) ∧
    ∀ place r, (place, r) ∈ placed h.first h.regions → r.block.isSome → place + 4 ≠ target →
      (place, r) ∈ placed (h.free target).first (h.free target).regions := by
  have ⟨sound, _, sum, loads, blocks⟩ := freed_facts (target := target) fine.sound
  have finish : (h.free target).finish = h.finish := by simp only [Heap.finish, Heap.free, sum]
  refine ⟨rfl, rfl, ⟨fine.four, fine.limit, by rw [finish]; exact fine.inside,
    sound_later sound (Nat.le_refl _) (by simp only [Heap.free]; omega), ?_⟩, finish, blocks, loads, ?_⟩
  · simp only [Heap.free, (join_system _).2, (release_system _ _).2]
    exact fine.system
  · intro place r inside some other
    exact join_keeps _ _ (release_keeps _ _ inside other) some

/- ---- realloc() ---- -/

theorem holds_facts (h : holds target address l = true) :
    ∃ a r b, l = a ++ r :: b ∧ r.block.isSome ∧ address + total a + 4 = target := by
  induction l generalizing address with
  | nil => cases h
  | cons r rest ih =>
    simp only [holds, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨[], r, rest, rfl, h.2, by simp only [total]; omega⟩
    · obtain ⟨a, s, b, rfl, some, same⟩ := ih h
      exact ⟨r :: a, s, b, rfl, some, by simp only [total]; omega⟩

/-- The free space behind a block, if there is any -/
def Behind (m : List Region) : Prop := m = [] ∨ ∃ more t, m = [⟨more, .free t⟩]

/-- The regions that take the place of a block and the free space behind it -/
def resized (size : Nat) (block : Block) (turn : Int) (room : Nat) : List Region :=
  if size + 16 ≤ room then [⟨size, .used block⟩, ⟨room - size, .free turn⟩] else [⟨room, .used block⟩]

theorem resize_cases (l : List Region) : ∀ address free l', Sound next clock free address l →
    Allocator.resize target size block turn address l = some l' →
    ∃ a r m b, l = a ++ r :: (m ++ b) ∧ r.block.isSome ∧ address + total a + 4 = target ∧ headFree b = false ∧ Behind m ∧
      size ≤ r.size + total m ∧ l' = a ++ (resized size block turn (r.size + total m) ++ b) := by
  induction l with
  | nil => intro _ _ _ _ h; cases h
  | cons r rest ih =>
    intro address free l' sound h
    by_cases has : r.has address target = true
    · have has' := has
      simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at has'
      have finish : ∀ m b room, room = r.size + total m → rest = m ++ b → headFree b = false → Behind m →
          (if size + 16 ≤ room then some (⟨size, .used block⟩ :: ⟨room - size, .free turn⟩ :: b)
            else if size ≤ room then some (⟨room, .used block⟩ :: b) else none) = some l' →
          ∃ a r' m b, r :: rest = a ++ r' :: (m ++ b) ∧ r'.block.isSome ∧ address + total a + 4 = target ∧
            headFree b = false ∧ Behind m ∧ size ≤ r'.size + total m ∧
            l' = a ++ (resized size block turn (r'.size + total m) ++ b) := by
        intro m b room is same unfree behind h
        refine ⟨[], r, m, b, by rw [same]; rfl, has'.2, by simp only [total]; omega, unfree, behind, ?_⟩
        rw [← is]
        split at h
        · rename_i large
          cases h
          exact ⟨by omega, by simp only [resized, large, ite_true]; rfl⟩
        · rename_i small
          split at h
          · rename_i large
            cases h
            exact ⟨large, by simp only [resized, small, ite_false]; rfl⟩
          · cases h
      rcases rest with _ | ⟨⟨more, _ | t | held⟩, others⟩ <;> simp only [Allocator.resize, has, ite_true] at h
      · exact finish [] [] _ rfl rfl rfl (.inl rfl) h
      · exact finish [] _ _ rfl rfl rfl (.inl rfl) h
      · refine finish [⟨more, .free t⟩] others _ rfl rfl ?_ (.inr ⟨_, _, rfl⟩) h
        have next_sound := sound.2.2
        rcases others with _ | ⟨⟨s, _ | u | held⟩, others⟩
        · rfl
        · rfl
        · exact absurd next_sound.1.2.2.1 (by simp [isFree])
        · rfl
      · exact finish [] _ _ rfl rfl rfl (.inl rfl) h
    · simp only [Allocator.resize, has, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨l1, h, rfl⟩ := h
      obtain ⟨a, s, m, b, rfl, some, place, unfree, behind, enough, rfl⟩ := ih _ _ _ sound.2 h
      exact ⟨r :: a, s, m, b, rfl, some, by simp only [total]; omega, unfree, behind, enough, rfl⟩

theorem load_behind (behind : Behind m) (b : List Region) :
    load limit most run (m ++ b) = load limit most (run + total m) b := by
  rcases behind with rfl | ⟨more, t, rfl⟩
  · simp only [List.nil_append, total, Nat.add_zero]
  · simp only [List.cons_append, List.nil_append, load, total, Nat.add_zero]

theorem resized_facts (a b : List Region) (sound : Sound next clock false first (a ++ r :: (m ++ b))) (some : r.block.isSome)
    (unfree : headFree b = false) (behind : Behind m) (enough : payload bytes + 8 ≤ r.size + total m) :
    let l := a ++ (resized (payload bytes + 8) ⟨next, bytes⟩ clock (r.size + total m) ++ b)
    Sound (next + 1) (clock + 1) false first l ∧ total l = total (a ++ r :: (m ++ b)) ∧
    (∀ limit most run, load limit most run l ≤
      load limit most run (a ++ r :: (m ++ b)) + if next < limit then bytes + 40 else 0) ∧
    (∃ part, (first + total a, part) ∈ placed first l ∧ part.block = Option.some ⟨next, bytes⟩) ∧
    (first + total a + 4) % 8 = 0 ∧
    (∀ x ∈ l.filterMap Region.block, x ∈ (a ++ r :: (m ++ b)).filterMap Region.block ∨ x = ⟨next, bytes⟩) ∧
    (onlyFirst (a ++ r :: (m ++ b)) = true → onlyFirst l = true) := by
  rcases r with ⟨size, _ | t | held⟩ <;> simp [Region.block] at some
  have ⟨sa, ⟨s4, s16, own⟩, sb⟩ := (sound_append _ _).mp sound
  simp only at s4 s16 own enough
  have ⟨number, room, close, eight⟩ := own
  have ⟨p4, p8, large, tight⟩ := payload_facts bytes
  have ⟨m4, behind_sound⟩ : total m % 4 = 0 ∧ Sound next clock false (first + total a + size + total m) b := by
    rcases behind with rfl | ⟨more, t, rfl⟩
    · exact ⟨rfl, sb⟩
    · have := sb.1.1
      simp only at this
      exact ⟨by simp only [total]; omega, sound_behind_used sb.2⟩
  have later : ∀ free, Sound (next + 1) (clock + 1) free (first + total a + (size + total m)) b := fun free => by
    rw [← Nat.add_assoc]
    exact sound_later (sound_behind behind_sound unfree) (Nat.le_add_right next 1) (by omega)
  have ⟨total_m, blocks_m⟩ : (m ++ b).any isSystem = b.any isSystem ∧
      (m ++ b).filterMap Region.block = b.filterMap Region.block := by
    rcases behind with rfl | ⟨more, t, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  have small : ∀ e, e % 4 = 0 → shift e ≤ 12 := fun e _ => by simp only [shift]; omega
  have shape : (payload bytes + 8 + 16 ≤ size + total m ∧ resized (payload bytes + 8) ⟨next, bytes⟩ clock (size + total m) =
      [⟨payload bytes + 8, .used ⟨next, bytes⟩⟩, ⟨size + total m - (payload bytes + 8), .free clock⟩]) ∨
      (size + total m < payload bytes + 8 + 16 ∧ resized (payload bytes + 8) ⟨next, bytes⟩ clock (size + total m) =
        [⟨size + total m, .used ⟨next, bytes⟩⟩]) := by
    simp only [resized]
    split
    · exact .inl ⟨by assumption, rfl⟩
    · exact .inr ⟨by omega, rfl⟩
  have old_load : ∀ limit most run, load limit most run (⟨size, .used held⟩ :: (m ++ b)) = if held.number < limit then
      min run most + (held.bytes + 40) + load limit most (total m) b else load limit most (run + size + total m) b := by
    intro limit most run
    simp only [load, load_behind behind, Nat.zero_add]
  simp only
  refine ⟨?_, ?_, ?_, ?_, eight, ?_, ?_⟩
  · refine (sound_append _ _).mpr ⟨sound_later sa (Nat.le_add_right next 1) (by omega), ?_⟩
    rcases shape with ⟨split, shape⟩ | ⟨whole, shape⟩ <;> rw [shape]
    · refine ⟨⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega, ?_, eight⟩,
        ⟨by simp only; omega, by simp only; omega, rfl, by omega⟩, ?_⟩
      · have := small (first + total a + (payload bytes + 8)) (by omega)
        simp only
        omega
      · have place : first + total a + (payload bytes + 8) + (size + total m - (payload bytes + 8)) =
            first + total a + (size + total m) := by omega
        simp only [place]
        exact later _
    · refine ⟨⟨by simp only; omega, by simp only; omega, by simp only; omega, by simp only; omega, ?_, eight⟩, later _⟩
      have := small (first + total a + (size + total m)) (by omega)
      simp only
      omega
  · rcases shape with ⟨split, shape⟩ | ⟨whole, shape⟩ <;> rw [shape] <;> simp only [total_append, total] <;> omega
  · intro limit most run
    refine load_append a fun run => ?_
    rw [old_load]
    have freed := load_freed (limit := limit) (most := most) (run := run) (size := size) (bytes := held.bytes) (total m) b
      (by omega)
    have longer := (load_run (limit := limit) (most := most) (run := total m) size b).2
    have less : ∀ i j, i ≤ j → load limit most i b ≤ load limit most j b := fun i j h => load_longer b h
    by_cases new : next < limit
    · have old : held.number < limit := by omega
      have x := less (size + total m - (payload bytes + 8)) (total m + size) (by omega)
      have y := less 0 (total m + size) (by omega)
      rcases shape with ⟨split, shape⟩ | ⟨whole, shape⟩ <;> rw [shape] <;>
        simp only [List.cons_append, List.nil_append, load, new, old, ite_true, Nat.zero_add] <;> omega
    · rcases shape with ⟨split, shape⟩ | ⟨whole, shape⟩ <;> rw [shape] <;>
        simp only [List.cons_append, List.nil_append, load, new, ite_false]
      · have same : run + (payload bytes + 8) + (size + total m - (payload bytes + 8)) = run + size + total m := by omega
        rw [same]
        by_cases old : held.number < limit <;> simp only [old, ite_true, ite_false] <;> omega
      · rw [← Nat.add_assoc]
        by_cases old : held.number < limit <;> simp only [old, ite_true, ite_false] <;> omega
  · rw [placed_append]
    rcases shape with ⟨_, shape⟩ | ⟨_, shape⟩ <;> rw [shape] <;>
      exact ⟨_, List.mem_append_right _ (List.mem_cons_self ..), rfl⟩
  · intro x m
    simp only [List.filterMap_append, List.mem_append, List.filterMap_cons, Region.block, List.mem_cons, blocks_m] at m ⊢
    rcases m with m | m | m
    · exact .inl (.inl m)
    · rcases shape with ⟨_, shape⟩ | ⟨_, shape⟩ <;> rw [shape] at m <;>
        simp only [List.filterMap_cons, Region.block, List.filterMap_nil, List.mem_singleton] at m <;> exact .inr m
    · exact .inl (.inr (.inr m))
  · have used : ∀ size block, isSystem ⟨size, .used block⟩ = false := fun _ _ => rfl
    have gap : ∀ size turn, isSystem ⟨size, .free turn⟩ = false := fun _ _ => rfl
    rcases a with _ | ⟨s, a⟩
    · intro h; cases h
    · rcases shape with ⟨_, shape⟩ | ⟨_, shape⟩ <;> rw [shape] <;>
        simp only [List.cons_append, List.nil_append, onlyFirst, List.any_append, List.any_cons, used, gap, Bool.false_or] at * <;>
        rw [total_m] <;> exact id

theorem resize_facts (fine : Fine h) (done : h.resize target bytes = some h') :
    Added h h' ⟨h.next, bytes⟩ ∧ h'.finish = h.finish ∧ Found h' target ⟨h.next, bytes⟩ := by
  simp only [Heap.resize, Option.map_eq_some_iff] at done
  obtain ⟨regions, done, rfl⟩ := done
  obtain ⟨a, r, m, b, same, some, place, unfree, behind, enough, rfl⟩ := resize_cases _ _ _ _ fine.sound done
  have sound := fine.sound
  have system := fine.system
  rw [same] at sound system
  have ⟨new_sound, sum, loads, ⟨part, at_, owner⟩, eight, blocks, new_system⟩ :=
    resized_facts a b sound some unfree behind enough
  rw [← same] at sum
  refine ⟨⟨rfl, rfl, ⟨fine.four, fine.limit, ?_, sound_later new_sound (Nat.le_refl _) (by simp only; omega), new_system system⟩,
    fun x m => ?_, placed_block at_ owner, fun limit most => ?_⟩, ?_, by omega, part, ?_, owner⟩
  · simp only [Heap.finish, sum]; exact fine.inside
  · have := blocks x m
    rwa [← same] at this
  · have := loads limit most 0
    rwa [← same] at this
  · simp only [Heap.finish, sum]
  · rw [show target - 4 = h.first + total a by omega]; exact at_

theorem missing_facts (l : List Region) : ∀ address, missing target size address l = some more →
    ∃ a r m, l = a ++ r :: m ∧ r.block.isSome ∧ Behind m ∧ more = size - (r.size + total m) := by
  induction l with
  | nil => intro _ h; cases h
  | cons r rest ih =>
    intro address h
    simp only [missing] at h
    split at h
    · rename_i has
      simp only [Region.has, Bool.and_eq_true] at has
      rcases rest with _ | ⟨⟨s, _ | t | held⟩, _ | ⟨x, others⟩⟩ <;> simp only [Option.some.injEq, reduceCtorEq] at h
      · exact ⟨[], r, [], rfl, has.2, .inl rfl, by simp only [total]; omega⟩
      · exact ⟨[], r, [⟨s, .free t⟩], rfl, has.2, .inr ⟨_, _, rfl⟩, by simp only [total]; omega⟩
    · obtain ⟨a, s, m, rfl, some, behind, is⟩ := ih _ h
      exact ⟨r :: a, s, m, rfl, some, behind, is⟩

theorem grown_facts (fine : Fine h) (done : h.grown target bytes = some h1) :
    Same h h1 ∧ ∃ most, h1.finish ≤ h.first + load h.next most 0 h.regions + bytes + 95 := by
  simp only [Heap.grown] at done
  split at done
  · rename_i more found
    split at done
    · rename_i positive
      have ⟨same, finish, _⟩ := claim_facts fine done (by omega)
      refine ⟨same, total h.regions, ?_⟩
      obtain ⟨a, r, m, regions, some, behind, is⟩ := missing_facts _ _ found
      have long := extent_all fine.sound
      have tail_is : tail 0 h.regions = total m := by
        rw [regions, tail_append]
        rcases r with ⟨size, _ | t | held⟩ <;> simp [Region.block] at some
        rcases behind with rfl | ⟨s, t, rfl⟩ <;> simp only [tail, total, Nat.zero_add, Nat.add_zero]
      have whole : total h.regions = total a + (r.size + total m) := by rw [regions, total_append]; simp only [total]
      have up : roundUp (max more 32) 8 ≤ max more 32 + 7 := by simp only [roundUp]; omega
      have := payload_facts bytes
      rw [finish]
      simp only [Heap.finish]
      omega
    · cases done
  · cases done

theorem reallocate_facts (fine : Fine h) (target bytes : Nat) :
    (∃ address h', h.reallocate target bytes = (some address, h') ∧ Added h h' ⟨h.next, bytes⟩ ∧ Short h h' bytes ∧
      Found h' address ⟨h.next, bytes⟩) ∨
    (∃ h', h.reallocate target bytes = (none, h') ∧ Same h h' ∧ h'.finish = h.finish ∧
      (h.has target = true → memory < h.first + load h.next (payload bytes + 8) 0 h.regions + payload bytes + 8 + 71)) := by
  cases has : h.has target with
  | false =>
    exact .inr ⟨h, by simp only [Heap.reallocate, has, Bool.not_false, ite_true], Same.refl fine, rfl, fun h => (by cases h)⟩
  | true =>
    cases first : h.resize target bytes with
    | some h1 =>
      have ⟨added, finish, found⟩ := resize_facts fine first
      exact .inl ⟨target, h1, by simp only [Heap.reallocate, has, first, Bool.not_true, Bool.false_eq_true, ite_false],
        added, .inl finish, found⟩
    | none =>
      cases second : (h.grown target bytes).bind (·.resize target bytes) with
      | some h2 =>
        have is : h.reallocate target bytes = (some target, h2) := by
          simp only [Heap.reallocate, has, first, second, Bool.not_true, Bool.false_eq_true, ite_false]
        obtain ⟨h1, grown, second⟩ := Option.bind_eq_some_iff.mp second
        have ⟨same, long⟩ := grown_facts fine grown
        have ⟨added, finish, found⟩ := resize_facts same.fine second
        exact .inl ⟨target, h2, is, added.behind same, .inr (by rw [finish]; exact long), by rw [← same.next]; exact found⟩
      | none =>
        rcases request_facts fine (.inl rfl) bytes with ⟨new, h1, result, added, short, found, kept⟩ |
            ⟨h1, result, same, finish, why⟩
        · have is : h.reallocate target bytes = (some new, h1.free target) := by
            simp only [Heap.reallocate, has, first, second, result, Bool.not_true, Bool.false_eq_true, ite_false]
          have ⟨first', next', fine', finish', blocks', loads', places'⟩ := free_facts added.fine target
          -- The new block isn't the old one.
          obtain ⟨a, r, b, regions, some, place⟩ := holds_facts has
          have inside : (h.first + total a, r) ∈ placed h.first h.regions := by
            rw [regions, placed_append]; exact List.mem_append_right _ (List.mem_cons_self ..)
          obtain ⟨r', inside', owner'⟩ := kept _ _ inside some
          obtain ⟨eight, part, at_, owner⟩ := found
          have other : new - 4 + 4 ≠ target := fun e => by
            rw [show new - 4 = h.first + total a by omega] at at_
            have := placed_unique added.fine.sound at_ inside'
            subst this
            rw [owner] at owner'
            have ⟨_, _, own⟩ := sound_placed fine.sound fine.four inside
            rcases r with ⟨size, _ | t | held⟩ <;> simp [Region.block] at owner' some
            have := own.2.2.1
            rw [← owner'] at this
            simp only [Nat.lt_irrefl] at this
          have still := places' _ _ at_ (by rw [owner]; rfl) other
          refine .inl ⟨new, _, is, ⟨first'.trans added.first, next'.trans added.next, fine',
            fun b m => added.blocks b (blocks' b m), placed_block still owner,
            fun limit most => Nat.le_trans (loads' limit most 0) (added.loads limit most)⟩, ?_, eight, part, still, owner⟩
          simp only [Short, finish']
          exact short
        · exact .inr ⟨h1, by simp only [Heap.reallocate, has, first, second, result, Bool.not_true, Bool.false_eq_true, ite_false],
            same, finish, fun _ => why⟩

/- ---- Any call ---- -/

/-- What a call does that doesn't get memory -/
structure Kept (h h' : Heap) : Prop where
  first : h'.first = h.first
  next : h'.next = h.next
  fine : Fine h'
  blocks : ∀ b ∈ h'.blocks, b ∈ h.blocks
  loads : ∀ limit most, load limit most 0 h'.regions ≤ load limit most 0 h.regions
  finish : h'.finish = h.finish

theorem Same.kept (same : Same h h') (finish : h'.finish = h.finish) : Kept h h' :=
  ⟨same.first, same.next, same.fine, fun _ m => same.blocks ▸ m, fun l m => Nat.le_of_eq (same.loads l m 0), finish⟩

theorem run_facts (fine : Fine h) (call : Call) :
    (∃ address h', call.run h = (some address, h') ∧ Added h h' ⟨h.next, call.bytes⟩ ∧ Short h h' call.bytes ∧
      Found h' address ⟨h.next, call.bytes⟩) ∨
    (∃ h', call.run h = (none, h') ∧ Kept h h') := by
  cases call with
  | request bytes =>
    rcases request_facts fine (.inl rfl) bytes with ⟨a, h', run, added, short, found, _⟩ | ⟨h', run, same, finish, _⟩
    · exact .inl ⟨a, h', run, added, short, found⟩
    · exact .inr ⟨h', run, same.kept finish⟩
  | aligned bytes =>
    rcases request_facts fine (.inr rfl) bytes with ⟨a, h', run, added, short, found, _⟩ | ⟨h', run, same, finish, _⟩
    · exact .inl ⟨a, h', run, added, short, found⟩
    · exact .inr ⟨h', run, same.kept finish⟩
  | free address =>
    have ⟨first, next, fine', finish, blocks, loads, _⟩ := free_facts fine address
    exact .inr ⟨h.free address, rfl, first, next, fine', blocks, fun l m => loads l m 0, finish⟩
  | reallocate address bytes =>
    rcases reallocate_facts fine address bytes with ⟨a, h', run, added, short, found⟩ | ⟨h', run, same, finish, _⟩
    · exact .inl ⟨a, h', run, added, short, found⟩
    · exact .inr ⟨h', run, same.kept finish⟩

/- ---- Many calls ---- -/

/-- What counts for the blocks whose numbers are below this limit -/
def below (limit : Nat) : List Block → Nat
  | [] => 0
  | b :: rest => (if b.number < limit then b.bytes + 40 else 0) + below limit rest

theorem below_mono (l : List Block) (le : limit ≤ limit') : below limit l ≤ below limit' l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons b rest ih =>
    simp only [below]
    by_cases x : b.number < limit
    · have y : b.number < limit' := by omega
      simp only [x, y, ite_true]; omega
    · simp only [x, ite_false]; omega

def sumOf (l : List Block) : Nat := (l.map fun block => block.bytes + 40).sum

theorem below_le (limit : Nat) (l : List Block) : below limit l ≤ sumOf l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons b rest ih =>
    simp only [below, sumOf, List.map_cons, List.sum_cons] at *
    split <;> omega

theorem load_between {l : List Region} (less : ∀ b ∈ l.filterMap Region.block, limit ≤ b.number → limit' ≤ b.number)
    (le : limit ≤ limit') : load limit' most run l = load limit most run l := by
  induction l generalizing run with
  | nil => rfl
  | cons r rest ih =>
    have later : ∀ b ∈ rest.filterMap Region.block, limit ≤ b.number → limit' ≤ b.number := fun b m => less b (by
      simp only [List.filterMap_cons]
      split
      · exact m
      · exact List.mem_cons_of_mem _ m)
    have ih := fun run => ih (run := run) later
    rcases r with ⟨size, _ | t | held⟩ <;> simp only [load, ih]
    have := less held (by simp only [List.filterMap_cons, Region.block]; exact List.mem_cons_self ..)
    by_cases old : held.number < limit
    · have new : held.number < limit' := by omega
      simp only [old, new, ite_true]
    · have new : ¬ held.number < limit' := by omega
      simp only [old, new, ite_false]

/-- What stays true since a moment when the next number was `base`, and `held most` counted
    in the heap -/
structure Counts (base : Nat) (held : Nat → Nat) (m : Moment) : Prop where
  fine : Fine m.heap
  later : base ≤ m.heap.next
  blocks : ∀ b ∈ m.heap.blocks, base ≤ b.number → b ∈ m.counted
  order : m.counted.Pairwise fun a b => b.number < a.number
  range : ∀ b ∈ m.counted, base ≤ b.number ∧ b.number < m.heap.next
  loads : ∀ limit most, base ≤ limit → load limit most 0 m.heap.regions ≤ held most + below limit m.counted

/-- The newest block doesn't matter any more if it is free. -/
theorem counts_pop (c : Counts base held ⟨heap, x :: rest⟩) (gone : ∀ b ∈ heap.blocks, b.number ≠ x.number) :
    Counts base held ⟨heap, rest⟩ := by
  have ⟨older, order⟩ := List.pairwise_cons.mp c.order
  have range := c.range x (List.mem_cons_self ..)
  have among : ∀ b ∈ heap.blocks, base ≤ b.number → b ∈ rest := fun b m le => by
    rcases List.mem_cons.mp (c.blocks b m le) with e | m'
    · exact absurd (congrArg Block.number e) (gone b m)
    · exact m'
  refine ⟨c.fine, c.later, among, order, fun b m => c.range b (List.mem_cons_of_mem _ m), fun limit most le => ?_⟩
  have loads := c.loads
  simp only [below] at loads ⊢
  by_cases small : limit ≤ x.number
  · have := loads limit most le
    have no : ¬ x.number < limit := by omega
    simp only [no, ite_false] at this
    omega
  · have same : load limit most 0 heap.regions = load x.number most 0 heap.regions :=
      load_between (fun b m le => by
        have := older b (among b m (by omega))
        omega) (by omega)
    have := loads x.number most range.1
    simp only [Nat.lt_irrefl, ite_false] at this
    have := below_mono rest (show x.number ≤ limit by omega)
    omega

theorem counts_drop (c : Counts base held ⟨heap, counted⟩) :
    Counts base held ⟨heap, counted.dropWhile fun block => heap.blocks.all (·.number ≠ block.number)⟩ := by
  induction counted with
  | nil => exact c
  | cons x rest ih =>
    simp only [List.dropWhile_cons]
    split
    · rename_i gone
      exact ih (counts_pop c fun b m => by simpa using List.all_eq_true.mp gone b m)
    · exact c

theorem counts_added (c : Counts base held m) (added : Added m.heap h' ⟨m.heap.next, bytes⟩) :
    Counts base held ⟨h', ⟨m.heap.next, bytes⟩ :: m.counted⟩ := by
  have next := added.next
  have later := c.later
  refine ⟨added.fine, by simp only; omega, fun b m' le => ?_, ?_, fun b m' => ?_, fun limit most le => ?_⟩
  · rcases added.blocks b m' with old | new
    · exact List.mem_cons_of_mem _ (c.blocks b old le)
    · rw [new]; exact List.mem_cons_self ..
  · exact List.pairwise_cons.mpr ⟨fun b m' => (c.range b m').2, c.order⟩
  · rcases List.mem_cons.mp m' with rfl | m'
    · simp only; omega
    · have := c.range b m'; simp only; omega
  · have := added.loads limit most
    have := c.loads limit most le
    simp only [below] at *
    omega

theorem counts_kept (c : Counts base held m) (kept : Kept m.heap h') : Counts base held ⟨h', m.counted⟩ :=
  ⟨kept.fine, by simp only [kept.next]; exact c.later, fun b m' le => c.blocks b (kept.blocks b m') le, c.order,
    fun b m' => by simp only [kept.next]; exact c.range b m',
    fun limit most le => Nat.le_trans (kept.loads limit most) (c.loads limit most le)⟩

theorem next_added {m : Moment} {call : Call} (run : call.run m.heap = (some address, h')) : m.next call =
    ⟨h', (⟨m.heap.next, call.bytes⟩ :: m.counted).dropWhile fun block => h'.blocks.all (·.number ≠ block.number)⟩ := by
  simp only [Moment.next, run, Option.isSome_some, ite_true]

theorem next_kept {m : Moment} {call : Call} (run : call.run m.heap = (none, h')) : m.next call =
    ⟨h', m.counted.dropWhile fun block => h'.blocks.all (·.number ≠ block.number)⟩ := by
  simp only [Moment.next, run, Option.isSome_none, Bool.false_eq_true, ite_false]

theorem counts_next (c : Counts base held m) (call : Call) : Counts base held (m.next call) := by
  rcases run_facts c.fine call with ⟨address, h', run, added, _⟩ | ⟨h', run, kept⟩
  · rw [next_added run]; exact counts_drop (counts_added c added)
  · rw [next_kept run]; exact counts_drop (counts_kept c kept)

theorem next_first {m : Moment} (fine : Fine m.heap) (call : Call) : (m.next call).heap.first = m.heap.first := by
  rcases run_facts fine call with ⟨address, h', run, added, _⟩ | ⟨h', run, kept⟩
  · rw [next_added run]; exact added.first
  · rw [next_kept run]; exact kept.first

theorem counts_after (c : Counts base held m) (calls : List Call) :
    Counts base held (m.after calls) ∧ (m.after calls).heap.first = m.heap.first := by
  induction calls generalizing m with
  | nil => exact ⟨c, rfl⟩
  | cons call rest ih =>
    have ⟨counts, first⟩ := ih (counts_next c call)
    exact ⟨counts, first.trans (next_first c.fine call)⟩

theorem new_facts (new : New m) : Counts 0 (fun _ => 28) m ∧ m.heap.finish = m.heap.first + 48 ∧ m.sum = 0 ∧
    m.heap.first ≤ firstAddress := by
  obtain ⟨first, sixteen, small, rfl⟩ := new
  have finish : (fresh first memory).finish = first + 48 := by simp only [Heap.finish, fresh, total]
  have aligned : shift (first + 16) = 12 := by simp only [shift]; omega
  refine ⟨⟨⟨by simp only [fresh]; omega, rfl, ?_, ?_, rfl⟩, Nat.le_refl _, fun _ m => (nomatch m), List.Pairwise.nil,
    fun _ m => (nomatch m), fun limit most _ => ?_⟩, finish, rfl, small⟩
  · simp only [finish]
    simp only [firstAddress] at small
    simp only [memory]
    omega
  · refine ⟨⟨by simp only, by simp only; omega, ?_⟩, ⟨by simp only, by simp only; omega, rfl, by simp only [fresh]; omega⟩, trivial⟩
    simp only [fresh, aligned]
    omega
  · simp only [fresh, load, below]
    omega

theorem kept_first {heap : Heap} (own : block ∈ heap.blocks) :
    (block :: rest).dropWhile (fun block => heap.blocks.all (·.number ≠ block.number)) = block :: rest := by
  rw [List.dropWhile_cons]
  split
  · rename_i gone
    have := List.all_eq_true.mp gone block own
    simp at this
  · rfl

theorem sum_le_peak (m : Moment) (calls : List Call) : m.sum ≤ m.peak calls := by
  cases calls with
  | nil => exact Nat.le_refl _
  | cons call rest => exact Nat.le_max_left ..

theorem next_finish (c : Counts 0 (fun _ => 28) m) (call : Call) :
    (m.next call).heap.finish ≤ max m.heap.finish (m.heap.first + 128 + (m.next call).sum) := by
  rcases run_facts c.fine call with ⟨address, h', run, added, short, _⟩ | ⟨h', run, kept⟩
  · rw [next_added run, kept_first added.own]
    rcases short with same | ⟨most, less⟩
    · simp only [same]; omega
    · have := c.loads m.heap.next most (Nat.zero_le _)
      have := below_le m.heap.next m.counted
      simp only [Moment.sum, List.map_cons, List.sum_cons]
      simp only [sumOf] at this
      omega
  · rw [next_kept run]
    simp only [kept.finish]
    omega

theorem cost_facts (c : Counts 0 (fun _ => 28) m) (calls : List Call) (more : Nat)
    (known : m.heap.finish ≤ m.heap.first + 128 + more) :
    (m.after calls).heap.finish ≤ m.heap.first + 128 + max more (m.peak calls) := by
  induction calls generalizing m more with
  | nil => simp only [Moment.after, List.foldl_nil]; omega
  | cons call rest ih =>
    have first := next_first c.fine call
    have finish := next_finish c call
    have later := ih (counts_next c call) (max more (m.next call).sum) (by rw [first]; omega)
    have := sum_le_peak (m.next call) rest
    rw [first] at later
    simp only [Moment.peak]
    refine Nat.le_trans later ?_
    omega

/- ---- What is over ---- -/

/-- The newest block that counts is in the heap. -/
def Top (m : Moment) : Prop := ∀ b rest, m.counted = b :: rest → ∃ x ∈ m.heap.blocks, x.number = b.number

theorem drop_first {p : Block → Bool} (l : List Block) (h : l.dropWhile p = b :: rest) : p b = false := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.dropWhile_cons] at h
    split at h
    · exact ih h
    · rename_i no
      cases h
      simpa using no

theorem next_top (m : Moment) (call : Call) : Top (m.next call) := by
  have drop : ∀ (heap : Heap) (l : List Block), Top ⟨heap, l.dropWhile fun block => heap.blocks.all (·.number ≠ block.number)⟩ := by
    intro heap l b rest h
    have := drop_first l h
    simp only [List.all_eq_false] at this
    obtain ⟨x, m, e⟩ := this
    exact ⟨x, m, by simpa using e⟩
  rcases h : call.run m.heap with ⟨answer, h'⟩
  cases answer with
  | some address => rw [next_added h]; exact drop _ _
  | none => rw [next_kept h]; exact drop _ _

/-- Only newer blocks were added to `old` since a moment, and some of its newest ones are
    gone. -/
def Since (base : Nat) (old l : List Block) : Prop :=
  ∃ new rest, l = new ++ rest ∧ rest <:+ old ∧ ∀ b ∈ new, base ≤ b.number

theorem drop_since (p : Block → Bool) (h : Since base old l) : Since base old (l.dropWhile p) := by
  obtain ⟨new, rest, rfl, suffix, later⟩ := h
  induction new with
  | nil => exact ⟨[], rest.dropWhile p, rfl, (List.dropWhile_suffix p).trans suffix, fun _ m => by cases m⟩
  | cons x new ih =>
    rw [List.cons_append, List.dropWhile_cons]
    split
    · exact ih fun b m => later b (List.mem_cons_of_mem _ m)
    · exact ⟨x :: new, rest, rfl, suffix, later⟩

theorem next_since (c : Counts from_ held m) (since : Since base old m.counted) (le : base ≤ m.heap.next) (call : Call) :
    Since base old (m.next call).counted ∧ base ≤ (m.next call).heap.next := by
  rcases run_facts c.fine call with ⟨address, h', run, added, _⟩ | ⟨h', run, kept⟩
  · rw [next_added run]
    refine ⟨drop_since _ ?_, by simp only [added.next]; omega⟩
    obtain ⟨new, rest, same, suffix, later⟩ := since
    refine ⟨⟨m.heap.next, call.bytes⟩ :: new, rest, by rw [same]; rfl, suffix, fun b m' => ?_⟩
    rcases List.mem_cons.mp m' with rfl | m'
    · exact le
    · exact later b m'
  · rw [next_kept run]
    exact ⟨drop_since _ since, by simp only [kept.next]; exact le⟩

theorem after_since (c : Counts from_ held m) (since : Since base old m.counted) (le : base ≤ m.heap.next)
    (calls : List Call) : Since base old (m.after calls).counted := by
  induction calls generalizing m with
  | nil => exact since
  | cons call rest ih =>
    have ⟨since, le⟩ := next_since c since le call
    exact ih (counts_next c call) since le

theorem after_top (m : Moment) (call : Call) (rest : List Call) : Top (m.after (call :: rest)) := by
  induction rest generalizing m call with
  | nil => exact next_top m call
  | cons next rest ih => exact ih (m.next call) next

theorem allocation : Allocation where
  own := by
    intro start calls call address new before after answer
    have ⟨counts, _⟩ := counts_after (new_facts new).1 calls
    rcases run_facts counts.fine call with ⟨a, h', run, _, _, eight, part, at_, owner⟩ | ⟨h', run, _⟩
    · have same : a = address := by
        have : (call.run before).1 = some a := by rw [run]
        rw [answer] at this
        exact (Option.some.inj this).symm
      subst same
      refine ⟨eight, part, ?_, owner⟩
      have : after = h' := by simp only [after, before, run]
      rw [this]
      exact at_
    · rw [show call.run before = _ from run] at answer
      cases answer
  room := by
    intro start calls new part inside block owner
    have ⟨counts, _⟩ := counts_after (new_facts new).1 calls
    obtain ⟨a, b, same⟩ := List.append_of_mem inside
    have sound := counts.fine.sound
    rw [same] at sound
    have own := ((sound_append _ _).mp sound).2.1.2.2
    rcases part with ⟨size, _ | t | held⟩ <;> simp [Region.block] at owner
    subst owner
    exact own.2.1
  inside := fun _ calls new => (counts_after (new_facts new).1 calls).1.fine.inside
  cost := by
    intro start calls new
    have ⟨counts, finish, _, _⟩ := new_facts new
    have := cost_facts counts calls 0 (by omega)
    omega
  over := by
    intro start earlier later new before now blocks
    have ⟨counts, _⟩ := counts_after (new_facts new).1 earlier
    have since : Since before.heap.next before.counted now.counted :=
      after_since counts ⟨[], before.counted, rfl, List.suffix_refl _, fun _ m => by cases m⟩ (Nat.le_refl _) later
    cases later with
    | nil => exact Nat.le_refl _
    | cons call rest =>
      obtain ⟨newer, older, same, ⟨gone, suffix⟩, numbers⟩ := since
      have none : newer = [] := by
        cases newer with
        | nil => rfl
        | cons b newer =>
          obtain ⟨x, m, e⟩ := after_top before call rest b (newer ++ older) same
          have := blocks x m
          have := numbers b (List.mem_cons_self ..)
          omega
      rw [none, List.nil_append] at same
      simp only [Moment.sum]
      rw [same, ← suffix, List.map_append, List.sum_append]
      exact Nat.le_add_left ..

/- ---- 64 MiB are enough ---- -/

theorem held_facts (l : List Region) (none : l.any isSystem = false) (limit most run : Nat) : load limit most run l ≤
    ((l.filterMap Region.block).map Block.bytes).sum + (l.filterMap Region.block).length * (40 + most) := by
  induction l generalizing run with
  | nil => exact Nat.zero_le _
  | cons r rest ih =>
    simp only [List.any_cons, Bool.or_eq_false_iff] at none
    have ih := fun run => ih none.2 run
    rcases r with ⟨size, _ | t | held⟩
    · simp [isSystem] at none
    · simp only [load, List.filterMap_cons, Region.block]
      exact ih _
    · simp only [load, List.filterMap_cons, Region.block, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
        Nat.one_mul]
      split
      · have := ih 0
        omega
      · have := ih (run + size)
        omega

/-- The numbers in the rules are natural numbers. -/
theorem needs_is (stage : Stage Nat) : stage.needs = firstAddress + 128 + bytesOf stage.left +
    numberOf stage.left * (stage.largest + 56) + stage.most := rfl

theorem enough_facts (fits : stage.needs ≤ memory) : Enough stage := by
  intro start calls bytes begins now
  obtain ⟨⟨m0, calls0, new, same⟩, count, sum⟩ := begins
  have ⟨counts0, _, _, first0⟩ := new_facts new
  have ⟨counts1, first1⟩ := counts_after counts0 calls0
  have fine : Fine start.heap := by rw [same]; exact counts1.fine
  have first2 : start.heap.first ≤ firstAddress := by rw [same]; simp only; omega
  have old : ∀ b ∈ start.heap.blocks, b.number < start.heap.next := fun b m => by
    obtain ⟨r, m, e⟩ := List.mem_filterMap.mp m
    obtain ⟨a, c, regions⟩ := List.append_of_mem m
    have sound := fine.sound
    rw [regions] at sound
    have own := ((sound_append _ _).mp sound).2.1.2.2
    rcases r with ⟨size, _ | t | held⟩ <;> simp [Region.block] at e
    subst e
    exact own.1
  have none : start.counted = [] := by rw [same]
  have counts2 : Counts start.heap.next (fun most => load start.heap.next most 0 start.heap.regions) start := by
    refine ⟨fine, Nat.le_refl _, fun b m le => ?_, by rw [none]; exact .nil, fun b m => (by rw [none] at m; cases m),
      fun limit most le => ?_⟩
    · have := old b m; omega
    · refine Nat.le_trans (Nat.le_of_eq (load_between (fun b m le => ?_) le)) (Nat.le_add_right ..)
      have := old b m; omega
  have ⟨counts, first⟩ := counts_after counts2 calls
  -- What is left from the stage before
  have held : ∀ most, load start.heap.next most 0 start.heap.regions ≤
      28 + bytesOf stage.left + numberOf stage.left * (40 + most) := by
    intro most
    have system := fine.system
    simp only [Heap.blocks] at count sum
    cases regions : start.heap.regions with
    | nil => rw [regions] at system; cases system
    | cons r rest =>
      rw [regions] at system count sum
      simp only [onlyFirst, Bool.and_eq_true, Bool.not_eq_true'] at system
      rcases r with ⟨size, _ | t | held⟩ <;> simp only [isSystem, Bool.false_eq_true, false_and] at system
      have := held_facts rest system.2 start.heap.next most 0
      simp only [List.filterMap_cons, Region.block] at count sum
      have := Nat.mul_le_mul_right (40 + most) count
      simp only [load]
      omega
  have fail (align) (known : Known align) (room : now.sum + bytes + 32 + align ≤ stage.most) (large : bytes + align ≤ stage.largest + 8) :
      ¬ memory < now.heap.first + load now.heap.next (payload bytes + align) 0 now.heap.regions + payload bytes + align + 71 := by
    have few : 8 ≤ align ∧ align ≤ 16 := by rcases known with rfl | rfl <;> decide
    have loads : load now.heap.next (payload bytes + align) 0 now.heap.regions ≤
        load start.heap.next (payload bytes + align) 0 start.heap.regions + below now.heap.next now.counted :=
      counts.loads now.heap.next (payload bytes + align) counts.later
    have := held (payload bytes + align)
    have := below_le now.heap.next now.counted
    have ⟨_, _, _, tight⟩ := payload_facts bytes
    have := Nat.mul_le_mul_left (numberOf stage.left) (show 40 + (payload bytes + align) ≤ stage.largest + 56 by omega)
    rw [needs_is] at fits
    have : now.heap.first = start.heap.first := first
    have : now.sum = sumOf now.counted := rfl
    omega
  have gets (align) (known : Known align) (room : now.sum + bytes + 32 + align ≤ stage.most) (large : bytes + align ≤ stage.largest + 8) :
      (now.heap.request align bytes).1 ≠ Option.none := by
    rcases request_facts counts.fine known bytes with ⟨_, _, run, _⟩ | ⟨_, run, _, _, why⟩
    · rw [show now.heap.request align bytes = _ from run]
      exact fun h => by cases h
    · exact absurd why (fail align known room large)
  refine ⟨fun room large => ⟨gets 8 (.inl rfl) (by omega) (by omega), ?_⟩, fun room large => gets 16 (.inr rfl) (by omega) (by omega)⟩
  · intro address has
    rcases reallocate_facts counts.fine address bytes with ⟨_, _, run, _⟩ | ⟨_, run, _, _, why⟩
    · rw [show now.heap.reallocate address bytes = _ from run]
      exact fun h => by cases h
    · exact absurd (why has) (fail 8 (.inl rfl) (by omega) (by omega))

theorem not_any : ¬ Enough ⟨[], [⟨[⟨1, memory⟩], []⟩]⟩ := by
  intro enough
  have new : New ⟨fresh 0 memory, []⟩ := ⟨0, rfl, Nat.zero_le _, rfl⟩
  have fine := (new_facts new).1.fine
  have ⟨answer, _⟩ := (enough ⟨fresh 0 memory, []⟩ [] memory
    ⟨⟨_, [], new, rfl⟩, Nat.zero_le _, Nat.zero_le _⟩).1 (Nat.le_of_eq (by rfl)) (Nat.le_of_eq (by rfl))
  rcases request_facts fine (.inl rfl) memory with ⟨_, h', _, added, _, ⟨_, part, at_, owner⟩, _⟩ | ⟨_, run, _⟩
  · obtain ⟨a, b, regions, _⟩ := split_at at_
    have sound := added.fine.sound
    rw [regions] at sound
    have own := ((sound_append _ _).mp sound).2.1.2.2
    have inside := added.fine.inside
    simp only [Heap.finish, regions, total_append, total] at inside
    rcases part with ⟨size, _ | t | held⟩ <;> simp [Region.block] at owner
    subst owner
    have := own.2.1
    simp only at this inside
    omega
  · exact answer (by rw [show (Moment.after ⟨fresh 0 memory, []⟩ []).heap.request 8 memory = _ from run])

end Kotsubu.Proofs
