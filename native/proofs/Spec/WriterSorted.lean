import Spec.WriterFollowed

/-! # The sort for the lengths of codes loses no symbol

`SortUses.run` is the C function sort_uses() in native/vp8l-writer.c. Its list has every symbol, for any number of
them. If there are more than 24, it counts how many have about the same number of uses, and then each symbol has a
place of its own. -/

namespace Kotsubu.Spec.Writer.Followed

/-- How many of the first n numbers are x -/
def tally (z : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => tally z x n + if z n = x then 1 else 0

/-- How many of the first n numbers are below x -/
def below (z : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | x + 1 => below z n x + tally z x n

theorem tally_le (z : Nat → Nat) (x : Nat) {m n : Nat} (h : m ≤ n) : tally z x m ≤ tally z x n := by
  induction n with
  | zero => have : m = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact Nat.le_refl _
    · have := ih (by omega)
      simp only [tally]; omega

theorem tally_less {z : Nat → Nat} {x j n : Nat} (h : j < n) (is : z j = x) : tally z x j < tally z x n := by
  have := tally_le z x (show j + 1 ≤ n by omega)
  simp only [tally, is, ite_true] at this
  omega

theorem below_le (z : Nat → Nat) (n : Nat) {x y : Nat} (h : x ≤ y) : below z n x ≤ below z n y := by
  induction y with
  | zero => have : x = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ y ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | h
    · exact Nat.le_refl _
    · have := ih (by omega)
      simp only [below]; omega

theorem below_step (z : Nat → Nat) (n x : Nat) : below z (n + 1) x = below z n x + if z n < x then 1 else 0 := by
  induction x with
  | zero => simp [below]
  | succ x ih =>
    simp only [below, tally, ih]
    split <;> split <;> split <;> omega

/-- If all numbers are below x, all of them are counted. -/
theorem below_all {z : Nat → Nat} {n x : Nat} (h : ∀ j < n, z j < x) : below z n x = n := by
  induction n with
  | zero =>
    clear h
    induction x with
    | zero => rfl
    | succ x ih => simp [below, tally, ih]
  | succ n ih => rw [below_step, ih fun j hj => h j (by omega), ite_eq_left (h n (by omega))]

/-- The place of symbol j: behind all with smaller numbers, and behind the same ones in front of it -/
def slot (z : Nat → Nat) (n j : Nat) : Nat := below z n (z j) + tally z (z j) j

theorem slot_inside {z : Nat → Nat} {n j : Nat} (h : j < n) : slot z n j < below z n (z j + 1) := by
  have := tally_less h (rfl : z j = z j)
  simp only [slot, below]; omega

theorem slot_other {z : Nat → Nat} {n i j : Nat} (hi : i < n) (hj : j < i) : slot z n j ≠ slot z n i := by
  have a := slot_inside (z := z) (show j < n by omega)
  have b := slot_inside (z := z) hi
  rcases Nat.lt_trichotomy (z j) (z i) with l | e | g
  · have := below_le z n (show z j + 1 ≤ z i by omega)
    simp only [slot] at *; omega
  · have := tally_less hj e
    simp only [slot, e] at *; omega
  · have := below_le z n (show z i + 1 ≤ z j by omega)
    simp only [slot] at *; omega

theorem sizeOf_small {x : Nat} (h : x < 2 ^ 32) : sizeOf x < 512 := by
  have big : (x ||| 1) < 2 ^ 32 := Nat.or_lt_two_pow h (by decide)
  have some : x ||| 1 ≠ 0 := by
    intro e
    have : 1 ≤ x ||| 1 := Nat.right_le_or
    omega
  have l : Nat.log2 (x ||| 1) < 32 := (Nat.log2_lt some).mpr big
  generalize e : Nat.log2 (x ||| 1) = n at l
  simp only [sizeOf, e]
  have a : (((31 : Int) - (31 - (n : Int))) * 2 ^ 4 % 2 ^ 32).toNat = 16 * n := by omega
  rw [a]
  have low : ∀ y, y &&& 15 < 2 ^ 9 := fun y => Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact Nat.or_lt_two_pow (n := 9) (by omega) (low _)

/-- The code keeps an index inside of a table with this room. That changes nothing. -/
theorem masked_int {x : Nat} {room : Int} (rooms : room = 32 ∨ room = 2048) (h : (x : Int) < room) :
    Int.bmod ((((((x : Nat) : Int) % 2 ^ 32).toNat &&& ((room - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32) = x := by
  have a : ((x : Int) % 2 ^ 32).toNat = x := by omega
  have b : x &&& ((room - 1) % 2 ^ 32).toNat = x := by
    rcases rooms with rfl | rfl
    · exact (Nat.and_two_pow_sub_one_eq_mod x 5).trans (Nat.mod_eq_of_lt (by omega))
    · exact (Nat.and_two_pow_sub_one_eq_mod x 11).trans (Nat.mod_eq_of_lt (by omega))
  rw [a, b, Int.bmod_def]
  split <;> omega

theorem masked {x : Nat} {room : Int} (rooms : room = 32 ∨ room = 2048) (h : (x : Int) < room) :
    (Int.bmod ((((((x : Nat) : Int) % 2 ^ 32).toNat &&& ((room - 1) % 2 ^ 32).toNat) : Nat) : Int) (2 ^ 32)).toNat = x := by
  rw [masked_int rooms h, Int.toNat_natCast]

/-- The list has each of the first n symbols, and nothing else. -/
def Has (order : Nat → Nat) (n : Nat) : Prop := (∀ j < n, ∃ p < n, order p = j) ∧ ∀ p < n, order p < n

namespace SortUses

/-- What the arguments are, and stay -/
structure Fine (s : State) : Prop where
  rooms : s.room = 32 ∨ s.room = 2048
  two : 2 ≤ s.n
  fits : s.n ≤ s.room
  most : s.n ≤ 1304
  uses : ∀ i < s.n.toNat, s.uses i < 2 ^ 32

/-- The first loop counts. -/
structure Counted (a s : State) : Prop where
  same : s.uses = a.uses ∧ s.n = a.n ∧ s.room = a.room
  low : 0 ≤ s.i
  high : s.i ≤ s.n
  place : ∀ x, s.place x = tally (fun j => sizeOf (s.uses j)) x s.i.toNat
  most : s.most < 512 ∧ ∀ j < s.i.toNat, sizeOf (s.uses j) ≤ s.most

/-- The second one finds where the symbols of each size begin. -/
structure Placed (a s : State) : Prop where
  same : s.uses = a.uses ∧ s.n = a.n ∧ s.room = a.room
  most : s.most < 512 ∧ ∀ j < s.n.toNat, sizeOf (s.uses j) ≤ s.most
  size : s.size ≤ s.most + 1
  next : s.next = below (fun j => sizeOf (s.uses j)) s.n.toNat s.size
  before : ∀ x < s.size, s.place x = below (fun j => sizeOf (s.uses j)) s.n.toNat x
  behind : ∀ x, s.size ≤ x → s.place x = tally (fun j => sizeOf (s.uses j)) x s.n.toNat

/-- The third one gives each symbol its place. -/
structure Given (a s : State) : Prop where
  same : s.uses = a.uses ∧ s.n = a.n ∧ s.room = a.room
  low : 0 ≤ s.i
  high : s.i ≤ s.n
  place : ∀ j < s.n.toNat, s.place (sizeOf (s.uses j)) =
    below (fun j => sizeOf (s.uses j)) s.n.toNat (sizeOf (s.uses j)) + tally (fun j => sizeOf (s.uses j)) (sizeOf (s.uses j)) s.i.toNat
  order : ∀ j < s.i.toNat, s.order (slot (fun j => sizeOf (s.uses j)) s.n.toNat j) = j

theorem tally_bound (z : Nat → Nat) (x n : Nat) : tally z x n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih => simp only [tally]; split <;> omega

theorem below_bound (z : Nat → Nat) (n x : Nat) : below z n x ≤ n := by
  induction n with
  | zero => induction x with
    | zero => exact Nat.le_refl _
    | succ x ih => simp only [below, tally]; omega
  | succ n ih => rw [below_step]; split <;> omega

/-- n different places below n are all places below n. -/
theorem all_places : ∀ {n : Nat} (f : Nat → Nat), (∀ j < n, f j < n) → (∀ i < n, ∀ j < i, f j ≠ f i) → ∀ p < n, ∃ j < n, f j = p := by
  intro n
  induction n with
  | zero => intro f _ _ p hp; omega
  | succ n ih =>
    intro f inside other p hp
    have last := inside n (by omega)
    -- Whatever had the last place gets that of the last one.
    have ih := ih (fun j => if f j = n then f n else f j) (by
      intro j hj
      have a := inside j (by omega)
      have b := other n (by omega) j hj
      (try simp only); split <;> omega) (by
      intro i hi j hj
      have a := other i (by omega) j hj
      have b := other n (by omega) i hi
      have c := other n (by omega) j (by omega)
      (try simp only); split <;> split <;> omega)
    by_cases q : p = f n
    · exact ⟨n, by omega, q.symm⟩
    by_cases l : p = n
    · obtain ⟨j, hj, e⟩ := ih (f n) (by omega)
      have c := other n (by omega) j hj
      (try simp only at e)
      split at e
      · exact ⟨j, by omega, by omega⟩
      · exact absurd e c
    · obtain ⟨j, hj, e⟩ := ih p (by omega)
      (try simp only at e)
      split at e
      · exact absurd e.symm q
      · exact ⟨j, by omega, e⟩

theorem has_of_given {a s : State} (fine : Fine a) (g : Given a s) (done : s.i = s.n) : Has s.order a.n.toNat := by
  obtain ⟨⟨u, n, r⟩, _, _, _, order⟩ := g
  have small : ∀ j < s.n.toNat, (fun j => sizeOf (s.uses j)) j < 512 := fun j hj => sizeOf_small (u ▸ fine.uses j (by omega))
  have inside : ∀ j < s.n.toNat, slot (fun j => sizeOf (s.uses j)) s.n.toNat j < s.n.toNat := by
    intro j hj
    have a := slot_inside (z := fun j => sizeOf (s.uses j)) hj
    have b := below_bound (fun j => sizeOf (s.uses j)) s.n.toNat (sizeOf (s.uses j) + 1)
    omega
  rw [done] at order
  rw [← n]
  refine ⟨fun j hj => ⟨_, inside j hj, order j hj⟩, ?_⟩
  intro p hp
  obtain ⟨j, hj, e⟩ := all_places _ inside (fun i hi j hj => slot_other hi hj) p hp
  rw [← e, order j hj]
  exact hj

/-- Sorting a few: each symbol is in the list, but not at the place k, which is free. -/
structure Few (a s : State) : Prop where
  same : s.uses = a.uses ∧ s.n = a.n ∧ s.room = a.room
  low : 0 ≤ s.i
  high : s.i ≤ s.n
  has : Has s.order s.i.toNat

structure Hole (a s : State) (i : Int) : Prop where
  same : s.uses = a.uses ∧ s.n = a.n ∧ s.room = a.room
  now : s.i = i
  low : 0 ≤ s.k
  high : s.k ≤ i
  has : ∀ j < i.toNat, ∃ p, p ≤ i.toNat ∧ p ≠ s.k.toNat ∧ s.order p = j
  only : ∀ p, p ≤ i.toNat → p ≠ s.k.toNat → s.order p < i.toNat

theorem few {a : State} (fine : Fine a) (small : a.n ≤ 24) (fuel : Nat) (enough : 2000 ≤ fuel) : Has (run fuel a).order a.n.toNat := by
  obtain ⟨rooms, two, fits, most, uses⟩ := fine
  simp only [run, small, decide_true, ite_true]
  refine (fun h => ?_) (loop_keeps (more := more1) (step := step1 fuel) (Few a) (fun s => (s.n - s.i).toNat) ?_ fuel { a with i := 0 } ?_ ?_)
  · obtain ⟨⟨⟨_, n, _⟩, _, high, has⟩, stop⟩ := h
    simp only [more1, decide_eq_false_iff_not] at stop
    have e : (_ : Int) = _ := Int.le_antisymm high (by omega)
    rw [e, n] at has
    exact has
  · intro s f more
    obtain ⟨same, low, high, has⟩ := f
    simp only [more1, decide_eq_true_eq] at more
    simp only [step1]
    have inner := loop_keeps (Hole a · s.i) (fun s => s.k.toNat) (more := more2) (step := step2 fuel) (by
        intro t h m
        obtain ⟨same, now, low, high, has, only⟩ := h
        simp only [more2, Bool.and_eq_true, decide_eq_true_eq] at m
        simp only [step2]
        refine ⟨⟨same, now, by (try simp only); omega, by (try simp only); omega, ?_, ?_⟩, by (try simp only); omega⟩
        · intro j hj
          obtain ⟨p, hp, ne, e⟩ := has j hj
          by_cases q : p = (t.k - 1).toNat
          · exact ⟨t.k.toNat, by omega, by (try simp only); omega, by simp only [ite_true]; rw [← q, e]⟩
          · exact ⟨p, hp, by (try simp only); omega, by simp only [ne, ite_false]; exact e⟩
        · intro p hp ne
          simp only at ne ⊢
          split
          · exact only _ (by omega) (by omega)
          · exact only p hp (by assumption)) fuel
      { s with now := s.uses s.i.toNat, k := s.i }
      ⟨same, rfl, low, by (try simp only); omega, fun j hj => by
          obtain ⟨p, hp, e⟩ := has.1 j hj
          exact ⟨p, by omega, by (try simp only); omega, e⟩, fun p hp ne => by
          simp only at ne ⊢
          exact has.2 p (by omega)⟩
      (by (try simp only); omega)
    generalize loop fuel more2 (step2 fuel) _ = t at inner ⊢
    obtain ⟨⟨same', now, low', high', has', only⟩, _⟩ := inner
    have i16 : (t.i % 2 ^ 16).toNat = s.i.toNat := by have := same.2.1; omega
    have up : (t.i + 1).toNat = s.i.toNat + 1 := by omega
    refine ⟨⟨same', by (try simp only); omega, by (try simp only); have := same.2.1; have := same'.2.1; omega, ?_⟩, by (try simp only); have := same.2.1; have := same'.2.1; omega⟩
    simp only [up]
    constructor
    · intro j hj
      by_cases q : j = s.i.toNat
      · exact ⟨t.k.toNat, by omega, by simp only [ite_true]; omega⟩
      · obtain ⟨p, hp, ne, e⟩ := has' j (by omega)
        exact ⟨p, by omega, by simp only [ne, ite_false]; exact e⟩
    · intro p hp
      simp only
      split
      · omega
      · have := only p (by omega) (by assumption); omega
  · exact ⟨⟨rfl, rfl, rfl⟩, by simp, by (try simp only); omega, ⟨fun j hj => by simp at hj, fun p hp => by simp at hp⟩⟩
  · simp only; omega

theorem many {a : State} (fine : Fine a) (large : ¬ a.n ≤ 24) (fuel : Nat) (enough : 2000 ≤ fuel) : Has (run fuel a).order a.n.toNat := by
  have fine' := fine
  obtain ⟨rooms, two, fits, most, uses⟩ := fine
  have small : ∀ i < a.n.toNat, sizeOf (a.uses i) < 512 := fun i hi => sizeOf_small (uses i hi)
  simp only [run, large, decide_false, Bool.false_eq_true, ite_false]
  -- Count.
  have one := loop_keeps (Counted a) (fun s => (s.n - s.i).toNat) (more := more3) (step := step3 fuel) (by
      intro s c m
      obtain ⟨same, low, high, place, mo⟩ := c
      simp only [more3, decide_eq_true_eq] at m
      simp only [step3]
      have up : (s.i + 1).toNat = s.i.toNat + 1 := by omega
      have sz : sizeOf (s.uses s.i.toNat) < 512 := by rw [same.1]; exact small _ (by have := same.2.1; omega)
      refine ⟨⟨same, by (try simp only); omega, by (try simp only); omega, ?_, ?_⟩, by (try simp only); omega⟩
      · intro x
        have b := tally_bound (fun j => sizeOf (s.uses j)) x s.i.toNat
        have nn := same.2.1
        simp only [up, tally, place]
        by_cases q : x = sizeOf (s.uses s.i.toNat)
        · subst q; simp only [ite_true]; omega
        · simp only [q, Ne.symm q, ite_false, Nat.add_zero]
      · simp only [up, decide_eq_true_eq]
        refine ⟨by split <;> omega, ?_⟩
        intro j hj
        by_cases q : j = s.i.toNat
        · subst q; split <;> omega
        · have := mo.2 j (by omega); split <;> omega) fuel
    { a with place := fun _ => 0, most := 0, i := 0 }
    ⟨⟨rfl, rfl, rfl⟩, by simp, by (try simp only); omega, fun x => by simp [tally], by simp, fun j hj => by simp at hj⟩
    (by (try simp only); omega)
  generalize loop fuel more3 (step3 fuel) _ = b at one ⊢
  obtain ⟨⟨sameB, lowB, highB, placeB, mostB⟩, stopB⟩ := one
  simp only [more3, decide_eq_false_iff_not] at stopB
  have endB : b.i = b.n := by omega
  rw [endB] at placeB mostB
  have nB : b.n.toNat ≤ 1304 := by have := sameB.2.1; omega
  -- Find where each size begins.
  have two' := loop_keeps (Placed a) (fun s => s.most + 1 - s.size) (more := more4) (step := step4 fuel) (by
      intro s c m
      obtain ⟨same, mo, size, next, before, behind⟩ := c
      simp only [more4, decide_eq_true_eq] at m
      simp only [step4]
      have nn := same.2.1
      have b1 := below_bound (fun j => sizeOf (s.uses j)) s.n.toNat s.size
      have b2 := below_bound (fun j => sizeOf (s.uses j)) s.n.toNat (s.size + 1)
      have up : (s.size + 1) % 2 ^ 32 = s.size + 1 := by omega
      have here := behind s.size (Nat.le_refl _)
      refine ⟨⟨same, mo, by simp only [up]; omega, ?_, ?_, ?_⟩, by simp only [up]; omega⟩
      · simp only [up, here, next, below] at b2 ⊢; omega
      · intro x hx
        simp only [up] at hx ⊢
        by_cases q : x = s.size
        · subst q; simp only [ite_true, next]; omega
        · simp only [q, ite_false]; exact before x (by omega)
      · intro x hx
        simp only [up] at hx ⊢
        have q : x ≠ s.size := by omega
        simp only [q, ite_false]; exact behind x (by omega)) fuel
    { b with size := 0, next := 0 }
    ⟨sameB, mostB, by simp, by simp [below], fun x hx => by simp at hx, fun x _ => placeB x⟩
    (by (try simp only); omega)
  generalize loop fuel more4 (step4 fuel) _ = c at two' ⊢
  obtain ⟨⟨sameC, mostC, sizeC, _, beforeC, _⟩, stopC⟩ := two'
  simp only [more4, decide_eq_false_iff_not] at stopC
  -- Give each symbol its place.
  have three := loop_keeps (Given a) (fun s => (s.n - s.i).toNat) (more := more5) (step := step5 fuel) (by
      intro s g m
      obtain ⟨same, low, high, place, order⟩ := g
      simp only [more5, decide_eq_true_eq] at m
      simp only [step5]
      have nn := same.2.1
      have up : (s.i + 1).toNat = s.i.toNat + 1 := by omega
      have lt : s.i.toNat < s.n.toNat := by omega
      have here := place s.i.toNat lt
      have is : s.place (sizeOf (s.uses s.i.toNat)) = slot (fun j => sizeOf (s.uses j)) s.n.toNat s.i.toNat := here
      have inside := slot_inside (z := fun j => sizeOf (s.uses j)) lt
      have bound := below_bound (fun j => sizeOf (s.uses j)) s.n.toNat (sizeOf (s.uses s.i.toNat) + 1)
      have fit : ((s.place (sizeOf (s.uses s.i.toNat)) : Nat) : Int) < s.room := by rw [is, same.2.2]; omega
      have mask := masked (same.2.2 ▸ rooms) fit
      refine ⟨⟨same, by (try simp only); omega, by (try simp only); omega, ?_, ?_⟩, by (try simp only); omega⟩
      · intro j hj
        simp only at hj ⊢
        rw [up]
        simp only [tally]
        by_cases q : sizeOf (s.uses j) = sizeOf (s.uses s.i.toNat)
        · have small : s.place (sizeOf (s.uses s.i.toNat)) + 1 < 2 ^ 16 := by
            clear mask fit; rw [is]; omega
          simp only [q, ite_true]
          rw [Nat.mod_eq_of_lt small, here, Nat.add_assoc]
        · simp only [q, Ne.symm q, ite_false, Nat.add_zero]; exact place j hj
      · intro j hj
        simp only at hj ⊢
        rw [mask, is]
        by_cases q : j = s.i.toNat
        · subst q; simp only [ite_true]; omega
        · have ne := slot_other (z := fun j => sizeOf (s.uses j)) lt (show j < s.i.toNat by omega)
          simp only [ne, ite_false]; exact order j (by omega)) fuel
    { c with i := 0 }
    ⟨sameC, by simp, by simp only; have := sameC.2.1; omega, fun j hj => by
      have := beforeC (sizeOf (c.uses j)) (by have := mostC.2 j hj; omega)
      simpa [tally] using this, fun j hj => by simp at hj⟩
    (by simp only; have := sameC.2.1; omega)
  generalize loop fuel more5 (step5 fuel) _ = d at three ⊢
  obtain ⟨g, stopD⟩ := three
  simp only [more5, decide_eq_false_iff_not] at stopD
  exact has_of_given fine' g (by have := g.high; omega)

/-- **The sort loses no symbol**, and makes none up. -/
theorem sorts {a : State} (fine : Fine a) (fuel : Nat) (enough : 2000 ≤ fuel) : Has (run fuel a).order a.n.toNat := by
  by_cases h : a.n ≤ 24
  · exact few fine h fuel enough
  · exact many fine h fuel enough

end SortUses

end Kotsubu.Spec.Writer.Followed
