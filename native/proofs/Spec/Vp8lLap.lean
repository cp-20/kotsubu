import Spec.Vp8lRows

/-! # Sources of a lossless WebP copy

PUT_RIGHT reads before a lap at the old address. In the current lap
the source is taken from the resulting memory, so a copy may repeat
pixels from its own beginning. The unsigned subtraction in OLD_PLACE
can wrap even when all the addresses actually read are small. -/

namespace Kotsubu.Spec.Vp8l.Cache

def View.lap (b : View) := if b.gone = 0 then 0 else 1048576 * b.each
def View.place (b : View) (i lane : Nat) :=
  (b.each * ((i + 2 ^ 32 - b.gone) % 2 ^ 32) + lane) % 2 ^ 32

def View.behind (b : View) (i lane : Nat) : Prop :=
  b.lap ≠ 0 ∧ b.gone ≤ i + 1048576 ∧ i < b.gone + 4096 ∧
    (b.used + 64) * b.each ≤ (b.place i lane + b.lap) % 2 ^ 32

/-- GONE_RIGHT, PROGRESS_RIGHT and OLD_STAYS with known = out. -/
structure Stored (b : View) : Prop where
  fits : b.used ≤ b.done
  limit : b.used ≤ 2 ^ 26
  size : b.gone ≤ 2 ^ 30
  moved : b.gone ≠ 0 → 4096 ≤ b.used
  stays : ∀ i, i < b.done → ∀ lane, lane < b.each →
    (b.gone ≤ i → b.data (b.place i lane) = channel (b.note i) lane) ∧
    (b.behind i lane → b.data ((b.place i lane + b.lap) % 2 ^ 32) = channel (b.note i) lane)

/-- Pixel counts except for the byte lanes and memory offsets. -/
structure Copy (b : View) (dist count : Nat) : Prop where
  old : Stored b
  valid : 1 ≤ dist ∧ dist ≤ 1048576 - 120 ∧ dist ≤ b.done
  short : count ≤ 4096

def View.address (b : View) (k lane : Nat) := (b.used + k) * b.each + lane

variable {b : View} {dist count k lane : Nat} {after : Nat → Nat}

/-- STAYS_BEFORE and PUT_RIGHT, for a copy with a valid distance.
    In the second case the memory from before the write matters. -/
structure Put (b : View) (dist count : Nat) (after : Nat → Nat) : Prop extends Copy b dist count where
  kept : ∀ j, j < b.used * b.each → after j = b.data j
  writes : ∀ k, k < count → ∀ lane, lane < b.each →
    after (b.address k lane) =
      if dist ≤ b.used then after (b.address k lane - dist * b.each)
      else b.data (b.address k lane + (b.lap - dist * b.each))

theorem Stored.current (s : Stored b) {i : Nat} (lo : b.gone ≤ i) (hi : i < b.done)
    (byte : lane < b.each) :
    b.data (b.each * (i - b.gone) + lane) = channel (b.note i) lane := by
  have eq : b.place i lane = b.each * (i - b.gone) + lane := by
    have which : b.each = 1 ∨ b.each = 4 := by unfold View.each; split <;> simp
    have room := s.limit
    have size := s.size
    have endAt : b.done = b.gone + b.used := by have := s.fits; unfold View.gone; omega
    unfold View.place
    rcases which with h|h <;> rw [h] at byte ⊢ <;> omega
  rw [← eq]
  exact (s.stays i hi lane byte).1 lo

theorem Stored.placed (s : Stored b) {start n pos : Nat}
    (here : start ≤ b.done ∧ b.done - start ≤ b.used)
    (ready : start + n ≤ b.done) (address : pos = b.each * (b.used - (b.done - start))) :
    Placed b start n pos :=
  ⟨s.fits, here, ready, address, fun _ lo hi _ byte => s.current lo hi byte⟩

/-- All bytes needed behind the lap are at least 120 pixels in
    front of the copy in memory. This is beyond the 64 spoiled pixels,
    even when a copy crosses from one lap to the other. -/
theorem Copy.behind (copy : Copy b dist count) (far : b.used < dist)
    (lt : k < count) (byte : lane < b.each) :
    let i := b.done + k - dist
    let src := b.address k lane + (b.lap - dist * b.each)
    b.behind i lane ∧ (b.place i lane + b.lap) % 2 ^ 32 = src ∧
      (b.used + 120) * b.each ≤ src ∧ src < (1048576 + 4096) * b.each := by
  have ok := copy.valid
  have bound := copy.short
  have size := copy.old.size
  have endAt : b.done = b.gone + b.used := by have := copy.old.fits; unfold View.gone; omega
  have moved : b.gone ≠ 0 := by omega
  have which : b.each = 1 ∨ b.each = 4 := by unfold View.each; split <;> simp
  dsimp only [View.behind, View.place, View.address, View.lap]
  rw [ite_eq_right moved]
  rcases which with h|h <;> rw [h] at byte ⊢ <;> omega

theorem Put.first (r : Put b dist count after) (lt : k < count) (earlier : k < dist)
    (byte : lane < b.each) :
    after (b.address k lane) = channel (b.note (b.done + k - dist)) lane := by
  have ok := r.valid
  have endAt : b.done = b.gone + b.used := by have := r.old.fits; unfold View.gone; omega
  rw [r.writes k lt lane byte]
  split
  next near =>
    have eq : b.address k lane - dist * b.each = b.each * (b.done + k - dist - b.gone) + lane ∧
        b.address k lane - dist * b.each < b.used * b.each := by
      have which : b.each = 1 ∨ b.each = 4 := by unfold View.each; split <;> simp
      unfold View.address
      rcases which with h|h <;> rw [h] at byte ⊢ <;> omega
    rw [r.kept _ eq.2, eq.1]
    exact r.old.current (by omega) (by omega) byte
  next far =>
    obtain ⟨back, same, _⟩ := r.toCopy.behind (by omega) lt byte
    rw [← same]
    exact (r.old.stays _ (by omega) lane byte).2 back

/-- The repeated source at k is always one of the old pixels.
    No induction hypothesis about the contents of unfilled space. -/
theorem Put.byte (r : Put b dist count after) (lt : k < count) (byte : lane < b.each) :
    after (b.address k lane) = channel (b.note (b.done - dist + k % dist)) lane := by
  have ok := r.valid
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases old : k < dist
    · rw [Nat.mod_eq_of_lt old, r.first lt old byte]
      congr 2
      omega
    have prev := ih (k - dist) (by omega) (by omega)
    have near : dist ≤ b.used := by
      have size := r.short
      have moved := r.old.moved
      unfold View.gone at moved
      omega
    have eq : b.address k lane - dist * b.each = b.address (k - dist) lane := by
      have which : b.each = 1 ∨ b.each = 4 := by unfold View.each; split <;> simp
      unfold View.address
      rcases which with h|h <;> rw [h] at byte ⊢ <;> omega
    rw [r.writes k lt lane byte, ite_eq_left near, eq, prev, Nat.mod_eq_sub_mod (by omega : dist ≤ k)]

def View.repeated (b : View) (dist i : Nat) :=
  if i < b.done then b.word i else b.word (b.done - dist + (i - b.done) % dist)

/-- The pixels returned by PUT_RIGHT, in the same units as the
    program's cache. A byte-only strip stores the green channel. -/
theorem Put.output (r : Put b dist count after) (lt : k < count) :
    let word := b.repeated dist (b.done + k)
    if b.green then b.constant ||| (after (b.address k 0) <<< 8) = word
    else ∀ lane, lane < 4 → after (b.address k lane) = channel word lane := by
  dsimp only [View.repeated]
  simp only [ite_eq_right (show ¬ b.done + k < b.done by omega), Nat.add_sub_cancel_left]
  cases h : b.green with
  | true =>
    have byte := r.byte lt (show 0 < b.each by simp [View.each, h])
    simp [channel] at byte
    simp [View.word, h, byte]
  | false =>
    intro lane within
    simpa [View.word, h] using r.byte lt (show lane < b.each by simpa [View.each, h])

theorem Copy.step (r : Copy b dist count) {i : Nat} (lo : b.done ≤ i) :
    b.repeated dist i = b.repeated dist (i - dist) := by
  have ok := r.valid
  unfold View.repeated
  rw [ite_eq_right (by omega)]
  split
  · rw [Nat.mod_eq_of_lt (by omega : i - b.done < dist)]
    congr 1
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : dist ≤ i - b.done)]
    rw [show i - b.done - dist = i - dist - b.done by omega]

/-- If all sources are recent, the repeated words still occupy the
    cache slots of the prefix. This also covers hash collisions. -/
theorem Copy.recent (r : Copy b dist count) {bits first : Nat} {cache : Slots}
    (recent : Recent bits cache b.word first b.done) (within : first + dist ≤ b.done) :
    Recent bits cache (b.repeated dist) first (b.done + count) := by
  have ready : Recent bits cache (b.repeated dist) first b.done := by
    intro i lo hi
    simpa [View.repeated, hi] using recent i lo hi
  exact ready.run dist count r.valid.1 within (fun _ lo _ => r.step lo)

end Kotsubu.Spec.Vp8l.Cache
