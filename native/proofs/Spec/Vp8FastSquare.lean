import Spec.Vp8ModeBuffer

/-! # The two loads for one VP8 small square -/

namespace Kotsubu.Spec.Vp8.Places

namespace Fast

variable {data : File} {c : Coder} {b : Buffer}

/-- After k decisions, including the second load if we have reached it. -/
structure Ready (data : File) (pos bit k : Nat) (c : Coder) (b : Buffer) : Prop where
  good : c.good
  holds : Holds data c b
  room : pos + 8 ≤ data.size
  low : pos ≤ b.pos
  high : b.pos ≤ pos + if k < 4 then 4 else 8
  moved : c.bit ≤ bit + 7 * k
  left : c.bit + (24 - 7 * (k % 4)) ≤ 8 * b.pos

variable {pos bit k : Nat}

theorem start (g : c.good) (h : Holds data c b) (room : b.pos + 8 ≤ data.size) :
    Ready data b.pos c.bit 0 c (moreBits data b) := by
  obtain ⟨h, left, lo, hi⟩ := more g h (by omega)
  exact ⟨g, h, room, lo, hi, Nat.le_refl _, left⟩

theorem Ready.next (ok : Ready data pos bit k c b) (hk : k < 7) {p : Array Nat}
    (sz : p.size = 9) (hp : ∀ v ∈ p, v < 256) (i : Nat) (hi : i < 9) :
    ∃ v next last, bool data p[i]! c = (v, next) ∧ bufferedBool (packedProbs p i) b = (v, last) ∧
      Ready data pos bit (k + 1) next (if k = 3 then moreBits data last else last) := by
  rw [packed sz hp i hi]
  obtain ⟨g, h, room, lo, high, moved, left⟩ := ok
  obtain ⟨v, next, last, ref, act, gn, _, lim, same, range, fits, short⟩ :=
    decision _ (Updates.entry hp (by decide) i) g h (by omega)
  refine ⟨v, next, last, ref, act, ?_⟩
  by_cases fourth : k = 3
  · subst k
    have space : last.pos + 4 ≤ data.size := by simp only [ite_true, show 3 < 4 by decide] at high; omega
    have loadOK : Holds data next (moreBits data last) ∧ next.bit + 24 ≤ 8 * (moreBits data last).pos ∧
        last.pos ≤ (moreBits data last).pos ∧ (moreBits data last).pos ≤ last.pos + 4 := by
      by_cases enough : next.bit ≤ 8 * b.pos
      · exact more gn (fits enough) space
      · exact restore gn range (d := next.bit - 8 * b.pos) (by omega) (by omega) (short (by omega)) space
    obtain ⟨new, rem, l, u⟩ := loadOK
    rw [ite_eq_left rfl]
    simp only [show 3 < 4 by decide, ite_true] at high
    exact ⟨gn, new, room, by omega, by simp; omega, by omega, rem⟩
  · rw [ite_eq_right fourth]
    refine ⟨gn, fits (by omega), room, by omega, ?_, by omega, by omega⟩
    split at high <;> split <;> omega

theorem Ready.done (ok : Ready data pos bit k c b) (hk : k ≤ 7) :
    Holds data c b ∧ pos ≤ b.pos ∧ b.pos ≤ pos + 8 ∧ c.bit ≤ bit + 7 * 7 := by
  obtain ⟨_, h, _, lo, hi, moved, _⟩ := ok
  exact ⟨h, lo, by split at hi <;> omega, by omega⟩

/-- Follow the same branch of the mode tree, with a second load only on
    the branches that continue beyond four decisions. -/
theorem tree (data : File) (slow : Nat → Coder → Bool × Coder) (fast : Nat → Buffer → Bool × Buffer)
    (more : Buffer → Buffer)
    (p q : Nat → Nat) (r : Nat → Coder → Buffer → Prop)
    (step : ∀ {k a b}, r k a b → k < 7 → ∀ i : Nat, i < 9 →
      ∃ v next last, slow (p i) a = (v, next) ∧ fast (q i) b = (v, last) ∧
        r (k + 1) next (if k = 3 then more last else last))
    (c : Coder) (b : Buffer) (ok : r 0 c (more b))
    (done : ∀ {k next last}, r k next last → k ≤ 7 →
      Holds data next last ∧ b.pos ≤ last.pos ∧ last.pos ≤ b.pos + 8 ∧ next.bit ≤ c.bit + 7 * 7) :
    let (v, next) := nextSmall slow id p c
    let (m, last) := nextSmall fast more q b
    m = v ∧ Holds data next last ∧ b.pos ≤ last.pos ∧ last.pos ≤ b.pos + 8 ∧ next.bit ≤ c.bit + 7 * 7 := by
  simp only [nextSmall, id_eq]
  obtain ⟨v, n, last, ref, act, ok⟩ := step ok (by decide) 0 (by decide)
  simp at ok
  cases v <;> simp [ref, act]
  · exact done ok (by decide)
  obtain ⟨v, n, last, ref, act, ok⟩ := step ok (by decide) 1 (by decide)
  simp at ok
  cases v <;> simp [ref, act]
  · exact done ok (by decide)
  obtain ⟨v, n, last, ref, act, ok⟩ := step ok (by decide) 2 (by decide)
  simp at ok
  cases v <;> simp [ref, act]
  · exact done ok (by decide)
  obtain ⟨v, n, last, ref, act, ok⟩ := step ok (by decide) 3 (by decide)
  simp at ok
  cases v <;> simp [ref, act]
  · obtain ⟨v, n, last, ref, act, ok⟩ := step ok (by decide) 4 (by decide)
    simp at ok
    cases v <;> simp [ref, act]
    · exact done ok (by decide)
    obtain ⟨v, n, last, ref, act, ok⟩ := step ok (by decide) 5 (by decide)
    simp at ok
    simp [ref, act]
    exact done ok (by decide)
  · obtain ⟨v, n, last, ref, act, ok⟩ := step ok (by decide) 6 (by decide)
    simp at ok
    cases v <;> simp [ref, act]
    · exact done ok (by decide)
    obtain ⟨v, n, last, ref, act, ok⟩ := step ok (by decide) 7 (by decide)
    simp at ok
    cases v <;> simp [ref, act]
    · exact done ok (by decide)
    obtain ⟨v, n, last, ref, act, ok⟩ := step ok (by decide) 8 (by decide)
    simp at ok
    simp [ref, act]
    exact done ok (by decide)

end Fast

theorem fast_square : FastSquare :=
  fun data p c b sz hp g h room => Fast.tree data (bool data) bufferedBool (moreBits data) (p[·]!) (packedProbs p)
    (Fast.Ready data b.pos c.bit) (fun ok hk => ok.next hk sz hp)
    c b (Fast.start g h room) (fun ok hk => ok.done hk)

/-- info: 'Kotsubu.Spec.Vp8.Places.fast_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fast_square

end Kotsubu.Spec.Vp8.Places
