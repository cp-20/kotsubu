import Spec.JpegBalance

/-! # Why the temporary JPEG depths fit

The spare leaf has weight zero. All other leaves have a positive
count, so any new node has positive weight. When a node is joined,
the other operand weighs at least as much as either child of that
node. Along a path this forces Fibonacci growth, even starting at
the spare leaf. The 32-bit bound on the sum therefore leaves room
in both the depth byte and the 64-entry histogram. -/

namespace Kotsubu.Spec.Jpeg.TreeBound

inductive Branch where
  | leaf (weight : Nat)
  | join (a b : Branch)

def mass : Branch → Nat
  | .leaf w => w
  | .join a b => mass a + mass b

def child : Branch → Nat
  | .leaf _ => 0
  | .join a b => max (mass a) (mass b)

def depths : Branch → List Nat
  | .leaf _ => [0]
  | .join a b => (depths a ++ depths b).map Nat.succ

/-- The two operands were taken from the front of queues of
    nondecreasing weights. The spare leaf is the only zero. -/
inductive Ordered : Branch → Prop where
  | leaf (w : Nat) : Ordered (.leaf w)
  | join {a b} : Ordered a → Ordered b → child a ≤ mass b → child b ≤ mass a →
      0 < mass a + mass b → Ordered (.join a b)

/-- Minimum mass at a depth, and at the preceding depth. -/
def least : Nat → Nat × Nat
  | 0 => (0, 0)
  | d + 1 =>
    let p := least d
    (max 1 (p.1 + p.2), p.1)

theorem heavy {t d} (order : Ordered t) (here : d ∈ depths t) :
    (least d).1 ≤ mass t ∧ (least d).2 ≤ child t := by
  induction order generalizing d with
  | leaf w =>
    simp [depths] at here
    simp [here, least, mass, child]
  | @join a b left right larger other positive ihLeft ihRight =>
    obtain ⟨k, mem, rfl⟩ := List.mem_map.mp here
    simp only [least, mass, child]
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨one, two⟩ := ihLeft h
      omega
    · obtain ⟨one, two⟩ := ihRight h
      omega

theorem increases {a b : Nat} (le : a ≤ b) : (least a).1 ≤ (least b).1 := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    simp only [least]
    omega

theorem fits {t d} (order : Ordered t) (bound : mass t < 2 ^ 32)
    (here : d ∈ depths t) : d ≤ 47 := by
  have minimum := (heavy order here).1
  have large : 2 ^ 32 ≤ (least 48).1 := by decide
  apply Classical.byContradiction
  intro longer
  have := increases (a := 48) (b := d) (by omega)
  omega

private theorem halves (xs : List Nat) (fits : ∀ k ∈ xs, k < 63) :
    Balance.space63 (xs.map Nat.succ) * 2 = Balance.space63 xs := by
  induction xs with
  | nil => simp [Balance.space63]
  | cons k ks ih =>
    have small := fits k (by simp)
    have half := ih fun j hj => fits j (List.mem_cons_of_mem _ hj)
    change (2 ^ (63 - k.succ) + Balance.space63 (ks.map Nat.succ)) * 2 =
      2 ^ (63 - k) + Balance.space63 ks
    rw [Nat.add_mul, half, ← Nat.pow_succ, show (63 - k.succ).succ = 63 - k by omega]

theorem fills (t : Branch) (bound : ∀ d ∈ depths t, d ≤ 63) :
    Balance.space63 (depths t) = 2 ^ 63 := by
  induction t with
  | leaf w => simp [Balance.space63, depths]
  | join a b ihl ihr =>
    have short (d) (h : d ∈ depths a ++ depths b) : d < 63 :=
      bound (d + 1) (List.mem_map.mpr ⟨d, h, rfl⟩)
    have left := ihl fun d h => Nat.le_of_lt (short d (List.mem_append_left _ h))
    have right := ihr fun d h => Nat.le_of_lt (short d (List.mem_append_right _ h))
    have both : Balance.space63 (depths a ++ depths b) =
        Balance.space63 (depths a) + Balance.space63 (depths b) := by
      simp [Balance.space63]
    have half := halves _ short
    rw [both, left, right] at half
    rw [depths]
    omega

theorem histogram {a b} (order : Ordered (.join a b)) (bound : mass (.join a b) < 2 ^ 32)
    (few : (depths (.join a b)).length ≤ 257) : Balance.Tree (depths (.join a b)) := by
  have short (d) (h : d ∈ depths (.join a b)) : d ≤ 63 :=
    Nat.le_trans (fits order bound h) (by decide)
  refine ⟨few, ?_, fills _ short⟩
  intro d h
  refine ⟨?_, short d h⟩
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
  omega

/-- After the recorded replacements and the reversal of names,
    the rows in the file form a valid JPEG table. -/
theorem valid_header {a b : Branch} {d : Nat} {es : List Nat} {t : Writer.Table} {names : List Nat}
    (order : Ordered (.join a b)) (bound : mass (.join a b) < 2 ^ 32)
    (few : (depths (.join a b)).length ≤ 257)
    (steps : Balance.Changes (depths (.join a b)) es) (rows : es.Perm (d :: t.map Prod.snd))
    (top : ∀ k ∈ t.map Prod.snd, k ≤ d) (small : d ≤ 16)
    (sorted : (t.map Prod.snd).Pairwise (· ≤ ·))
    (distinct : names.Nodup) (bytes : ∀ s ∈ names, s < 256)
    (kept : HeaderNames.tracked names (t.map Prod.fst)) : Writer.valid .jpeg 256 t := by
  obtain ⟨out, _⟩ := Balance.retained (histogram order bound few) steps
  have final := Balance.moved out rows
  have tree := (Balance.shortened final (.same _) top small).1
  have count := kept.1
  have size := final.few
  simp only [List.length_map, List.length_cons] at count size
  exact Reserve.valid_table distinct bytes (by omega) kept sorted tree

/-- info: 'Kotsubu.Spec.Jpeg.TreeBound.heavy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heavy

/-- info: 'Kotsubu.Spec.Jpeg.TreeBound.increases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms increases

/-- info: 'Kotsubu.Spec.Jpeg.TreeBound.fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fits

/-- info: 'Kotsubu.Spec.Jpeg.TreeBound.fills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fills

/-- info: 'Kotsubu.Spec.Jpeg.TreeBound.histogram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms histogram

/-- info: 'Kotsubu.Spec.Jpeg.TreeBound.valid_header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid_header

end Kotsubu.Spec.Jpeg.TreeBound
