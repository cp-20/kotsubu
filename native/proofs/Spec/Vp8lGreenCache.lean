import Spec.Vp8lRows

/-! # The green-only loop with a cache of full colors

The loop writes one byte per pixel. A filled cache slot supplies
the entire color. Prove that restoring the other three channels
after reading the green byte gives the same color at a hit, and
that storing the hit again leaves every slot alone. -/

namespace Kotsubu.Spec.Vp8l.GreenCache
open Cache Kotsubu.Spec.Vp8l.Steps StepsFollowed

def restore (fixed green : Nat) := fixed ||| (green <<< 8)
def read (fixed word : Nat) := restore fixed (channel word 1)
def fixedOf (color : Color) := argb {color with g := 0}

theorem green (color : Color) : channel (argb color) 1 = color.g.toNat := by
  have := color.g.toNat_lt
  have := color.b.toNat_lt
  rw [channel, Nat.shiftRight_eq_div_pow, argb]
  omega

theorem literal (color : Color) :
    restore (fixedOf color) color.g.toNat = argb color := by
  obtain ⟨r, g, b, a⟩ := color
  have parts (v : UInt8) := parts_color v.toNat r.toNat b.toNat a.toNat v.toNat_lt r.toNat_lt
    b.toNat_lt a.toNat_lt
  have full := parts g
  have fixed := parts 0
  have back (v : UInt8) : v.toNat.toUInt8 = v := by simp
  simp only [back] at full fixed
  have := g.toNat_lt
  have width : (g.toNat <<< 8) % 2 ^ 32 = g.toNat <<< 8 := by
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  rw [width] at full
  simp only [fixedOf, restore, ← fixed, ← full]
  rw [Nat.or_comm]
  simp [Nat.or_assoc]

theorem rebuilt (color : Color) : read (fixedOf color) (argb color) = argb color := by
  rw [read, green, literal]

def Fits (fixed bits : Nat) (cache : Slots) : Prop :=
  ∀ k, k < cacheSize bits → cache (1 + k) ≠ unwritten →
    read fixed (cache (1 + k)) = cache (1 + k)

variable {fixed bits k : Nat} {cache : Slots} {c : Coding} {d : Decoded} {s : State}

theorem start (empty : Starts bits cache) (seed : cache 1 = 0 → fixed = 0) :
    Fits fixed bits cache := by
  intro i hi written
  rcases empty i hi with absent | ⟨rfl, zero⟩
  · exact False.elim (written absent)
  · rw [seed zero, show cache (1 + 0) = 0 from zero]
    rfl

attribute [local irreducible] read argb

theorem push (fit : Fits fixed bits cache) (color : Color) (same : fixedOf color = fixed) :
    Fits fixed bits (put bits cache (argb color)) := by
  intro i hi
  unfold put
  split
  · intro _
    rw [← same]
    exact rebuilt color
  · exact fit i hi

theorem hit (stored : Stores c d cache) (fit : Fits fixed c.cacheBits cache)
    (a : At c d s) (hk : k < cacheSize c.cacheBits) (found : cache (1 + k) ≠ unwritten)
    (part : s.steps.part = 0) (any : Any) (width more there near : Nat) :
    stepsSymbol any s (280 + k) width more there near =
      stepsPush any { s with steps := { s.steps with «at» := (s.steps.«at» + width) % 2 ^ 32 } }
        (read fixed (cache (1 + k))) there ∧
    put c.cacheBits cache (read fixed (cache (1 + k))) = cache := by
  rw [fit _ hk found]
  exact stored.hit a hk found part any width more there near
/-- info: 'Kotsubu.Spec.Vp8l.GreenCache.green' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms green

/-- info: 'Kotsubu.Spec.Vp8l.GreenCache.literal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms literal

/-- info: 'Kotsubu.Spec.Vp8l.GreenCache.rebuilt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rebuilt

/-- info: 'Kotsubu.Spec.Vp8l.GreenCache.start' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms start

/-- info: 'Kotsubu.Spec.Vp8l.GreenCache.push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms push

/-- info: 'Kotsubu.Spec.Vp8l.GreenCache.hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hit

end Kotsubu.Spec.Vp8l.GreenCache
