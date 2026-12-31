import Spec.WebpCost

/-! # The file limit across a queue of WebP animation frames

The output starts with 44 bytes. Each selected payload adds
one frame header and its own size. The profile is written once
and is reserved at every check. The bound is inclusive. -/

namespace Kotsubu.Spec.Webp.Written.Admission
open Kotsubu.Spec.Webp.CostFollowed

def write (a : Any) (s : State) (limit profile : Nat) :
    Nat → List Frame → Option Nat
  | pos, [] => some pos
  | pos, w :: ws =>
    if limit < webpCostFrame a s pos w.size profile then none
    else write a s limit profile (pos + 24 + w.size) ws

def bounded (ws : List Frame) := ∀ w ∈ ws, w.size < 2 ^ 32

theorem sizes {f : File} {width height : Nat} :
    ∀ {ws : List Frame} {p : Nat}, Frames f width height p ws → bounded ws
  | [], _, _ => by simp [bounded]
  | w :: ws, _, all => by
    have head := all.1.good.size.1
    have tail := sizes all.2
    intro frame inside
    rcases List.mem_cons.mp inside with same | later
    · rw [same]; omega
    · exact tail frame later

theorem total {ws : List Frame} {pos limit profile : Nat}
    (small : bounded ws) (fits : pos + profile ≤ limit) (bound : limit < 2 ^ 32)
    (a : Any) (s : State) :
    write a s limit profile pos ws =
      if pos + space ws + profile ≤ limit then some (pos + space ws) else none := by
  induction ws generalizing pos with
  | nil => simp [write, space, fits]
  | cons w ws ih =>
    have prior : space (w :: ws) = space [w] + space ws := space_append [w] ws
    have tail : bounded ws := fun v hv => small v (List.mem_cons_of_mem _ hv)
    rw [write, Cost.cost _ _ _ (by omega) (small w (by simp)) (by omega), prior, space_one]
    split
    next over => rw [ite_eq_right (by omega)]
    next ok =>
      rw [ih tail (by omega)]
      rw [show pos + (24 + w.size + space ws) = pos + 24 + w.size + space ws by omega]

theorem batches {left right : List Frame} {pos limit profile : Nat}
    (small : bounded (left ++ right)) (fits : pos + profile ≤ limit) (bound : limit < 2 ^ 32)
    (a : Any) (s : State) :
    (write a s limit profile pos left).bind (fun after => write a s limit profile after right) =
      write a s limit profile pos (left ++ right) := by
  have l : bounded left := fun v hv => small v (List.mem_append_left _ hv)
  have r : bounded right := fun v hv => small v (List.mem_append_right _ hv)
  rw [total l fits bound, total small fits bound, space_append]
  split
  next pass =>
    rw [Option.bind_some, total r pass bound, Nat.add_assoc pos]
  next over => rw [ite_eq_right (by omega)]; rfl

def fileSize (a : Any) (s : State) (limit : Nat) (profile : Option File) (ws : List Frame) :=
  if 44 + profileSpace profile ≤ limit then
    (write a s limit (profileSpace profile) 44 ws).map (· + profileSpace profile)
  else none

/-- The check is about the planned payloads. An allocation failure
    or an encoder that cannot prepare a payload is separate. -/
theorem exactFile {f : File} {width height flags background loops q : Nat}
    {profile : Option File} {ws : List Frame}
    (plan : Holds f width height flags background loops profile q ws)
    (a : Any) (s : State) {limit : Nat} (bound : limit < 2 ^ 32) :
    fileSize a s limit profile ws = if f.size ≤ limit then some f.size else none := by
  have result := plan.space_eq
  unfold fileSize
  split
  next ok =>
    rw [total (sizes plan.frames) ok bound]
    split
    next within => rw [ite_eq_left (by omega)]; simp only [Option.map_some]; congr 1; omega
    next over => rw [ite_eq_right (by omega)]; rfl
  next over => rw [ite_eq_right (by omega)]

theorem refuses {f : File} {width height flags background loops q : Nat}
    {profile : Option File} {ws : List Frame}
    (plan : Holds f width height flags background loops profile q ws)
    (a : Any) (s : State) {limit : Nat} (bound : limit < 2 ^ 32) :
    fileSize a s limit profile ws = none ↔ limit < f.size := by
  rw [exactFile plan a s bound]
  split <;> simp <;> omega

/-- info: 'Kotsubu.Spec.Webp.Written.Admission.sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sizes

/-- info: 'Kotsubu.Spec.Webp.Written.Admission.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms total

/-- info: 'Kotsubu.Spec.Webp.Written.Admission.batches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms batches

/-- info: 'Kotsubu.Spec.Webp.Written.Admission.exactFile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exactFile

/-- info: 'Kotsubu.Spec.Webp.Written.Admission.refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refuses

end Kotsubu.Spec.Webp.Written.Admission
