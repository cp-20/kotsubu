import Spec.WriterFollowed

/-! # Runs of WebP group numbers

The count pass and the bit writer each search the row above and the
preceding column. A saved endpoint can stand beyond the current tile.
Shortening a run to 4096 must leave that saved endpoint unchanged. -/

namespace Kotsubu.Spec.Writer.Followed.GroupSearch

abbrev Tiles := Nat → Tile

def same (tiles : Tiles) (i d : Int) :=
  (tiles i.toNat).group = (tiles (i - d).toNat).group

def scan (tiles : Tiles) (n d : Int) : Nat → Int → Int
  | 0, i => i
  | fuel + 1, i =>
    if i < n ∧ (tiles i.toNat).group = (tiles (i - d).toNat).group then
      scan tiles n d fuel (i + 1)
    else i

/-- The later comparison looks one tile further along both rows. -/
theorem scanned (s : SameGroups.State) (fuel inner : Nat) :
    (loop fuel SameGroups.more1 (SameGroups.step1 inner) s).«end» 0 =
      scan s.tiles s.n s.distance fuel (s.«end» 0) := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [loop, scan]
    simp only [SameGroups.more1, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    split
    · rw [ih]
      rfl
    · rfl

/-- The first component is the endpoint for the next call. The
    second component is the number available for this run. -/
def inspect (tiles : Tiles) (n d : Int) (fuel : Nat) (i last : Int) : Int × Int :=
  if i < d then (last, 0)
  else
    let e := if i < last then last else scan tiles n d fuel i
    (e, min (e - i) 4096)

theorem fixedStart (s : SameGroups.State) (fuel inner : Nat) :
    (loop fuel SameGroups.more1 (SameGroups.step1 inner) s).i = s.i := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    rw [loop]
    split
    · rw [ih]
      rfl
    · rfl

theorem searched (s : SameGroups.State) (fuel : Nat) :
    let r := SameGroups.run fuel s
    (r.«end» 0, r.result) = inspect s.tiles s.n s.distance fuel s.i (s.«end» 0) := by
  by_cases low : s.i < s.distance
  · simp [SameGroups.run, inspect, low]
  rcases (show s.«end» 0 < s.i ∨ s.«end» 0 = s.i ∨ s.i < s.«end» 0 by omega) with behind | here | ahead
  · have moved : ¬s.i < s.«end» 0 := by omega
    simp [SameGroups.run, inspect, low, behind, moved, scanned, fixedStart]
    split <;> omega
  · simp [SameGroups.run, inspect, low, here, scanned, fixedStart]
    split <;> omega
  · have early : ¬s.«end» 0 < s.i := by omega
    have after : s.«end» 0 ≠ s.i := by omega
    simp [SameGroups.run, inspect, low, early, ahead, after]
    split <;> omega

structure Saved (tiles : Tiles) (n d i last : Int) : Prop where
  limits : 0 ≤ last ∧ last ≤ n
  available : i < last → d ≤ i
  right : ∀ j, i ≤ j → j < last → same tiles j d

theorem extendsRun {tiles : Tiles} {n d i : Int} (fuel : Nat) (ready : d ≤ i)
    (valid : 1 ≤ d) (room : i ≤ n) :
    i ≤ scan tiles n d fuel i ∧ Saved tiles n d i (scan tiles n d fuel i) := by
  induction fuel generalizing i with
  | zero =>
    rw [scan]
    exact ⟨by omega, ⟨by omega, fun _ => ready, fun j lo hi => by omega⟩⟩
  | succ fuel ih =>
    rw [scan]
    split
    · rename_i found
      obtain ⟨progress, saved⟩ := ih (i := i + 1) (by omega) (by omega)
      refine ⟨by omega, saved.limits, fun _ => ready, ?_⟩
      intro j lo hi
      by_cases atStart : j = i
      · subst j
        exact found.2
      exact saved.right j (by omega) hi
    · exact ⟨by omega, ⟨by omega, fun _ => ready, fun j lo hi => by omega⟩⟩

theorem valid {tiles : Tiles} {n d i last : Int} (fuel : Nat)
    (old : Saved tiles n d i last) (positive : 1 ≤ d) (room : i ≤ n) :
    let r := inspect tiles n d fuel i last
    Saved tiles n d i r.1 ∧ 0 ≤ r.2 ∧ r.2 ≤ 4096 ∧
      (0 < r.2 → d ≤ i ∧ i + r.2 ≤ r.1) := by
  by_cases early : i < d
  · simp [inspect, early, old]
  by_cases ahead : i < last
  · simp only [inspect, early, ahead, ite_true, ite_false]
    exact ⟨old, by omega⟩
  obtain ⟨progress, saved⟩ := extendsRun fuel (show d ≤ i by omega) positive room (tiles := tiles)
  simp only [inspect, early, ahead, ite_false]
  exact ⟨saved, by omega⟩

theorem later {tiles : Tiles} {n d i j e : Int} (saved : Saved tiles n d i e)
    (next : i ≤ j) : Saved tiles n d j e :=
  ⟨saved.limits, fun h => Int.le_trans (saved.available (by omega)) next,
    fun k lo hi => saved.right k (by omega) hi⟩
/-- info: 'Kotsubu.Spec.Writer.Followed.GroupSearch.scanned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms scanned

/-- info: 'Kotsubu.Spec.Writer.Followed.GroupSearch.fixedStart' does not depend on any axioms -/
#guard_msgs in #print axioms fixedStart

/-- info: 'Kotsubu.Spec.Writer.Followed.GroupSearch.searched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms searched

/-- info: 'Kotsubu.Spec.Writer.Followed.GroupSearch.extendsRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms extendsRun

/-- info: 'Kotsubu.Spec.Writer.Followed.GroupSearch.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid

/-- info: 'Kotsubu.Spec.Writer.Followed.GroupSearch.later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms later

end Kotsubu.Spec.Writer.Followed.GroupSearch
