import Spec.PngRunsFront
import Spec.PngRunsMovie
import Spec.PngRunsTaken

/-! # The colors of a run are those of the definition -/

namespace Kotsubu.Spec.Png.Runs

open Places Followed Same ReadFacts

/-- What is given: a valid file with one picture, what the definition and the reader know about it, and the decompressed data -/
structure Ground (setup : Setup) (f : File) (picture : Grid Light) (cs : List Chunk) (l : Look) (i : Info) (data : File) (stop : Nat) : Prop where
  right : setup.right
  small : f.size ≤ 8 * 2 ^ 20
  all : chunks f f.size 8 = .ok cs
  order : ordered cs = .ok ()
  image : l.image i.w i.h (join cs "IDAT") = .ok (.pixels picture)
  inflated : inflate (join cs "IDAT") 0 = .ok (data, stop)
  shows : i.Shows l
  known : ∃ n depths, (n, l.header.type, depths) ∈ colorTypes ∧ l.header.depth ∈ depths
  steady : Steady i
  colors : i.type = 3 → i.entries ≠ 0
  few : i.w * i.h ≤ 12000000
  narrow : i.w ≤ 8192 ∧ i.h ≤ 8192

abbrev planned (setup : Setup) (f : File) (i : Info) : Plan := (planOf setup f i).1

variable {setup : Setup} {f : File} {picture : Grid Light} {cs : List Chunk} {l : Look} {i : Info} {data : File} {stop : Nat}

/- ---- The plan ---- -/

theorem Ground.type (g : Ground setup f picture cs l i data stop) :
    i.type = 0 ∧ l.header.type = .gray ∨ i.type = 2 ∧ l.header.type = .color ∨ i.type = 3 ∧ l.header.type = .indexed ∨
      i.type = 4 ∧ l.header.type = .grayAlpha ∨ i.type = 6 ∧ l.header.type = .colorAlpha := kind_is g.shows.kind

theorem Ground.samples (g : Ground setup f picture cs l i data stop) : (planned setup f i).samples = l.header.type.samples := by
  change (colorTypes.lookup i.type).elim 0 (·.1.samples) = _
  rcases g.type with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ <;> rw [t, k] <;> rfl

theorem Ground.sound (g : Ground setup f picture cs l i data stop) : Sound i (planned setup f i).samples := by
  have depth := g.steady.depth
  rw [g.samples]
  constructor
  · rcases g.type with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ <;> rw [t] at depth <;> rw [t, k] <;>
      simp only [depthsOf] at depth <;> simp [ColorType.samples] <;> simpa using depth
  · constructor
    · intro some
      apply Classical.byContradiction
      intro no
      have other : l.header.type ≠ .indexed := by
        rcases g.type with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ <;> rw [k] <;> first | decide | exact absurd (.inl t) no
      refine some (g.shows.others other fun h => no (.inr ⟨?_, h.2⟩)).1
      rcases g.type with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ <;> rw [k] at h <;> first | exact t | (exact absurd h.1 (by decide))
    · rintro (three | ⟨zero, low⟩)
      · exact g.colors three
      · exact g.steady.grays zero low

/-- The table for a gamma is right, or no table is. -/
theorem Ground.levels (g : Ground setup f picture cs l i data stop) : LevelsRight l ((planned setup f i).levels.getD (plainLevel i.depth)) := by
  have power := g.shows.power
  have depth := g.shows.sides.2.2.1
  have same : (⟨i.w, i.h, i.depth, (colorTypes.lookup i.type).elim .gray (·.1), i.interlaced⟩ : Header) = l.header := by
    obtain ⟨a, b, c, d⟩ := g.shows.sides
    rw [a, b, c, d]
    have : (colorTypes.lookup i.type).elim .gray (·.1) = l.header.type := by
      rcases g.type with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ <;> rw [t, k] <;> rfl
    rw [this]
  change LevelsRight l (((i.power _).map fun _ => setup.table i.gamma i.depth).getD _)
  rw [same, power]
  cases e : l.exponent with
  | none => rw [depth]; exact plain_statement l e
  | some exponent =>
    simp only [Option.map_some, Option.getD_some]
    intro v less
    rw [e] at power
    unfold Info.power at power
    dsimp only at power
    generalize counts : (if i.known = true ∨ (i.profile.any fun iccp => ((Png.profile l.header iccp).toOption.bind id).isSome) = true then 0 else i.gamma) = gamma at power
    split at power
    · cases power
    · next some' =>
      have is : gamma = i.gamma := by
        rw [← counts] at some' ⊢
        split at some'
        · exact absurd rfl some'
        · next no => exact ite_eq_right no
      cases power
      have := g.right i.gamma i.depth v (by rw [← is]; exact some') g.steady.gamma (by rw [depth]; exact less)
      rw [this, Look.amount, e, is, depth]
      rfl

/- ---- Pixels ---- -/

/-- The table of the definition has the values that it stands for. -/
theorem light_same (g : Ground setup f picture cs l i data stop) {samples : List Nat} (less : ∀ v ∈ samples, v < 2 ^ l.header.depth) :
    l.light (fun v largest => if largest ≤ 255 then (Array.ofFn fun v : Fin 256 => l.amount v 255)[v * (255 / largest)]! else l.amount v largest) samples =
      l.light l.amount samples := by
  have byte (v : Nat) (h : v < 256) : (Array.ofFn fun v : Fin 256 => l.amount v 255)[v]! = l.amount v 255 := by
    rw [getElem!_pos _ _ (by simpa using h)]; simp
  have color (c : UInt8) : (if 255 ≤ 255 then (Array.ofFn fun v : Fin 256 => l.amount v 255)[c.toNat * (255 / 255)]! else l.amount c.toNat 255) = l.amount c.toNat 255 := by
    simp only [Nat.le_refl, ite_true, show 255 / 255 = 1 from rfl, Nat.mul_one]; exact byte _ c.toNat_lt
  have value (v : Nat) (h : v < 2 ^ l.header.depth) :
      (if 2 ^ l.header.depth - 1 ≤ 255 then (Array.ofFn fun v : Fin 256 => l.amount v 255)[v * (255 / (2 ^ l.header.depth - 1))]! else l.amount v (2 ^ l.header.depth - 1)) =
        l.amount v (2 ^ l.header.depth - 1) := by
    have depth := g.steady.depth
    rw [g.shows.sides.2.2.1] at depth
    have few : l.header.depth = 1 ∨ l.header.depth = 2 ∨ l.header.depth = 4 ∨ l.header.depth = 8 ∨ l.header.depth = 16 := by
      rcases g.type with ⟨t, _⟩ | ⟨t, _⟩ | ⟨t, _⟩ | ⟨t, _⟩ | ⟨t, _⟩ <;> rw [t] at depth <;> simp [depthsOf] at depth <;> omega
    rcases few with d | d | d | d | d <;> rw [d] at h ⊢
    · rw [ite_eq_left (by decide), byte _ (by simp; omega)]; exact (amount_few l (by decide)).symm
    · rw [ite_eq_left (by decide), byte _ (by simp; omega)]; exact (amount_few l (by decide)).symm
    · rw [ite_eq_left (by decide), byte _ (by simp; omega)]; exact (amount_few l (by decide)).symm
    · rw [ite_eq_left (by decide), byte _ (by simp; omega)]; exact (amount_few l (by decide)).symm
    · rw [ite_eq_right (by decide)]
  unfold Look.light
  dsimp only
  match l.header.type, samples, less with
  | .gray, [y], less => simp only [value y (less y (by simp))]
  | .color, [r, g, b], less => simp only [value r (less r (by simp)), value g (less g (by simp)), value b (less b (by simp))]
  | .indexed, [k], _ => dsimp only; cases l.palette[k]? with
    | none => rfl
    | some c => simp only [color]
  | .grayAlpha, [y, a], less => simp only [value y (less y (by simp))]
  | .colorAlpha, [r, g, b, a], less => simp only [value r (less r (by simp)), value g (less g (by simp)), value b (less b (by simp))]
  | .gray, [], _ | .gray, _ :: _ :: _, _ | .color, [], _ | .color, [_], _ | .color, [_, _], _ | .color, _ :: _ :: _ :: _ :: _, _ | .indexed, [], _ | .indexed, _ :: _ :: _, _
  | .grayAlpha, [], _ | .grayAlpha, [_], _ | .grayAlpha, _ :: _ :: _ :: _, _ | .colorAlpha, [], _ | .colorAlpha, [_], _ | .colorAlpha, [_, _], _ | .colorAlpha, [_, _, _], _
  | .colorAlpha, _ :: _ :: _ :: _ :: _ :: _, _ => rfl

theorem grid_at {w h x y : Nat} {value : Nat → Nat → Light} (hx : x < w) (hy : y < h) : (Grid.make w h value).at x y = value x y := by
  have inside : y * w + x < w * h := by
    have := Nat.mul_le_mul_right w (show y + 1 ≤ h by omega)
    rw [Nat.succ_mul, Nat.mul_comm h w] at this; omega
  simp only [Grid.at, Grid.get?, Grid.make, hx, hy, and_self, ite_true, Array.getElem?_ofFn, inside, dite_true, Option.getD_some]
  rw [Nat.mul_comm y w, Nat.mul_add_mod, Nat.mod_eq_of_lt hx, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero]

theorem Ground.samples_less (g : Ground setup f picture cs l i data stop) (row : File) (x : Nat) :
    ∀ v ∈ (List.range l.header.type.samples).map (fun k => sample row l.header.depth (x * l.header.type.samples + k)), v < 2 ^ l.header.depth := by
  intro v hv
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
  have depth := g.steady.depth
  rw [g.shows.sides.2.2.1] at depth
  have few : l.header.depth ∈ [1, 2, 4, 8, 16] := by
    rcases g.type with ⟨t, _⟩ | ⟨t, _⟩ | ⟨t, _⟩ | ⟨t, _⟩ | ⟨t, _⟩ <;> rw [t] at depth <;> simp [depthsOf] at depth ⊢ <;> omega
  exact sample_less row (by simp at few; omega) few _

/-- What the reader stores for these samples is the nearest color. -/
theorem Ground.stored_right (g : Ground setup f picture cs l i data stop) (row : File) (x : Nat) :
    (stored (planned setup f i) row x).same
      (l.light l.amount ((List.range l.header.type.samples).map fun k => sample row l.header.depth (x * l.header.type.samples + k))).color = true := by
  rw [stored_paint g.sound, g.samples]
  have depth : (planned setup f i).info.depth = l.header.depth := g.shows.sides.2.2.1
  have entries := g.sound.entries
  rw [show (planned setup f i).info = i from rfl] at depth ⊢
  rw [depth]
  refine paint_statement i l _ _ g.shows g.known (fun is => ?_) (fun is low => ?_) (by rw [← depth]; exact g.levels) (by simp) (g.samples_less row x)
  · refine g.colors ?_
    rcases g.type with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ <;> rw [k] at is <;> first | exact t | cases is
  · refine g.steady.grays ?_ (by rw [depth]; exact low)
    rcases g.type with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ <;> rw [k] at is <;> first | exact t | cases is

/-- If the reader says that no pixel is transparent, none is. -/
theorem Ground.stored_solid (g : Ground setup f picture cs l i data stop) (no : i.alpha = false) (row : File) (x : Nat) :
    (stored (planned setup f i) row x).a = 255 := by
  obtain ⟨key, colors, one, two⟩ := g.shows.solid no
  rw [stored_paint g.sound, g.samples]
  have depth : i.depth = l.header.depth := g.shows.sides.2.2.1
  rw [show (planned setup f i).info = i from rfl, depth]
  have less := g.samples_less row x
  have count : ((List.range l.header.type.samples).map fun k => sample row l.header.depth (x * l.header.type.samples + k)).length = l.header.type.samples := by simp
  generalize (List.range l.header.type.samples).map (fun k => sample row l.header.depth (x * l.header.type.samples + k)) = samples at less count
  generalize (planned setup f i).levels.getD (plainLevel l.header.depth) = levels
  have zero : ∀ b : Nat, 2 ^ b > 0 := Nat.two_pow_pos
  by_cases table : i.entries = 0
  · have key' : i.key = none := by
      rcases g.type with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩
      · rw [(g.shows.others (by rw [k]; decide) fun h => g.steady.grays t h.2 table).2, key]
      · rw [(g.shows.others (by rw [k]; decide) fun h => by rw [k] at h; exact absurd h.1 (by decide)).2, key]
      · exact absurd table (g.colors t)
      · exact absurd k one
      · exact absurd k two
    unfold Info.paint
    simp only [table, ne_eq, not_true_eq_false, ite_false, key', reduceCtorEq]
    rcases g.type with ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩ | ⟨t, k⟩
    · rw [k] at count
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp count
      rw [t]; rfl
    · rw [k] at count
      match samples, count with
      | [a, b, c], _ => rw [t]; rfl
    · exact absurd table (g.colors t)
    · exact absurd k one
    · exact absurd k two
  · unfold Info.paint
    simp only [table, ne_eq, not_false_eq_true, ite_true]
    have first : samples.headD 0 < 2 ^ i.depth := by
      rw [depth]
      cases samples with
      | nil => exact zero _
      | cons v _ => exact less v (by simp)
    rcases g.sound.entries.mp table with t | ⟨t, low⟩
    · have k : l.header.type = .indexed := by
        rcases g.type with ⟨t', k⟩ | ⟨t', k⟩ | ⟨t', k⟩ | ⟨t', k⟩ | ⟨t', k⟩ <;> first | exact k | (rw [t] at t'; cases t')
      rw [g.shows.palette k _ first]
      cases found : l.palette[samples.headD 0]? with
      | none => rfl
      | some c => exact colors c (Array.mem_of_getElem? found)
    · have k : l.header.type = .gray := by
        rcases g.type with ⟨t', k⟩ | ⟨t', k⟩ | ⟨t', k⟩ | ⟨t', k⟩ | ⟨t', k⟩ <;> first | exact k | (rw [t] at t'; cases t')
      rw [(g.shows.grays k low).2 _ first, key]; rfl

/-- Of all rows, the only one with a pixel has the right color. -/
theorem Ground.pixel_right (g : Ground setup f picture cs l i data stop) {out : Produced} {x y : Nat} {r : Task × File} (hx : x < i.w) (hy : y < i.h)
    (there : r ∈ out) (hits : writesAt (planned setup f i).layout x y r = true) (one : (out.filter (writesAt (planned setup f i).layout x y)).length = 1)
    (same : display (planned setup f i).layout l out = .pixels picture) : (pixel (planned setup f i) r x).same (picture.at x y).color = true := by
  have head : (out.filter (writesAt (planned setup f i).layout x y)).head? = some r := by
    obtain ⟨a, only⟩ := List.length_eq_one_iff.mp one
    have : r ∈ out.filter (writesAt (planned setup f i).layout x y) := List.mem_filter.mpr ⟨there, hits⟩
    rw [only, List.mem_singleton] at this
    rw [only, this]; rfl
  unfold display at same
  dsimp only at same
  cases same
  rw [grid_at (w := (planned setup f i).layout.w) (h := (planned setup f i).layout.h) hx hy, head]
  obtain ⟨⟨q, j⟩, row⟩ := r
  dsimp only
  rw [light_same g (g.samples_less row _)]
  exact g.stored_right row _

/-- info: 'Kotsubu.Spec.Png.Runs.Ground.pixel_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Ground.pixel_right

end Kotsubu.Spec.Png.Runs
