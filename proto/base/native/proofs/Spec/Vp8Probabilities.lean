import Spec.Vp8HeaderPlaces

/-! # The probabilities in the header of a VP8 key frame

`Reads` compares a part of the definition with a program on the coder of
Vp8Places.lean. The definition reads the probabilities in groups of groups.
The program counts the rows of eleven. -/

namespace Kotsubu.Spec.Vp8.Places

/-- Whenever the definition can read a value, the program stores it as
    `store` says. Both are then ready for the same next decision. -/
def Reads (data : File) (r : Reader α) (p : StateM Coder β) (store : α → β) (valid : α → Prop) : Prop :=
  ∀ ⦃d e : Decoder⦄ ⦃x : α⦄, (coderOf d).good → d.data = data → r d = .ok (x, e) →
    p (coderOf d) = (store x, coderOf e) ∧ valid x ∧ (coderOf e).good ∧ e.data = data

namespace Reads

variable {data : File} {r : Reader α} {p : StateM Coder β} {store : α → β} {valid : α → Prop}

theorem result {x : α} {y : β} (eq : y = store x) (ok : valid x) :
    Reads data (Pure.pure x) (Pure.pure y) store valid := by
  intro d e z g hd h
  change Except.ok (x, d) = Except.ok (ε := Fault) (z, e) at h
  cases h
  exact ⟨congrArg (·, coderOf d) eq, ok, g, hd⟩

theorem bind {k : α → Reader γ} {l : β → StateM Coder δ} {f : γ → δ} {Q : γ → Prop}
    (a : Reads data r p store valid) (b : ∀ x, valid x → Reads data (k x) (l (store x)) f Q) :
    Reads data (r >>= k) (p >>= l) f Q := by
  intro d e y g hd h
  simp only [Bind.bind, StateT.bind, Except.bind] at h
  cases hx : r d with
  | error err => simp [hx] at h
  | ok pair =>
    obtain ⟨x, n⟩ := pair
    simp only [hx] at h
    obtain ⟨eq, ok, gn, hn⟩ := a g hd hx
    simp only [Bind.bind, StateT.bind, eq]
    exact b x ok gn hn h

theorem weaken {Q : α → Prop} (a : Reads data r p store valid) (weaker : ∀ x, valid x → Q x) :
    Reads data r p store Q := by
  intro d e x g hd h
  obtain ⟨eq, ok, ge, he⟩ := a g hd h
  exact ⟨eq, weaker x ok, ge, he⟩

theorem bit {q : Nat} (hq : q < 256) : Reads data (readBool q) (decision data q) id (fun _ => True) := by
  intro d e x g hd h
  subst data
  obtain ⟨eq, ge, he⟩ := bools d e q x hq g h
  exact ⟨eq, trivial, ge, he⟩

theorem bits (n : Nat) : Reads data (literal n) (nextBits data n) id (· < 2 ^ n) := by
  intro d e x g hd h
  have hr : (readBits (.replicate n 128) >>= fun y => pure y) d = .ok (x, e) := by
    simpa [literal] using h
  obtain ⟨v, m, hm, eq, gm, hm'⟩ := extra_ok _ (by simp) g hd hr
  simp only [Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hm
  obtain ⟨rfl, rfl⟩ := hm
  refine ⟨by simpa [nextBits] using eq 0, ?_, gm, hm'⟩
  suffices ∀ (ps : List Nat) (d e : Decoder) (x : Nat), readBits ps d = .ok (x, e) → x < 2 ^ ps.length by
    simpa using this (.replicate n 128) d m v h
  intro ps
  induction ps with
  | nil => simp [readBits, Pure.pure, StateT.pure, Except.pure]
  | cons q ps ih =>
    intro a b u hh
    simp only [readBits, Bind.bind, StateT.bind, Except.bind] at hh
    cases hb : readBool q a with
    | error err => simp [hb] at hh
    | ok pair =>
      obtain ⟨bit, s⟩ := pair
      cases hw : readBits ps s with
      | error err => simp [hb, hw] at hh
      | ok pair =>
        obtain ⟨w, t⟩ := pair
        have := ih s t w hw
        simp only [hb, hw, Pure.pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hh
        rw [List.length_cons, Nat.pow_succ]
        cases bit <;> simp at hh <;> omega

end Reads

theorem push_induction {motive : Array α → Prop} (xs : Array α) (empty : motive #[])
    (push : ∀ (xs : Array α) (x : α), motive xs → motive (xs.push x)) : motive xs := by
  have aux (l : List α) : motive l.reverse.toArray := by
    induction l with
    | nil => exact empty
    | cons x l ih => simpa using push _ x ih
  simpa using aux xs.toList.reverse

theorem map_push [Monad m] [LawfulMonad m] (f : α → m β) (xs : Array α) (x : α) :
    (xs.push x).mapM f = do
      let vs ← xs.mapM f
      let v ← f x
      return vs.push v := by
  simp [Array.mapM_eq_mapM_toList, List.mapM_append]

/-- A length together with a fact about every entry. -/
def Sized (n : Nat) (P : α → Prop) (xs : Array α) : Prop := xs.size = n ∧ ∀ x ∈ xs, P x

theorem Sized.push {n : Nat} {P : α → Prop} {xs : Array α} {x : α}
    (h : Sized n P xs) (hx : P x) : Sized (n + 1) P (xs.push x) := by
  refine ⟨by simp [h.1], ?_⟩
  intro y hy
  rcases Array.mem_push.mp hy with hm | rfl
  · exact h.2 _ hm
  · exact hx

theorem Reads.array {data : File} {r : α → Reader β} {p : α → StateM Coder β} {P : β → Prop}
    (xs : Array α) (each : ∀ x ∈ xs, Reads data (r x) (p x) id P) :
    Reads data (xs.mapM r) (xs.mapM p) id (Sized xs.size P) := by
  induction xs using push_induction with
  | empty =>
    rw [Array.mapM_empty, Array.mapM_empty]
    exact Reads.result rfl (by simp [Sized])
  | push xs x ih =>
    rw [map_push, map_push, Array.size_push]
    apply (ih (fun y hy => each y (Array.mem_push.mpr (.inl hy)))).bind
    intro vs hvs
    apply (each x (by simp)).bind
    exact fun _ hv => Reads.result rfl (hvs.push hv)

/-- A list of groups of reads can also be read as one long list. -/
theorem Reads.groups {data : File} {r : α → Reader β} {p : γ → StateM Coder δ} {P : β → Prop}
    (xs : Array α) (inputs : α → Array γ) (output : β → Array δ)
    (each : ∀ x ∈ xs, Reads data (r x) ((inputs x).mapM p) output P) :
    Reads data (xs.mapM r) ((xs.flatMap inputs).mapM p) (Array.flatMap output) (Sized xs.size P) := by
  induction xs using push_induction with
  | empty =>
    simp only [Array.flatMap_empty, Array.mapM_empty]
    exact Reads.result (by simp) (by simp [Sized])
  | push xs x ih =>
    rw [map_push, Array.flatMap_push, Array.mapM_append, Array.size_push]
    apply (ih (fun y hy => each y (Array.mem_push.mpr (.inl hy)))).bind
    intro vs hvs
    apply (each x (by simp)).bind
    exact fun _ hv => Reads.result (by simp) (hvs.push hv)

/- ---- Rows of probabilities ---- -/

namespace Updates

abbrev Pair := Array Nat × Array Nat

def groups : Array (Array (Array Pair)) :=
  (coeffUpdateProbs.zip defaultCoeffProbs).map fun (us, ds) =>
    (us.zip ds).map fun (us, ds) => us.zip ds

def rowAt (i : Nat) : Pair :=
  let row (table : CoeffProbs) := table[i / 24]![i / 3 % 8]![i % 3]!
  (row coeffUpdateProbs, row defaultCoeffProbs)

def bytePair (p : Nat × Nat) : Prop := p.1 < 256 ∧ p.2 < 256

def validRow (p : Pair) : Prop := Sized 11 bytePair (p.1.zip p.2)

/-- These are facts about the two constant tables. -/
theorem order : (Array.range 96).map rowAt = groups.flatten.flatten := by decide +kernel

theorem sizes : Sized 4 (Sized 8 (Sized 3 validRow)) groups := by
  simp only [Sized, validRow, bytePair]
  decide +kernel

def change (p : Nat × Nat) : Reader Nat := do
  if ← readBool p.1 then literal 8 else return p.2

def number (data : File) (p : Nat × Nat) : StateM Coder Nat := do
  if ← decision data p.1 then nextBits data 8 else return p.2

theorem value {data : File} (p : Nat × Nat) (hp : bytePair p) :
    Reads data (change p) (number data p) id (· < 256) := by
  unfold change number
  apply (Reads.bit hp.1).bind
  intro b _
  cases b
  · exact Reads.result rfl hp.2
  · exact Reads.bits 8

theorem zip_range {xs ys : Array Nat} (h : (xs.zip ys).size = 11) :
    (Array.range 11).map (fun i => (xs[i]!, ys[i]!)) = xs.zip ys := by
  apply Array.ext (by simp [h])
  intro i h₁ h₂
  rw [Array.getElem_map, Array.getElem_range, Array.getElem_zip]
  simp only [Array.size_zip] at h₂
  rw [getElem!_pos xs i (by omega), getElem!_pos ys i (by omega)]

def row (p : Pair) : Reader (Array Nat) := (p.1.zip p.2).mapM change

def readRow (data : File) (p : Pair) : StateM Coder (Array Nat) := readChanges data p.1 p.2

theorem row_ok {data : File} (p : Pair) (hp : validRow p) :
    Reads data (row p) (readRow data p) id (Sized 11 (· < 256)) := by
  have h := Reads.array (r := change) (p := number data) (P := (· < 256)) (p.1.zip p.2)
    (fun q hq => value q (hp.2 q hq))
  rw [hp.1] at h
  have same : readRow data p = (p.1.zip p.2).mapM (number data) := by
    rw [← zip_range hp.1, Array.mapM_map]
    rfl
  rw [same]
  exact h

def band (ps : Array Pair) : Reader (Array (Array Nat)) := ps.mapM row

def kind (bs : Array (Array Pair)) : Reader (Array (Array (Array Nat))) := bs.mapM band

theorem kind_ok {data : File} (bs : Array (Array Pair)) (h : Sized 8 (Sized 3 validRow) bs) :
    Reads data (kind bs) (bs.flatten.mapM (readRow data)) Array.flatten
      (Sized 8 (Sized 3 (Sized 11 (· < 256)))) := by
  have hb (ps : Array Pair) (hp : ps ∈ bs) :
      Reads data (band ps) (ps.mapM (readRow data)) id (Sized 3 (Sized 11 (· < 256))) := by
    have ht := h.2 ps hp
    rw [← ht.1]
    exact Reads.array ps (fun p h => row_ok p (ht.2 p h))
  have ha := Reads.groups (r := band) (p := readRow data) bs id id hb
  simp only [Array.flatMap_id, h.1] at ha
  exact ha

theorem definition : tokenProbUpdate = groups.mapM kind := by
  simp only [groups, Array.mapM_map, Function.comp_def, kind, band]
  rfl

theorem program (data : File) : readChances data = groups.flatten.flatten.mapM (readRow data) := by
  rw [← order, Array.mapM_map]
  rfl

theorem flatten_twice (xs : Array (Array (Array α))) :
    xs.flatMap Array.flatten = xs.flatten.flatten := by
  induction xs using push_induction with
  | empty => rfl
  | push xs x ih => rw [Array.flatMap_push, Array.flatten_push, Array.flatten_append, ih]

abbrev Valid := Sized 4 (Sized 8 (Sized 3 (Sized 11 (· < 256))))

theorem reads (data : File) :
    Reads data tokenProbUpdate (readChances data) (fun xs => xs.flatten.flatten) Valid := by
  have h := Reads.groups (r := kind) (p := readRow data) (P := Sized 8 (Sized 3 (Sized 11 (· < 256))))
    groups Array.flatten Array.flatten (fun k hk => kind_ok k (sizes.2 k hk))
  rw [sizes.1, flatten_twice, show (Array.flatMap Array.flatten : CoeffProbs → _) =
    (fun xs : CoeffProbs => xs.flatten.flatten) from funext flatten_twice] at h
  rw [definition, program]
  exact h

/-- The index formula for an array of rows of equal length. -/
theorem uniform [Inhabited α] {n : Nat} (xs : Array (Array α)) (h : ∀ x ∈ xs, x.size = n) :
    xs.flatten.size = xs.size * n ∧
    ∀ i j, i < xs.size → j < n → xs.flatten[i * n + j]! = xs[i]![j]! := by
  induction xs using push_induction with
  | empty => simp
  | push xs x ih =>
    have hs := h x (by simp)
    obtain ⟨len, get⟩ := ih fun y hy => h y (Array.mem_push.mpr (.inl hy))
    rw [Array.flatten_push, Array.size_push]
    refine ⟨by simp [len, hs, Nat.add_mul], ?_⟩
    intro i j hi hj
    rw [getElem!_pos (xs.push x) i (by simpa using hi)]
    by_cases lt : i < xs.size
    · have a : i * n + j < xs.flatten.size := by
        rw [len]
        exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (i * n)) (by
          simpa [Nat.succ_mul] using Nat.mul_le_mul_right n lt)
      rw [getElem!_pos _ _ (by simp only [Array.size_append]; omega), Array.getElem_append_left a,
        Array.getElem_push_lt lt, ← getElem!_pos, get i j lt hj, getElem!_pos xs i lt]
    · have : i = xs.size := by omega
      subst i
      rw [Array.getElem_push_eq, getElem!_pos _ _ (by rw [Array.size_append, len, hs]; omega),
        Array.getElem_append_right (by omega), getElem!_pos _ _ (by omega)]
      congr 1
      omega

theorem arrange (p : CoeffProbs) (h : Valid p) : byContext p.flatten.flatten = p := by
  have u := uniform p (n := 8) fun k hk => (h.2 k hk).1
  have v := uniform p.flatten (n := 3) fun b hb => by
    obtain ⟨k, hk, hb⟩ := Array.mem_flatten.mp hb
    exact ((h.2 k hk).2 b hb).1
  unfold byContext
  apply Array.ext (by simp [h.1])
  intro k _ hk
  rw [Array.getElem_map, Array.getElem_range]
  have h8 := h.2 p[k] (Array.mem_iff_getElem.mpr ⟨k, hk, rfl⟩)
  apply Array.ext (by simp [h8.1])
  intro b _ hb
  rw [Array.getElem_map, Array.getElem_range]
  have h3 := h8.2 p[k][b] (Array.mem_iff_getElem.mpr ⟨b, hb, rfl⟩)
  apply Array.ext (by simp [h3.1])
  intro i _ hi
  rw [Array.getElem_map, Array.getElem_range]
  have hb' : b < 8 := h8.1 ▸ hb
  have hi' : i < 3 := h3.1 ▸ hi
  rw [show 24 * k + 3 * b + i = (k * 8 + b) * 3 + i by omega,
    v.2 _ _ (by omega) hi', u.2 k b hk hb', getElem!_pos p k hk, getElem!_pos p[k] b hb, getElem!_pos p[k][b] i hi]

theorem entry [Inhabited α] {P : α → Prop} {xs : Array α} (h : ∀ x ∈ xs, P x) (hd : P default) (i : Nat) :
    P xs[i]! := by
  by_cases hi : i < xs.size
  · rw [getElem!_pos xs i hi]
    exact h _ (Array.mem_iff_getElem.mpr ⟨i, hi, rfl⟩)
  · rw [getElem!_neg xs i hi]
    exact hd

theorem bytes (p : CoeffProbs) (h : Valid p) (k : Nat) : small p[k]! := by
  intro b c i
  have mem : ∀ a ∈ p, ∀ d ∈ a, ∀ r ∈ d, ∀ v ∈ r, v < 256 :=
    fun a ha d hd r hr => (((h.2 a ha).2 d hd).2 r hr).2
  have empty {α : Type} {P : α → Prop} : ∀ x ∈ (default : Array α), P x := by
    change ∀ x ∈ (#[] : Array α), P x
    simp
  have hk := entry mem empty k
  have hb := entry hk empty b
  have hc := entry hb empty c
  exact entry hc (by decide) i

end Updates

theorem probabilities : Probabilities := by
  intro d e p g h
  obtain ⟨eq, valid, ge, he⟩ := Updates.reads d.data g rfl h
  rw [eq]
  exact ⟨rfl, Updates.arrange p valid, rfl, Updates.bytes p valid, ge, he⟩

/-- info: 'Kotsubu.Spec.Vp8.Places.probabilities' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms probabilities

end Kotsubu.Spec.Vp8.Places
