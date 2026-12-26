import Spec.GifPlaces

/-! # Why the programs in GifPlaces.lean are right

`fromFile`, `toScreen` and `fewIndices` prove the statements there. The first proof goes along the walk: `Knows` says
what the definition still has to say about the rest of the file. The second one adds what the
screen has at a pixel. -/

namespace Kotsubu.Spec.GifPlaces

open Gif (Control)
open Places (at0)

/- ---- Bytes ---- -/

theorem byte_ok {f : File} {i v : Nat} (h : byte f i = .ok v) : i < f.size ∧ at0 f i = v := by
  unfold byte at h
  split at h
  · rename_i less
    refine ⟨less, ?_⟩
    simp only [Except.ok.injEq] at h
    simp [at0, less, h]
  · cases h

theorem two_ok {f : File} {i v : Nat} (h : little f i 2 = .ok v) : i + 2 ≤ f.size ∧ two f i = v := by
  simp only [little, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i a ha
    split at h
    · cases h
    · rename_i b hb
      split at hb
      · cases hb
      · rename_i c hc
        have := byte_ok ha
        have := byte_ok hc
        simp only [Except.ok.injEq] at h hb
        simp only [two]
        omega

theorem part_ok {f g : File} {i n : Nat} (h : part f i n = .ok g) : i + n ≤ f.size ∧ g = f.extract i (i + n) := by
  simp only [part, rule, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i ok
    split at ok
    · rename_i less
      simp only [Except.ok.injEq] at h
      exact ⟨by simpa using less, h.symm⟩
    · cases ok

theorem at0_get! (f : File) (k : Nat) (h : k < f.size) : (f.get! k).toNat = at0 f k := by
  simp [at0, h, ByteArray.get!, ByteArray.getElem_eq_getElem_data, getElem!_pos]

theorem at0_extract (f : File) (i n k : Nat) (less : i + n ≤ f.size) (h : k < n) : at0 (f.extract i (i + n)) k = at0 f (i + k) := by
  simp [at0, ByteArray.getElem_extract, show i + k < f.size by omega, show k < min (i + n) f.size - i by omega]

theorem at0_append (a b : File) (k : Nat) : at0 (a ++ b) k = if k < a.size then at0 a k else at0 b (k - a.size) := by
  unfold at0
  by_cases h : k < a.size
  · simp [h, ByteArray.getElem_append_left, show k < a.size + b.size by omega]
  · by_cases h2 : k < a.size + b.size
    · simp [h, h2, ByteArray.getElem_append_right (Nat.le_of_not_lt h), show k - a.size < b.size by omega]
    · simp [h, h2, show ¬ k - a.size < b.size by omega]

theorem file_ext {a b : File} (size : a.size = b.size) (same : ∀ k, k < a.size → at0 a k = at0 b k) : a = b := by
  apply ByteArray.ext_getElem size
  intro k h1 h2
  have := same k h1
  simpa [at0, h1, h2, UInt8.toNat_inj] using this

/- ---- Sub-blocks ---- -/

/-- The bytes of all sub-blocks -/
def cat (bs : List File) : File := bs.foldl (· ++ ·) .empty

theorem foldl_cat (a : File) (bs : List File) : bs.foldl (· ++ ·) a = a ++ cat bs := by
  induction bs generalizing a with
  | nil => simp [cat]
  | cons b bs ih => simp only [cat, List.foldl_cons]; rw [ih, ih (.empty ++ b)]; simp [ByteArray.append_assoc]

theorem cat_cons (b : File) (bs : List File) : cat (b :: bs) = b ++ cat bs := by
  simp only [cat, List.foldl_cons]
  rw [foldl_cat]
  simp [cat]

theorem blocks_ok {f : File} {most i next : Nat} {bs : List File} (h : Gif.subBlocks f (most + 1) i = .ok (bs, next)) :
    i < f.size ∧ ((at0 f i = 0 ∧ bs = [] ∧ next = i + 1) ∨
      (at0 f i ≠ 0 ∧ i + 1 + at0 f i ≤ f.size ∧ ∃ others, bs = f.extract (i + 1) (i + 1 + at0 f i) :: others ∧
        Gif.subBlocks f most (i + 1 + at0 f i) = .ok (others, next))) := by
  simp only [Gif.subBlocks, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i size hs
    obtain ⟨less, rfl⟩ := byte_ok hs
    refine ⟨less, ?_⟩
    split at h
    · rename_i zero
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      exact .inl ⟨zero, h.1.symm, h.2.symm⟩
    · rename_i more
      split at h
      · cases h
      · rename_i block hb
        obtain ⟨fits, rfl⟩ := part_ok hb
        split at h
        · cases h
        · rename_i r hr
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          exact .inr ⟨more, fits, r.1, h.1.symm, by rw [hr, ← h.2]⟩

/-- Go on with the joined data. -/
def go (f : File) (s : Join) : Nat → Join
  | 0 => s
  | n + 1 => (go f s n).step f

theorem join_go (f : File) (i n : Nat) : join f i n = go f { «at» := i } n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [join, go, ih]

theorem go_add (f : File) (s : Join) (a b : Nat) : go f s (a + b) = go f (go f s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => rw [← Nat.add_assoc]; simp only [go, ih]

theorem go_ended (f : File) (s : Join) (n : Nat) (h : s.ended = true) : go f s n = s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [go, ih, Join.step, h]

theorem go_all {f : File} {most i next : Nat} {bs : List File} (h : Gif.subBlocks f most i = .ok (bs, next))
    (s : Join) (at_eq : s.at = i) (more : s.ended = false) :
    ∃ n, (go f s n).ended = true ∧ (go f s n).size = s.size + (cat bs).size ∧ (∀ k, k < s.size → (go f s n).source k = s.source k) ∧
      ∀ k, k < (cat bs).size → at0 (cat bs) k = at0 f ((go f s n).source (s.size + k)) := by
  induction most generalizing i bs s with
  | zero => simp [Gif.subBlocks] at h
  | succ most ih =>
    obtain ⟨less, ⟨zero, rfl, _⟩ | ⟨some, fits, others, rfl, rest⟩⟩ := blocks_ok h
    · refine ⟨1, ?_⟩
      simp [go, Join.step, more, at_eq, zero, cat]
    · have one : s.step f = { s with
        «at» := i + 1 + at0 f i, size := s.size + at0 f i, source := fun k => if s.size ≤ k ∧ k < s.size + at0 f i then i + 1 + (k - s.size) else s.source k } := by
        have : min (at0 f i) (f.size - (i + 1)) = at0 f i := by omega
        simp [Join.step, more, at_eq, some, this]
      obtain ⟨n, ended, size, old, new⟩ := ih rest (s.step f) (by rw [one]) (by rw [one]; exact more)
      have size1 : (f.extract (i + 1) (i + 1 + at0 f i)).size = at0 f i := by simp; omega
      refine ⟨1 + n, ?_⟩
      rw [go_add]
      show (go f (s.step f) n).ended = true ∧ _
      refine ⟨ended, ?_, ?_, ?_⟩
      · rw [show go f s 1 = s.step f from rfl, size, cat_cons, ByteArray.size_append, size1, one]
        simp only; omega
      · intro k hk
        rw [show go f s 1 = s.step f from rfl, old k (by rw [one]; simp only; omega), one]
        simp only
        rw [ite_eq_right (by omega)]
      · intro k hk
        rw [cat_cons, ByteArray.size_append, size1] at hk
        rw [show go f s 1 = s.step f from rfl, cat_cons, at0_append, size1]
        split
        · rename_i first
          rw [at0_extract _ _ _ _ fits first, old (s.size + k) (by rw [one]; simp only; omega), one]
          simp only
          rw [ite_eq_left (by omega)]
          congr 1; omega
        · rename_i later
          rw [new (k - at0 f i) (by omega), one]
          simp only
          congr 2; omega

/-- The joined data is that of the definition. -/
theorem joined_eq {f : File} {most i next : Nat} {bs : List File} (h : Gif.subBlocks f most i = .ok (bs, next)) :
    Joined f i (cat bs) ∧ ∀ data, Joined f i data → data = cat bs := by
  obtain ⟨n, ended, size, -, bytes⟩ := go_all h { «at» := i } rfl rfl
  simp only [Nat.zero_add] at size bytes
  refine ⟨⟨n, ?_⟩, ?_⟩
  · simp only [join_go]
    exact ⟨ended, size.symm, fun k hk => bytes k (size ▸ hk)⟩
  · rintro data ⟨k, last⟩
    simp only [join_go] at last
    obtain ⟨last, size', bytes'⟩ := last
    have : go f { «at» := i } k = go f { «at» := i } n := by
      rcases Nat.le_total k n with less | less
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le less
        rw [go_add, go_ended _ _ _ last]
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le less
        rw [go_add, go_ended _ _ _ ended]
    rw [this] at size' bytes'
    apply file_ext (by omega)
    intro j hj
    rw [bytes' j (by omega), bytes j (by omega)]

theorem ok_bind {x : Read α} {g : α → Read β} {b : β} (h : x >>= g = .ok b) : ∃ a, x = .ok a ∧ g a = .ok b := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem rule_ok {name : String} {holds : Bool} {u : Unit} (h : rule name holds = .ok u) : holds = true := by
  unfold rule at h
  split at h
  · assumption
  · cases h

/- ---- Images ---- -/

theorem table_ok {f : File} {i packed j : Nat} {t : Option (Array Light)} (h : Gif.colorTable f i packed = .ok (t, j)) :
    (packed < 128 ∧ t = none ∧ j = i) ∨
    (128 ≤ packed ∧ j = i + 3 * tableSize packed ∧ i + 3 * tableSize packed ≤ f.size ∧
      ∀ found : Found, found.table = i → 0 < i → found.colors = tableSize packed → t = some (found.lights f)) := by
  unfold Gif.colorTable at h
  split at h
  · rename_i less
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact .inl ⟨less, h.1.symm, h.2.symm⟩
  · rename_i more
    obtain ⟨table, ht, h⟩ := ok_bind h
    obtain ⟨fits, rfl⟩ := part_ok ht
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    refine .inr ⟨by omega, h.2.symm, fits, ?_⟩
    rintro found rfl one colors
    rw [← h.1]
    simp only [Found.lights, show ¬ found.table = 0 by omega, ite_false]
    refine congrArg some (Array.ext ?_ ?_)
    · simp [colors, tableSize]
    · intro k h1 h2
      have hk : k < 2 ^ (packed % 8 + 1) := by simpa using h1
      have get (j : Nat) (hj : j < 3 * 2 ^ (packed % 8 + 1)) :
          ((f.extract found.table (found.table + 3 * 2 ^ (packed % 8 + 1))).get! j).toNat = at0 f (found.table + j) := by
        rw [at0_get! _ _ (by simp; omega), at0_extract _ _ _ _ fits hj]
      simp only [Array.getElem_ofFn]
      rw [get _ (by omega), get _ (by omega), get _ (by omega)]
      simp only [Nat.add_assoc]

theorem lights_eq {f : File} {a b : Found} (table : a.table = b.table) (colors : a.colors = b.colors) : a.lights f = b.lights f := by
  cases a; cases b
  simp only at table colors
  subst table colors
  rfl

theorem image_ok {f : File} {s : Walk} {frame : Gif.Frame} {next : Nat} (here : at0 f s.at = 0x2c) (inside : s.at < f.size) (block : s.status = .block)
    (h : Gif.image f s.at = .ok (frame, next)) :
    let t := s.step f
    t = { s with status := .image, «at» := t.image.data, control := {}, image := t.image } ∧
    s.at + 12 ≤ f.size ∧ s.at < t.image.data ∧
    t.image.control = s.control ∧ t.image.place = frame.place ∧ t.image.interlaced = frame.interlaced ∧ t.image.bits = frame.bits ∧
    (∀ table, (s.table = 0 → s.colors = 2) → table = ({ table := s.table, colors := s.colors } : Found).lights f →
      frame.colors.getD table = t.image.lights f) ∧
    (t.image.table = 0 → (s.table = 0 → s.colors = 2) → t.image.colors = 2) ∧
    ∃ bs, Gif.subBlocks f f.size t.image.data = .ok (bs, next) ∧ frame.data = cat bs := by
  unfold Gif.image at h
  obtain ⟨x, hx, h⟩ := ok_bind h
  obtain ⟨y, hy, h⟩ := ok_bind h
  obtain ⟨w, hw, h⟩ := ok_bind h
  obtain ⟨hh, hhh, h⟩ := ok_bind h
  obtain ⟨packed, hp, h⟩ := ok_bind h
  obtain ⟨⟨colors, behind⟩, hc, h⟩ := ok_bind h
  obtain ⟨bits, hb, h⟩ := ok_bind h
  obtain ⟨⟨bs, next'⟩, hs, h⟩ := ok_bind h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨-, rfl⟩ := two_ok hx
  obtain ⟨-, rfl⟩ := two_ok hy
  obtain ⟨-, rfl⟩ := two_ok hw
  obtain ⟨-, rfl⟩ := two_ok hhh
  obtain ⟨-, rfl⟩ := byte_ok hp
  obtain ⟨bits_in, rfl⟩ := byte_ok hb
  have more : behind + 1 < f.size := by
    cases hsize : f.size with
    | zero => omega
    | succ n => rw [hsize] at hs; rw [← hsize]; exact (blocks_ok hs).1
  have behind_eq : behind = s.at + 10 + if 128 ≤ at0 f (s.at + 9) then 3 * tableSize (at0 f (s.at + 9)) else 0 := by
    rcases table_ok hc with ⟨a, -, c⟩ | ⟨a, c, -⟩
    · rw [c, ite_eq_right (by omega)]
    · rw [c, ite_eq_left a]
  have step : s.step f = { s with
      status := .image, «at» := behind + 1, control := {}
      image := {
        control := s.control
        place := ⟨two f (s.at + 1), two f (s.at + 3), two f (s.at + 5), two f (s.at + 7)⟩
        interlaced := at0 f (s.at + 9) / 64 % 2 = 1
        table := if 128 ≤ at0 f (s.at + 9) then s.at + 10 else s.table
        colors := if 128 ≤ at0 f (s.at + 9) then tableSize (at0 f (s.at + 9)) else s.colors
        bits := at0 f behind
        data := behind + 1 } } := by
    rw [behind_eq]
    simp [Walk.step, block, here, show ¬ f.size ≤ s.at by omega]
  rw [step]
  refine ⟨rfl, by omega, by simp only; omega, rfl, rfl, rfl, rfl, ?_, ?_, bs, hs, rfl⟩
  · intro table two' eq
    simp only
    rcases table_ok hc with ⟨a, rfl, c⟩ | ⟨a, c, -, get⟩
    · subst eq
      have no : ¬ 128 ≤ at0 f (s.at + 9) := by omega
      exact lights_eq (ite_eq_right no).symm (ite_eq_right no).symm
    · rw [get { table := s.at + 10, colors := tableSize (at0 f (s.at + 9)) } rfl (by omega) rfl]
      exact lights_eq (ite_eq_left a).symm (ite_eq_left a).symm
  · simp only
    split
    · intro h; omega
    · intro a b; exact b a

/- ---- Extensions ---- -/

theorem control_ok {f : File} {most i next : Nat} {bs : List File} {c : Control} (h : Gif.subBlocks f most (i + 2) = .ok (bs, next))
    (ok : Gif.control bs = .ok c) :
    c = { transparent := if at0 f (i + 3) % 2 = 1 then some (at0 f (i + 6)) else none
          after := Gif.disposal (at0 f (i + 3) / 4 % 8), delay := two f (i + 4) } := by
  cases most with
  | zero => simp [Gif.subBlocks] at h
  | succ most =>
    unfold Gif.control at ok
    split at ok
    · rename_i d
      obtain ⟨-, ⟨-, no, -⟩ | ⟨some, fits, others, eq, -⟩⟩ := blocks_ok h
      · cases no
      · obtain ⟨rfl, -⟩ := List.cons.inj eq
        obtain ⟨u, size, ok⟩ := ok_bind ok
        obtain ⟨p, hp, ok⟩ := ok_bind ok
        obtain ⟨delay, hd, ok⟩ := ok_bind ok
        obtain ⟨index, hi, ok⟩ := ok_bind ok
        have size : at0 f (i + 2) = 4 := by
          have := rule_ok size
          simp at this
          omega
        obtain ⟨-, rfl⟩ := byte_ok hp
        obtain ⟨-, rfl⟩ := two_ok hd
        obtain ⟨-, rfl⟩ := byte_ok hi
        simp only [pure, Except.pure, Except.ok.injEq] at ok
        have get (k : Nat) (hk : k < 4) : at0 (f.extract (i + 2 + 1) (i + 2 + 1 + at0 f (i + 2))) k = at0 f (i + 3 + k) := by
          rw [at0_extract _ _ _ _ fits (by omega)]
        rw [← ok, get 0 (by omega), get 3 (by omega)]
        simp only [two]
        rw [get 1 (by omega), get (1 + 1) (by omega)]
    · cases ok

theorem hasAt_extract {f : File} {i n : Nat} {text : List Nat} (fits : i + n ≤ f.size) (size : n = text.length) :
    hasAt (f.extract i (i + n)) 0 text = hasAt f i text := by
  subst size
  have : (f.extract i (i + text.length)).size = text.length := by simp; omega
  simp only [hasAt, this, Nat.zero_add, Nat.le_refl, fits, decide_true, Bool.true_and]
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  have same (k : Nat) (hk : k < text.length) : ((f.extract i (i + text.length)).get! k).toNat = (f.get! (i + k)).toNat := by
    rw [at0_get! _ _ (by omega), at0_get! _ _ (by omega), at0_extract _ _ _ _ fits hk]
  constructor
  · rintro all ⟨b, k⟩ mem
    have hk := (List.mem_zipIdx mem).2.1
    have := all _ mem
    simp only at this ⊢
    rw [← same k (by omega)]; exact this
  · rintro all ⟨b, k⟩ mem
    have hk := (List.mem_zipIdx mem).2.1
    have := all _ mem
    simp only at this ⊢
    rw [same k (by omega)]; exact this

theorem loops_ok {f : File} {i most next : Nat} {bs : List File} (h : Gif.subBlocks f (most + 2) (i + 2) = .ok (bs, next)) :
    Gif.loops (.extension (at0 f (i + 1)) bs) = if saysPlays f (i + 1) then some (two f (i + 16)) else none := by
  obtain ⟨less, ⟨zero, rfl, -⟩ | ⟨some1, fits, others, rfl, rest⟩⟩ := blocks_ok h
  · simp [Gif.loops, saysPlays, zero]
  · obtain ⟨less2, ⟨zero, rfl, -⟩ | ⟨some2, fits2, others, rfl, -⟩⟩ := blocks_ok rest
    · by_cases eleven : at0 f (i + 2) = 11
      · rw [eleven] at zero
        simp [Gif.loops, saysPlays, show at0 f (i + 1 + 13) = 0 from zero]
      · simp [Gif.loops, saysPlays, eleven]
    · by_cases label : at0 f (i + 1) = 0xff
      · have size1 : (f.extract (i + 2 + 1) (i + 2 + 1 + at0 f (i + 2))).size = at0 f (i + 2) := by simp; omega
        rw [label]
        simp only [Gif.loops, size1, saysPlays, label]
        by_cases eleven : at0 f (i + 2) = 11
        · rw [eleven] at fits2 fits ⊢
          have same (text : List Nat) (n : text.length = 11) : hasAt (f.extract (i + 2 + 1) (i + 2 + 1 + 11)) 0 text = hasAt f (i + 1 + 2) text :=
            hasAt_extract fits n.symm
          rw [List.any_cons, List.any_cons, List.any_nil, same _ (by decide), same _ (by decide)]
          have size2 : (f.extract (i + 2 + 1 + 11 + 1) (i + 2 + 1 + 11 + 1 + at0 f (i + 2 + 1 + 11))).size = at0 f (i + 2 + 1 + 11) := by simp; omega
          rw [size2]
          by_cases three : at0 f (i + 2 + 1 + 11) = 3
          · rw [three] at fits2 ⊢
            have one : hasAt (f.extract (i + 2 + 1 + 11 + 1) (i + 2 + 1 + 11 + 1 + 3)) 0 [1] = decide (at0 f (i + 15) = 1) := by
              have : (f.extract (i + 2 + 1 + 11 + 1) (i + 2 + 1 + 11 + 1 + 3)).size = 3 := by simp; omega
              simp only [hasAt, this, List.zipIdx, List.all_cons, List.all_nil, List.length_cons, List.length_nil]
              rw [at0_get! _ _ (by omega), at0_extract _ _ _ _ fits2 (by omega)]
              simp [Nat.add_assoc]
              rfl
            have number : little (f.extract (i + 2 + 1 + 11 + 1) (i + 2 + 1 + 11 + 1 + 3)) 1 2 = .ok (two f (i + 16)) := by
              have get (k : Nat) (hk : k < 3) : byte (f.extract (i + 2 + 1 + 11 + 1) (i + 2 + 1 + 11 + 1 + 3)) k = .ok (at0 f (i + 15 + k)) := by
                rw [Places.byte_at _ _ (by simp; omega), at0_extract _ _ _ _ fits2 hk]
              simp only [little, get 1 (by omega), get (1 + 1) (by omega), bind, Except.bind, pure, Except.pure, two]
              simp [Nat.add_assoc]
            rw [one, number]
            simp [Except.toOption, Nat.add_assoc]
          · simp [three]
        · simp [eleven]
      · have : Gif.loops (.extension (at0 f (i + 1)) (f.extract (i + 2 + 1) (i + 2 + 1 + at0 f (i + 2)) ::
            f.extract (i + 2 + 1 + at0 f (i + 2) + 1) (i + 2 + 1 + at0 f (i + 2) + 1 + at0 f (i + 2 + 1 + at0 f (i + 2))) :: others)) = none := by
          unfold Gif.loops
          split
          · rename_i eq
            simp only [Gif.Block.extension.injEq] at eq
            exact absurd eq.1 label
          · rfl
        rw [this]
        simp [saysPlays, label]

/- ---- The walk ---- -/

theorem step_colors {frame : Gif.Frame} {table t : Array Light} {w h : Nat} {c : Control} (eq : frame.colors.getD table = t) :
    frame.step w h table c = Gif.Frame.step { frame with colors := none } w h t c := by
  subst eq
  rfl

theorem step_facts {frame : Gif.Frame} {table : Array Light} {w h : Nat} {c : Control} {step : Step} (ok : frame.step w h table c = .ok step) :
    1 ≤ frame.bits ∧ frame.bits ≤ 8 ∧ frame.place.x + frame.place.w ≤ w ∧ frame.place.y + frame.place.h ≤ h ∧ step.time = 10 * c.delay := by
  unfold Gif.Frame.step at ok
  obtain ⟨_, fits, ok⟩ := ok_bind ok
  obtain ⟨indices, codes, ok⟩ := ok_bind ok
  have fits := rule_ok fits
  have bits := rule_ok (ok_bind codes).choose_spec.1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at fits bits
  refine ⟨bits.1, bits.2, fits.1, fits.2, ?_⟩
  split at ok
  · simp only [pure, Except.pure, Except.ok.injEq] at ok
    rw [← ok]
  · obtain ⟨_, _, ok⟩ := ok_bind ok
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    rw [← ok]

/-- A number of plays, or none for ever -/
def times (plays : Nat) : Option Nat := if plays = 0 then none else some plays

/-- How often it plays, if the blocks before say this -/
def playsAfter (plays : Nat) (bs : List Gif.Block) : Option Nat :=
  match (bs.filterMap Gif.loops).getLast? with
  | none => times plays
  | some 0 => none
  | some n => some (n + 1)

theorem playsAfter_cons (plays : Nat) (b : Gif.Block) (bs : List Gif.Block) :
    playsAfter plays (b :: bs) = playsAfter (match Gif.loops b with | none => plays | some n => if n = 0 then 0 else n + 1) bs := by
  unfold playsAfter
  cases h : Gif.loops b with
  | none => simp [h]
  | some n =>
    simp only [List.filterMap_cons, h, List.getLast?_cons]
    cases (bs.filterMap Gif.loops).getLast? with
    | some k => cases k <;> rfl
    | none => cases n <;> simp [times]

/-- What the definition says about the blocks from place i on, after so many images -/
def Rest (f : File) (m : Movie) (table : Array Light) (i images plays : Nat) (control : Control) : Prop :=
  ∃ most bs c, Gif.blocks f most i = .ok bs ∧ Gif.frames m.w m.h table c bs = .ok (m.steps.drop images) ∧
    images ≤ m.steps.length ∧ control = c.getD {} ∧ m.plays = playsAfter plays bs

/-- The image is that of the next step. -/
def Here (f : File) (m : Movie) (s : Walk) : Prop :=
  (s.image.table = 0 → s.image.colors = 2) ∧
  ∃ bs next step, Gif.subBlocks f f.size s.image.data = .ok (bs, next) ∧ m.steps[s.images]? = some step ∧
    (s.image.frame (cat bs)).step m.w m.h (s.image.lights f) s.image.control = .ok step

def Knows (f : File) (m : Movie) (table : Array Light) (s : Walk) : Prop :=
  (s.table = 0 → s.colors = 2) ∧ table = ({ table := s.table, colors := s.colors } : Found).lights f ∧
  match s.status with
  | .block => Rest f m table s.at s.images s.plays s.control
  | .extension => ∃ most bs next, Gif.subBlocks f most s.at = .ok (bs, next) ∧ Rest f m table next s.images s.plays s.control
  | .image => (∃ most bs next, Gif.subBlocks f most s.at = .ok (bs, next) ∧ Rest f m table next (s.images + 1) s.plays s.control) ∧ Here f m s
  | .ended => s.images = m.steps.length ∧ m.plays = times s.plays
  | .damaged => False

/-- What the next block is, if there is one -/
theorem rest_ok {f : File} {m : Movie} {table : Array Light} {i images plays : Nat} {control : Control} (rest : Rest f m table i images plays control) :
    i < f.size ∧
    ((at0 f i = 0x3b ∧ images = m.steps.length ∧ m.plays = times plays) ∨
     (at0 f i = 0x2c ∧ ∃ frame next step, Gif.image f i = .ok (frame, next) ∧ m.steps[images]? = some step ∧
        frame.step m.w m.h table control = .ok step ∧ Rest f m table next (images + 1) plays {}) ∨
     (at0 f i = 0x21 ∧ ∃ most bs next, Gif.subBlocks f most (i + 2) = .ok (bs, next) ∧
        Rest f m table next images (if saysPlays f (i + 1) then (if two f (i + 16) = 0 then 0 else two f (i + 16) + 1) else plays)
          (if at0 f (i + 1) = 0xf9 then
            { transparent := if at0 f (i + 3) % 2 = 1 then some (at0 f (i + 6)) else none
              after := Gif.disposal (at0 f (i + 3) / 4 % 8), delay := two f (i + 4) }
          else if at0 f (i + 1) < 0x80 then {} else control))) := by
  obtain ⟨most, bs, c, blocks, frames, less, rfl, plays_eq⟩ := rest
  cases most with
  | zero => cases blocks
  | succ most =>
    unfold Gif.blocks at blocks
    obtain ⟨b, hb, blocks⟩ := ok_bind blocks
    obtain ⟨inside, rfl⟩ := byte_ok hb
    refine ⟨inside, ?_⟩
    split at blocks
    · rename_i eq
      simp only [pure, Except.pure, Except.ok.injEq] at blocks
      subst blocks
      simp only [Gif.frames, pure, Except.pure, Except.ok.injEq] at frames
      have : m.steps.length ≤ images := by simpa using frames.symm
      exact .inl ⟨eq, by omega, plays_eq⟩
    · rename_i eq
      obtain ⟨⟨frame, next⟩, image, blocks⟩ := ok_bind blocks
      obtain ⟨others, hothers, blocks⟩ := ok_bind blocks
      simp only [pure, Except.pure, Except.ok.injEq] at blocks
      subst blocks
      unfold Gif.frames at frames
      obtain ⟨step, hstep, frames⟩ := ok_bind frames
      obtain ⟨steps, hsteps, frames⟩ := ok_bind frames
      simp only [pure, Except.pure, Except.ok.injEq] at frames
      have get : m.steps[images]? = some step := by
        have := congrArg (·[0]?) frames
        simpa using this.symm
      have length : images < m.steps.length := (List.getElem?_eq_some_iff.mp get).1
      refine .inr (.inl ⟨eq, frame, next, step, image, get, hstep, most, others, none, hothers, ?_, by omega, rfl, ?_⟩)
      · rw [hsteps, ← List.tail_drop, ← frames]; rfl
      · rw [plays_eq, playsAfter_cons]; rfl
    · rename_i eq
      obtain ⟨label, hl, blocks⟩ := ok_bind blocks
      obtain ⟨more, rfl⟩ := byte_ok hl
      obtain ⟨⟨data, next⟩, sub, blocks⟩ := ok_bind blocks
      obtain ⟨others, hothers, blocks⟩ := ok_bind blocks
      simp only [pure, Except.pure, Except.ok.injEq] at blocks
      subst blocks
      have plays' : m.plays = playsAfter (if saysPlays f (i + 1) then (if two f (i + 16) = 0 then 0 else two f (i + 16) + 1) else plays) others := by
        rw [plays_eq, playsAfter_cons]
        obtain ⟨k, hk⟩ : ∃ k, f.size = k + 2 := ⟨f.size - 2, by omega⟩
        rw [loops_ok (hk ▸ sub)]
        congr 1
        by_cases says : saysPlays f (i + 1) <;> simp [says]
      refine .inr (.inr ⟨eq, f.size, data, next, sub, ?_⟩)
      by_cases nine : at0 f (i + 1) = 0xf9
      · rw [nine] at frames
        simp only [Gif.frames] at frames
        obtain ⟨_, _, frames⟩ := ok_bind frames
        obtain ⟨new, hnew, frames⟩ := ok_bind frames
        refine ⟨most, others, some new, hothers, frames, less, ?_, plays'⟩
        rw [ite_eq_left nine]
        exact (control_ok sub hnew).symm
      · unfold Gif.frames at frames
        split at frames
        · rename_i e; cases e
        · rename_i e; cases e
        · rename_i e; simp only [List.cons.injEq, Gif.Block.extension.injEq] at e; exact absurd e.1.1 nine
        · rename_i e
          simp only [List.cons.injEq, Gif.Block.extension.injEq] at e
          obtain ⟨⟨rfl, -⟩, rfl⟩ := e
          refine ⟨most, _, _, hothers, frames, less, ?_, plays'⟩
          rw [ite_eq_right nine]
          split <;> rfl
    · cases blocks

theorem knows_step {f : File} {m : Movie} {table : Array Light} {s : Walk} (knows : Knows f m table s) :
    Knows f m table (s.step f) ∧ (s.status ≠ .ended → s.at < f.size ∧ ((s.step f).status = .ended ∨ s.at < (s.step f).at)) := by
  obtain ⟨own, colors, knows⟩ := knows
  cases hs : s.status with
  | damaged => rw [hs] at knows; exact knows.elim
  | ended =>
    rw [hs] at knows
    have : s.step f = s := by simp [Walk.step, hs]
    rw [this]
    refine ⟨⟨own, colors, ?_⟩, by simp⟩
    rw [hs]; exact knows
  | block =>
    rw [hs] at knows
    obtain ⟨inside, ⟨trailer, images, plays⟩ | ⟨here, frame, next, step, image, get, hstep, rest⟩ | ⟨here, most, bs, next, sub, rest⟩⟩ := rest_ok knows
    · have : s.step f = { s with status := .ended } := by
        simp [Walk.step, hs, trailer, show ¬ f.size ≤ s.at by omega]
      rw [this]
      exact ⟨⟨own, colors, images, plays⟩, fun _ => ⟨inside, .inl rfl⟩⟩
    · obtain ⟨eq, _, behind, control, place, interlaced, bits, lights, two', bs, sub, data⟩ := image_ok here inside hs image
      have less := (List.getElem?_eq_some_iff.mp get).1
      generalize s.step f = t at *
      rw [eq]
      refine ⟨⟨own, colors, ⟨f.size, bs, next, sub, ?_⟩, fun zero => two' zero own, bs, next, step, sub, get, ?_⟩, fun _ => ⟨inside, .inr behind⟩⟩
      · exact rest
      · simp only [Found.frame, control, place, interlaced, bits, ← data]
        rw [← hstep, step_colors (lights table own colors)]
    · have : s.step f = { s with
          status := .extension, «at» := s.at + 2
          control := if at0 f (s.at + 1) = 0xf9 then
              { transparent := if at0 f (s.at + 3) % 2 = 1 then some (at0 f (s.at + 6)) else none
                after := Gif.disposal (at0 f (s.at + 3) / 4 % 8), delay := two f (s.at + 4) }
            else if at0 f (s.at + 1) < 0x80 then {} else s.control
          plays := if saysPlays f (s.at + 1) then (if two f (s.at + 16) = 0 then 0 else two f (s.at + 16) + 1) else s.plays } := by
        simp [Walk.step, hs, here, show ¬ f.size ≤ s.at by omega]
      rw [this]
      exact ⟨⟨own, colors, most, bs, next, sub, rest⟩, fun _ => ⟨inside, .inr (by simp only; omega)⟩⟩
  | extension =>
    rw [hs] at knows
    obtain ⟨most, bs, next, sub, rest⟩ := knows
    cases most with
    | zero => simp [Gif.subBlocks] at sub
    | succ most =>
      obtain ⟨inside, ⟨zero, -, rfl⟩ | ⟨some, fits, others, -, sub⟩⟩ := blocks_ok sub
      · have : s.step f = { s with status := .block, «at» := s.at + 1 } := by
          simp [Walk.step, hs, zero, show ¬ f.size ≤ s.at by omega]
        rw [this]
        exact ⟨⟨own, colors, rest⟩, fun _ => ⟨inside, .inr (by simp only; omega)⟩⟩
      · have : s.step f = { s with «at» := s.at + 1 + at0 f s.at } := by
          simp [Walk.step, hs, some, show ¬ f.size ≤ s.at by omega]
        rw [this]
        refine ⟨⟨own, colors, ?_⟩, fun _ => ⟨inside, .inr (by simp only; omega)⟩⟩
        simp only [hs]
        exact ⟨most, others, next, sub, rest⟩
  | image =>
    rw [hs] at knows
    obtain ⟨⟨most, bs, next, sub, rest⟩, image⟩ := knows
    cases most with
    | zero => simp [Gif.subBlocks] at sub
    | succ most =>
      obtain ⟨inside, ⟨zero, -, rfl⟩ | ⟨some, fits, others, -, sub⟩⟩ := blocks_ok sub
      · have : s.step f = { s with status := .block, «at» := s.at + 1, images := s.images + 1 } := by
          simp [Walk.step, hs, zero, show ¬ f.size ≤ s.at by omega]
        rw [this]
        exact ⟨⟨own, colors, rest⟩, fun _ => ⟨inside, .inr (by simp only; omega)⟩⟩
      · have : s.step f = { s with «at» := s.at + 1 + at0 f s.at } := by
          simp [Walk.step, hs, some, show ¬ f.size ≤ s.at by omega]
        rw [this]
        refine ⟨⟨own, colors, ?_⟩, fun _ => ⟨inside, .inr (by simp only; omega)⟩⟩
        simp only [hs]
        exact ⟨⟨most, others, next, sub, rest⟩, image⟩

theorem knows_all {f : File} {m : Movie} (valid : readGif f = .ok m) :
    m.w = two f 6 ∧ m.h = two f 8 ∧ ∃ table, ∀ n, Knows f m table (walk f n) := by
  unfold readGif at valid
  obtain ⟨_, _, valid⟩ := ok_bind valid
  obtain ⟨w, hw, valid⟩ := ok_bind valid
  obtain ⟨h, hh, valid⟩ := ok_bind valid
  obtain ⟨_, _, valid⟩ := ok_bind valid
  obtain ⟨packed, hp, valid⟩ := ok_bind valid
  obtain ⟨⟨table, i⟩, ht, valid⟩ := ok_bind valid
  obtain ⟨blocks, hb, valid⟩ := ok_bind valid
  obtain ⟨steps, hsteps, valid⟩ := ok_bind valid
  obtain ⟨_, _, valid⟩ := ok_bind valid
  simp only [pure, Except.pure, Except.ok.injEq] at valid
  subst valid
  obtain ⟨-, rfl⟩ := two_ok hw
  obtain ⟨-, rfl⟩ := two_ok hh
  obtain ⟨-, rfl⟩ := byte_ok hp
  refine ⟨rfl, rfl, table.getD (#[.solid 0 0 0, .solid 255 255 255] ++ .replicate 254 default), fun n => ?_⟩
  induction n with
  | succ n ih => exact (knows_step ih).1
  | zero =>
    have start : Rest f { kind := .gif, w := two f 6, h := two f 8, steps, plays := Gif.plays blocks }
        (table.getD (#[.solid 0 0 0, .solid 255 255 255] ++ .replicate 254 default)) i 0 1 {} := by
      refine ⟨f.size, blocks, none, hb, hsteps, Nat.zero_le _, rfl, ?_⟩
      simp only [Gif.plays, playsAfter]
      rfl
    unfold walk Walk.start
    rcases table_ok ht with ⟨less, rfl, rfl⟩ | ⟨more, rfl, -, get⟩
    · have := (rest_ok start).1
      simp only [less, ite_true, show ¬ f.size < 13 by omega, ite_false]
      exact ⟨fun _ => rfl, rfl, start⟩
    · have := (rest_ok start).1
      simp only [show ¬ at0 f 10 < 128 by omega, ite_false, show ¬ f.size < 13 + 3 * tableSize (at0 f 10) by omega]
      refine ⟨fun no => by simp at no, ?_, start⟩
      rw [get { table := 13, colors := tableSize (at0 f 10) } rfl (by omega) rfl]
      rfl

theorem sub_inside {f : File} {most i next : Nat} {bs : List File} (h : Gif.subBlocks f most i = .ok (bs, next)) : i < f.size ∧ i < next := by
  induction most generalizing i bs with
  | zero => simp [Gif.subBlocks] at h
  | succ most ih =>
    obtain ⟨inside, ⟨_, _, rfl⟩ | ⟨_, _, _, _, rest⟩⟩ := blocks_ok h
    · omega
    · have := ih rest
      omega

/-- An image needs 12 bytes, and there is one more in `steps`. -/
theorem rest_room {f : File} {m : Movie} {table : Array Light} {images : Nat} (more : images < m.steps.length) :
    ∀ (most i : Nat) (c : Option Control) (bs : List Gif.Block), Gif.blocks f most i = .ok bs →
      Gif.frames m.w m.h table c bs = .ok (m.steps.drop images) → i + 12 ≤ f.size := by
  intro most
  induction most with
  | zero => intro i c bs blocks; cases blocks
  | succ most ih =>
    intro i c bs blocks frames
    unfold Gif.blocks at blocks
    obtain ⟨b, hb, blocks⟩ := ok_bind blocks
    obtain ⟨inside, rfl⟩ := byte_ok hb
    split at blocks
    · simp only [pure, Except.pure, Except.ok.injEq] at blocks
      subst blocks
      simp only [Gif.frames, pure, Except.pure, Except.ok.injEq] at frames
      have : m.steps.length ≤ images := by simpa using frames.symm
      omega
    · rename_i eq
      obtain ⟨⟨frame, next⟩, image, _⟩ := ok_bind blocks
      exact (image_ok (s := { «at» := i, table := 0, colors := 2 }) eq inside rfl image).2.1
    · obtain ⟨label, hl, blocks⟩ := ok_bind blocks
      obtain ⟨⟨data, next⟩, sub, blocks⟩ := ok_bind blocks
      obtain ⟨others, hothers, blocks⟩ := ok_bind blocks
      simp only [pure, Except.pure, Except.ok.injEq] at blocks
      subst blocks
      have := sub_inside sub
      suffices next + 12 ≤ f.size by omega
      unfold Gif.frames at frames
      split at frames
      · rename_i e; cases e
      · rename_i e; cases e
      · rename_i e
        simp only [List.cons.injEq, Gif.Block.extension.injEq] at e
        obtain ⟨⟨-, rfl⟩, rfl⟩ := e
        obtain ⟨_, _, frames⟩ := ok_bind frames
        obtain ⟨new, _, frames⟩ := ok_bind frames
        exact ih _ _ _ hothers frames
      · rename_i e
        simp only [List.cons.injEq, Gif.Block.extension.injEq] at e
        obtain ⟨⟨-, -⟩, rfl⟩ := e
        exact ih _ _ _ hothers frames
    · cases blocks

theorem ends {f : File} {m : Movie} {table : Array Light} (knows : ∀ n, Knows f m table (walk f n)) : ∃ n, (walk f n).status = .ended := by
  have far (n : Nat) : (walk f n).status = .ended ∨ n ≤ (walk f n).at := by
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      by_cases ended : (walk f n).status = .ended
      · left; show ((walk f n).step f).status = .ended
        simp [Walk.step, ended]
      · rcases (knows_step (knows n)).2 ended with ⟨_, h | h⟩
        · exact .inl h
        · right
          have := ih.resolve_left ended
          show n + 1 ≤ ((walk f n).step f).at
          omega
  refine ⟨f.size, (far f.size).elim id fun h => ?_⟩
  exact Classical.byContradiction fun no => by
    have := ((knows_step (knows f.size)).2 no).1
    omega

theorem fromFile : FromFile := by
  intro f m valid
  obtain ⟨w, h, table, knows⟩ := knows_all valid
  refine ⟨w, h, ends knows, fun n => ?_⟩
  obtain ⟨own, colors, know⟩ := knows n
  simp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro bad; rw [bad] at know; exact know
  · intro block more
    rw [block] at know
    obtain ⟨most, bs, c, blocks, frames, -⟩ := know
    refine ⟨rest_room more most _ c bs blocks frames, ?_⟩
    have know : Rest f m table (walk f n).at (walk f n).images (walk f n).plays (walk f n).control := by
      have := (knows n).2.2; rw [block] at this; exact this
    rcases (rest_ok know).2 with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · omega
    · exact .inr h
    · exact .inl h
  · intro ended; rw [ended] at know; exact know
  · intro image
    rw [image] at know
    obtain ⟨-, -, bs, next, step, sub, get, ok⟩ := know
    refine ⟨(sub_inside sub).1, fun data joined => ?_⟩
    rw [(joined_eq sub).2 data joined]
    obtain ⟨one, eight, across, down, time⟩ := step_facts ok
    exact ⟨one, eight, across, down, step, get, ok, time⟩

/- ---- Rows ---- -/

/-- Every step-th row from `first` on -/
def some_rows (h step first : Nat) : List Nat := (List.range h).filter fun row => row % step = first

theorem some_rows_eq (h step first : Nat) (less : first < step) :
    some_rows h step first = (List.range ((h + step - 1 - first) / step)).map fun k => step * k + first := by
  induction h with
  | zero =>
    simp [some_rows]
    omega
  | succ h ih =>
    simp only [some_rows, List.range_succ, List.filter_append] at ih ⊢
    rw [ih]
    have parts := Nat.div_add_mod h step
    have small := Nat.mod_lt h (show 0 < step by omega)
    by_cases eq : h % step = first
    · have a : (h + step - 1 - first) / step = h / step := by
        rw [show h + step - 1 - first = step * (h / step) + (step - 1) by omega, Nat.mul_add_div (by omega),
            Nat.div_eq_of_lt (show step - 1 < step by omega), Nat.add_zero]
      have b : (h + 1 + step - 1 - first) / step = h / step + 1 := by
        rw [show h + 1 + step - 1 - first = step * (h / step + 1) by rw [Nat.mul_add]; omega, Nat.mul_div_cancel_left _ (by omega)]
      rw [a, b, List.range_succ, List.map_append]
      simp [eq]
      omega
    · have : (h + 1 + step - 1 - first) / step = (h + step - 1 - first) / step := by
        by_cases big : first < h % step
        · rw [show h + 1 + step - 1 - first = step * (h / step + 1) + (h % step - first) by rw [Nat.mul_add]; omega,
            show h + step - 1 - first = step * (h / step + 1) + (h % step - first - 1) by rw [Nat.mul_add]; omega,
            Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt (show h % step - first < step by omega), Nat.div_eq_of_lt (show h % step - first - 1 < step by omega)]
        · rw [show h + 1 + step - 1 - first = step * (h / step) + (h % step + step - first) by omega,
            show h + step - 1 - first = step * (h / step) + (h % step + step - first - 1) by omega,
            Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
                Nat.div_eq_of_lt (show h % step + step - first < step by omega), Nat.div_eq_of_lt (show h % step + step - first - 1 < step by omega)]
      rw [this]
      simp [eq]

theorem idxOf_map (step first n k : Nat) (less : k < n) (positive : 0 < step) :
    ((List.range n).map fun k => step * k + first).idxOf (step * k + first) = k := by
  have nodup : ((List.range n).map fun k => step * k + first).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    refine (List.pairwise_lt_range).imp fun {a b} h => ?_
    have := Nat.mul_lt_mul_of_pos_left h positive
    omega
  have := nodup.idxOf_getElem k (by simpa using less)
  simpa using this

theorem rows_idxOf {h step first y : Nat} (less : first < step) (inside : y < h) (eq : y % step = first) :
    (some_rows h step first).idxOf y = y / step := by
  rw [some_rows_eq _ _ _ less]
  have parts := Nat.div_add_mod y step
  have : y / step < (h + step - 1 - first) / step := by
    rw [Nat.lt_div_iff_mul_lt (by omega), Nat.mul_comm]; omega
  have := idxOf_map step first _ _ this (by omega)
  rwa [show step * (y / step) + first = y by omega] at this

theorem rows_not {h step first y : Nat} (eq : y % step ≠ first) : y ∉ some_rows h step first := by
  simp [some_rows, eq]

theorem rows_mem {h step first y : Nat} (inside : y < h) (eq : y % step = first) : y ∈ some_rows h step first := by
  simp [some_rows, eq, inside]

theorem rows_length (h step first : Nat) (less : first < step) : (some_rows h step first).length = (h + step - 1 - first) / step := by
  rw [some_rows_eq _ _ _ less]; simp

theorem row_eq {y h : Nat} (interlaced : Bool) (inside : y < h) :
    (if interlaced then Gif.interlacedRows h else .range h).idxOf y = dataRow y h interlaced := by
  cases interlaced with
  | false =>
    simp only [dataRow, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
    have := List.nodup_range.idxOf_getElem (xs := List.range h) y (by simpa using inside)
    simpa using this
  | true =>
    have : Gif.interlacedRows h = some_rows h 8 0 ++ (some_rows h 8 4 ++ (some_rows h 4 2 ++ some_rows h 2 1)) := by
      simp [Gif.interlacedRows, some_rows]
    simp only [this, dataRow, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    have l8 := rows_length h 8 0 (by omega)
    have l4 := rows_length h 8 4 (by omega)
    have l2 := rows_length h 4 2 (by omega)
    by_cases a : y % 8 = 0
    · rw [List.idxOf_append, ite_eq_left (rows_mem inside a), rows_idxOf (by omega) inside a, ite_eq_left a]
    · rw [List.idxOf_append, ite_eq_right (rows_not a), ite_eq_right a, l8]
      by_cases b : y % 8 = 4
      · rw [List.idxOf_append, ite_eq_left (rows_mem inside b), rows_idxOf (by omega) inside b, ite_eq_left b]; omega
      · rw [List.idxOf_append, ite_eq_right (rows_not b), ite_eq_right b, l4]
        by_cases c : y % 4 = 2
        · rw [List.idxOf_append, ite_eq_left (rows_mem inside c), rows_idxOf (by omega) inside c, ite_eq_left c]; omega
        · rw [List.idxOf_append, ite_eq_right (rows_not c), ite_eq_right c, l2, rows_idxOf (by omega) inside (by omega)]; omega

/- ---- Pixels ---- -/

theorem make_at {α : Type} [Inhabited α] (w h : Nat) (value : Nat → Nat → α) (x y : Nat) :
    (Grid.make w h value).at x y = if x < w ∧ y < h then value x y else default := by
  unfold Grid.at Grid.get?
  simp only [Grid.make]
  split
  · rename_i inside
    have : y * w + x < w * h := by
      have := Nat.mul_le_mul_left w (show y + 1 ≤ h by omega)
      rw [Nat.mul_add, Nat.mul_comm w y] at this
      omega
    have col : (y * w + x) % w = x := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt inside.1]
    have row : (y * w + x) / w = y := by
      rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt inside.1]; rfl
    simp [this, col, row, inside]
  · rename_i outside
    simp [outside]

theorem map_at {α β : Type} [Inhabited α] [Inhabited β] (g : Grid α) (change : α → β) (x y : Nat) (inside : x < g.w ∧ y < g.h) :
    (g.map change).at x y = change (g.at x y) := by
  unfold Grid.at Grid.get?
  have : y * g.w + x < g.values.size := by
    rw [g.size]
    have := Nat.mul_le_mul_left g.w (show y + 1 ≤ g.h by omega)
    rw [Nat.mul_add, Nat.mul_comm g.w y] at this
    omega
  simp [Grid.map, inside, this]

theorem nearest_level : ∀ v : Fin 256, nearest ((v.val : Rat) * 255 / 255) = UInt8.ofNat v.val := by decide +kernel

theorem level_eq (v : Nat) (h : v < 256) : (nearest ((v : Rat) * 255 / 255)).toNat = v := by
  have := nearest_level ⟨v, h⟩
  simp only at this
  rw [this]
  simp; omega

/-- An opaque pixel of a table -/
theorem solid_number (r g b : Nat) (hr : r < 256) (hg : g < 256) (hb : b < 256) :
    (Light.solid r g b).color.a = 255 ∧ number (Light.solid r g b).color = 0xff000000 + 65536 * r + 256 * g + b := by
  have a : (nearest 255) = 255 := by decide +kernel
  simp only [Light.color, Light.solid, number, a, level_eq r hr, level_eq g hg, level_eq b hb]
  refine ⟨trivial, ?_⟩
  simp

theorem default_number : (default : Light).color = default := by decide +kernel

theorem level_twice : ∀ v : Fin 256, nearest ((v.val : Rat) * 255 / 255 * 255 / 255) = UInt8.ofNat v.val := by decide +kernel

theorem over_opaque (p q : Color) (full : p.a = 255) : p.over q = p := by
  have none : (1 : Rat) - ((255 : UInt8).toNat : Rat) / 255 = 0 := by decide +kernel
  have a : nearest ((255 : UInt8).toNat : Rat) = 255 := by decide +kernel
  have level (v : UInt8) : nearest ((v.toNat : Rat) * 255 / 255 * 255 / 255) = v := by
    have := level_twice ⟨v.toNat, UInt8.toNat_lt v⟩
    simpa using this
  cases p with
  | mk r g b a' =>
    simp only at full
    subst full
    simp only [Color.over, show ¬ (255 : UInt8) = 0 by decide, ite_false, Color.light, Light.over, none, Rat.zero_mul, Rat.add_zero, Light.color, a]
    have : ((255 : UInt8).toNat : Rat) = 255 := by decide +kernel
    simp only [this, level]

theorem dataRow_less {y h : Nat} (interlaced : Bool) (inside : y < h) : dataRow y h interlaced < h := by
  unfold dataRow
  split
  · exact inside
  · split
    · omega
    · split
      · omega
      · split <;> omega

theorem behind_two (a b : Light) (n i : Nat) (less : i < n) : (#[a, b] ++ Array.replicate n (default : Light))[i + 2]! = default := by
  rw [getElem!_pos (#[a, b] ++ Array.replicate n (default : Light)) (i + 2) (by simp; omega), Array.getElem_append_right (by simp), Array.getElem_replicate]

/-- The color of an index: both are transparent, or both are the same opaque color. -/
theorem color_ok {f : File} {image : Found} {index : Nat} (own : image.table = 0 → image.colors = 2)
    (allowed : index < (image.lights f).size ∨ image.control.transparent = some index) :
    let c := (if some index == image.control.transparent then default else (image.lights f)[index]!).color
    (c = default ∧ image.color f index = 0) ∨ (c.a = 255 ∧ number c = image.color f index ∧ image.color f index ≠ 0) := by
  simp only
  by_cases hidden : image.control.transparent = some index
  · left
    simp [hidden, Found.color, default_number]
  · have inside := allowed.resolve_right hidden
    have : (some index == image.control.transparent) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]; exact fun h => hidden h.symm
    simp only [this, Bool.false_eq_true, ite_false]
    by_cases zero : image.table = 0
    · have two' := own zero
      simp only [Found.lights, zero, ite_true] at inside ⊢
      simp only [Found.color, hidden, two', zero, false_or, ite_true]
      match index with
      | 0 =>
        right
        have := solid_number 0 0 0 (by omega) (by omega) (by omega)
        exact ⟨by simpa using this.1, by simpa using this.2, by simp⟩
      | 1 =>
        right
        have := solid_number 255 255 255 (by omega) (by omega) (by omega)
        exact ⟨by simpa using this.1, by simpa using this.2, by simp⟩
      | index + 2 =>
        left
        have less : index < 254 := by simp at inside; omega
        refine ⟨?_, by simp⟩
        rw [behind_two _ _ _ _ less]
        exact default_number
    · have less : index < image.colors := by simpa [Found.lights, zero] using inside
      right
      have get : (image.lights f)[index]! = .solid (at0 f (image.table + 3 * index))
          (at0 f (image.table + 3 * index + 1)) (at0 f (image.table + 3 * index + 2)) := by
        rw [getElem!_pos (image.lights f) index inside]
        simp [Found.lights, zero]
      have solid := solid_number _ _ _ (Places.at0_small f (image.table + 3 * index))
          (Places.at0_small f (image.table + 3 * index + 1)) (Places.at0_small f (image.table + 3 * index + 2))
      have color : image.color f index =
          0xff000000 + 65536 * at0 f (image.table + 3 * index) + 256 * at0 f (image.table + 3 * index + 1) + at0 f (image.table + 3 * index + 2) := by
        simp [Found.color, hidden, zero, show ¬ image.colors ≤ index by omega]
      rw [get, color]
      exact ⟨solid.1, solid.2, Nat.ne_of_gt (Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (Nat.zero_lt_succ _) _) _) _)⟩

theorem lzw_empty {bits : Nat} {data : File} {indices : Array Nat} (ok : lzw bits data 0 = .ok indices) : indices = #[] := by
  unfold lzw at ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  simpa [Lzw.read, pure, Except.pure, eq_comm] using ok

/-- The indices of the definition are in the output of every reader. -/
theorem indices_eq {f : File} {image : Found} {data : File} {output : Nat → Nat} {indices : Array Nat}
    (codes : lzw image.bits data (image.place.w * image.place.h) = .ok indices) (only : ∀ other, Joined f image.data other → other = data)
    (decoded : Decoded f image output) (some : 0 < image.place.w * image.place.h) :
    indices = .ofFn fun i : Fin (image.place.w * image.place.h) => output (Places.front + i) := by
  obtain ⟨other, k, joined, status, colors, sources⟩ := decoded some
  obtain rfl := only other joined
  have bits := rule_ok (ok_bind codes).choose_spec.1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at bits
  have right := Places.statement image.bits other _ k output bits.1 bits.2 some colors sources
  revert right
  cases hs : (Places.after image.bits other (image.place.w * image.place.h) k).status with
  | running => exact absurd hs status
  | complete => intro right; simp only [Places.Right] at right; rw [right] at codes; exact (Except.ok.inj codes).symm
  | short => intro right; simp only [Places.Right] at right; rw [right] at codes; cases codes
  | wrong => intro right; simp only [Places.Right] at right; rw [right] at codes; cases codes

theorem default_color : (default : Color).a = 0 ∧ number default = 0 := by decide

theorem has_iff (r : Rect) (x y : Nat) : r.has x y = true ↔ r.x ≤ x ∧ x < r.x + r.w ∧ r.y ≤ y ∧ y < r.y + r.h := by
  simp [Rect.has, and_assoc]

theorem make_w {α : Type} (w h : Nat) (value : Nat → Nat → α) : (Grid.make w h value).w = w := rfl
theorem make_h {α : Type} (w h : Nat) (value : Nat → Nat → α) : (Grid.make w h value).h = h := rfl

/-- A step whose picture has this color at a pixel, or 0 -/
theorem on_screen (step : Step) (frame before : Picture) (x y color below : Nat) (front : step.front = true)
    (hx : x < before.w) (hy : y < before.h) (same : number (before.at x y) = below)
    (pixel : step.place.has x y = true →
      let c := frame.at (x - step.place.x) (y - step.place.y)
      (c = default ∧ color = 0) ∨ (c.a = 255 ∧ number c = color ∧ color ≠ 0)) :
    let shown := step.show frame before
    let left := step.leave before shown
    let inside := step.place.has x y
    let c := if inside then color else 0
    let value := if c = 0 then below else c
    (left.w = before.w ∧ left.h = before.h) ∧ number (shown.at x y) = value ∧
      number (left.at x y) = match step.after with | .keep => value | .clear => if inside then 0 else value | .restore => below := by
  simp only
  have shown : number ((step.show frame before).at x y) =
      if (if step.place.has x y = true then color else 0) = 0 then below else (if step.place.has x y = true then color else 0) := by
    simp only [Step.show, make_at, hx, hy, and_self, ite_true, front]
    by_cases inside : step.place.has x y = true
    · simp only [inside, ite_true]
      rcases pixel inside with ⟨eq, zero⟩ | ⟨full, eq, some⟩
      · rw [eq]; simp [Color.over, default_color, zero, same]
      · rw [over_opaque _ _ full, eq, ite_eq_right some]
    · simp [inside, same]
  refine ⟨?_, shown, ?_⟩
  · cases h : step.after <;> simp [Step.leave, h, make_w, make_h, Step.show]
  · cases h : step.after with
    | keep => simpa only [Step.leave, h] using shown
    | restore => simpa only [Step.leave, h] using same
    | clear =>
      simp only [Step.leave, h, make_at]
      rw [ite_eq_left (by simp only [Step.show, make_w, make_h]; exact ⟨hx, hy⟩)]
      by_cases inside : step.place.has x y = true
      · simp [inside, default_color]
      · simpa only [inside, ite_false, Bool.false_eq_true] using shown

/-- What an image does to a pixel is what its step does to the screen. -/
theorem draw_ok {f : File} {image : Found} {data : File} {output : Nat → Nat} {w h : Nat} {step : Step} {before : Picture} {s : Pixel} {x y : Nat}
    (ok : (image.frame data).step w h (image.lights f) image.control = .ok step)
    (only : ∀ other, Joined f image.data other → other = data) (own : image.table = 0 → image.colors = 2)
    (decoded : Decoded f image output) (width : before.w = w) (height : before.h = h) (hx : x < w) (hy : y < h)
    (below : number (before.at x y) = s.below) :
    let shown := step.show (picture step) before
    let left := step.leave before shown
    (left.w = w ∧ left.h = h) ∧ number (shown.at x y) = (s.draw f image output x y).shown ∧ number (left.at x y) = (s.draw f image output x y).below := by
  unfold Gif.Frame.step at ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨indices, codes, ok⟩ := ok_bind ok
  simp only [Found.frame] at codes ok
  by_cases some : 0 < image.place.w * image.place.h
  · have indices_eq := indices_eq codes only decoded some
    rw [ite_eq_right (by simp [indices_eq]; omega)] at ok
    obtain ⟨_, allowed, ok⟩ := ok_bind ok
    have allowed := rule_ok allowed
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    simp only [Option.getD_none, Array.all_eq_true, Bool.or_eq_true, beq_iff_eq] at allowed
    subst ok
    -- The pixel of the image
    have pixel (inside : image.place.has x y = true) :
        let color := image.color f (output (Places.front + dataRow (y - image.place.y) image.place.h image.interlaced * image.place.w + (x - image.place.x)))
        let c := ((Grid.make image.place.w image.place.h fun x y =>
          if (Option.some indices[List.idxOf y (if image.interlaced = true then Gif.interlacedRows image.place.h else List.range image.place.h)
              * image.place.w + x]! == image.control.transparent) = true
          then default
          else (image.lights f)[indices[List.idxOf y (if image.interlaced = true then Gif.interlacedRows image.place.h else List.range image.place.h)
              * image.place.w + x]!]!).map Light.color).at (x - image.place.x) (y - image.place.y)
        (c = default ∧ color = 0) ∨ (c.a = 255 ∧ number c = color ∧ color ≠ 0) := by
      rw [has_iff] at inside
      have hx' : x - image.place.x < image.place.w := by omega
      have hy' : y - image.place.y < image.place.h := by omega
      have row := dataRow_less image.interlaced hy'
      have place : dataRow (y - image.place.y) image.place.h image.interlaced * image.place.w + (x - image.place.x) < image.place.w * image.place.h := by
        have := Nat.mul_le_mul_left image.place.w (show dataRow (y - image.place.y) image.place.h image.interlaced + 1 ≤ image.place.h by omega)
        rw [Nat.mul_add, Nat.mul_comm image.place.w (dataRow _ _ _)] at this
        omega
      simp only
      rw [map_at _ _ _ _ ⟨hx', hy'⟩, make_at, ite_eq_left ⟨hx', hy'⟩, row_eq image.interlaced hy']
      have get : indices[dataRow (y - image.place.y) image.place.h image.interlaced * image.place.w + (x - image.place.x)]! =
          output (Places.front + dataRow (y - image.place.y) image.place.h image.interlaced * image.place.w + (x - image.place.x)) := by
        rw [getElem!_pos indices _ (by simpa [indices_eq] using place)]
        simp [indices_eq, Nat.add_assoc]
      rw [get]
      apply color_ok own
      have := allowed (dataRow (y - image.place.y) image.place.h image.interlaced * image.place.w + (x - image.place.x)) (by simpa [indices_eq] using place)
      rw [← getElem!_pos indices, get] at this
      exact this.imp of_decide_eq_true Eq.symm
    subst width height
    exact on_screen _ _ before x y _ s.below rfl hx hy below pixel
  · have zero : image.place.w * image.place.h = 0 := by omega
    rw [zero] at codes
    have := lzw_empty codes
    subst this
    simp only [Array.isEmpty_empty, ite_true, pure, Except.pure, Except.ok.injEq] at ok
    subst ok width height
    have outside : image.place.has x y = false := by
      rw [Bool.eq_false_iff, ne_eq, has_iff]
      rcases Nat.mul_eq_zero.mp zero with a | a <;> omega
    have := on_screen { place := ⟨0, 0, 1, 1⟩, image := .pixels (.make 1 1 fun _ _ => default), front := true, time := 10 * (image.control.delay : Rat) }
        ((Grid.make 1 1 fun _ _ => (default : Light)).map Light.color) before x y 0 s.below rfl hx hy below (fun inside => by
      left
      rw [has_iff] at inside
      simp only at inside ⊢
      rw [map_at _ _ _ _ (by simp only [make_w, make_h]; omega), make_at, ite_eq_left (by omega), default_number]
      exact ⟨rfl, trivial⟩)
    simp only [ite_self, ite_true] at this
    refine ⟨this.1, ?_, ?_⟩
    · exact this.2.1.trans (by simp [Pixel.draw, outside])
    · refine this.2.2.trans ?_
      cases after : image.control.after <;> simp [Pixel.draw, outside, after]

theorem images_next (f : File) (s : Walk) : (s.step f).images = s.images ∨ (s.status = .image ∧ (s.step f).images = s.images + 1) := by
  unfold Walk.step
  by_cases image : s.status = .image
  · simp only [image, reduceCtorEq, or_self, ite_false, ne_eq, not_false_eq_true, ite_true, true_and]
    repeat' split
    all_goals simp
  · left
    simp only [image, ite_false]
    repeat' split
    all_goals rfl

theorem toScreen : ToScreen := by
  intro f m output valid decoded n k x y images hx hy
  obtain ⟨-, -, table, knows⟩ := knows_all valid
  -- What is known after n steps
  have all : ∀ n, ∃ below : Picture, (below.w = m.w ∧ below.h = m.h) ∧
      screens (m.steps.drop (walk f n).images) ((m.steps.map picture).drop (walk f n).images) below = (shown m).drop (walk f n).images ∧
      number (below.at x y) = (pixel f output x y n).below ∧
      ∀ j, (walk f n).images = j + 1 → ∃ screen, (shown m)[j]? = some screen ∧ number (screen.at x y) = (pixel f output x y n).shown := by
    intro n
    induction n with
    | zero =>
      have zero : (walk f 0).images = 0 := by
        simp only [walk, Walk.start]; repeat' split
        all_goals rfl
      refine ⟨.make m.w m.h fun _ _ => default, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
      · rw [zero]; rfl
      · rw [make_at, ite_eq_left ⟨hx, hy⟩]; exact default_color.2
      · intro j hj; rw [zero] at hj; cases hj
    | succ n ih =>
      obtain ⟨below, ⟨width, height⟩, rest, same, last⟩ := ih
      have next := images_next f (walk f n)
      change (walk f (n + 1)).images = _ ∨ _ ∧ (walk f (n + 1)).images = _ at next
      rcases next with eq | ⟨status, eq⟩
      · have : pixel f output x y (n + 1) = pixel f output x y n := by
          simp only [pixel]; rw [ite_eq_right (by omega)]
        rw [this, eq]
        exact ⟨below, ⟨width, height⟩, rest, same, last⟩
      · have draws : pixel f output x y (n + 1) = (pixel f output x y n).draw f (walk f n).image (output (walk f n).images) x y := by
          simp only [pixel]; rw [ite_eq_left (by omega)]
        have know := (knows n).2.2
        rw [status] at know
        obtain ⟨-, own, bs, _, step, sub, get, ok⟩ := know
        have draw := draw_ok (s := pixel f output x y n) ok (joined_eq sub).2 own (decoded n status) width height hx hy same
        obtain ⟨inside, step_eq⟩ := List.getElem?_eq_some_iff.mp get
        have steps_drop : m.steps.drop (walk f n).images = step :: m.steps.drop ((walk f n).images + 1) := by
          rw [List.drop_eq_getElem_cons inside, step_eq]
        have frames_drop : (m.steps.map picture).drop (walk f n).images = picture step :: (m.steps.map picture).drop ((walk f n).images + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa using inside), List.getElem_map, step_eq]
        rw [steps_drop, frames_drop] at rest
        simp only [screens] at rest
        rw [draws, eq]
        refine ⟨_, draw.1, ?_, draw.2.2, ?_⟩
        · have := congrArg List.tail rest
          simpa using this
        · intro j hj
          have : j = (walk f n).images := by omega
          subst this
          refine ⟨_, ?_, draw.2.1⟩
          have := congrArg (·[0]?) rest
          simpa using this.symm
  obtain ⟨_, _, _, _, last⟩ := all n
  exact last k images


/- ---- Which indices codes have ---- -/

def Small (bits : Nat) (string : List Nat) : Prop := ∀ v ∈ string, v < 2 ^ bits

theorem small_step {bits : Nat} {s next : Lzw} {code : Nat} {string : List Nat} (size : s.bits = bits)
    (table : ∀ x ∈ s.table, Small bits x) (last : ∀ x, s.last = some x → Small bits x) (ok : s.step code = .ok (string, next)) :
    next.bits = bits ∧ (∀ x ∈ next.table, Small bits x) ∧ (∀ x, next.last = some x → Small bits x) ∧ Small bits string := by
  have empty : Small bits [] := fun v mem => by cases mem
  unfold Lzw.step at ok
  split at ok
  · simp only [Except.ok.injEq, pure, Except.pure, Prod.mk.injEq] at ok
    obtain ⟨rfl, rfl⟩ := ok
    refine ⟨size, ?_, fun x h => by simp [Lzw.start] at h, empty⟩
    intro x mem
    simp only [Lzw.start, Array.mem_append, List.mem_toArray, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with ⟨k, less, rfl⟩ | rfl | rfl
    · intro v hv
      rw [List.mem_singleton] at hv
      rw [hv, ← size]; exact less
    · exact empty
    · exact empty
  · obtain ⟨_, _, ok⟩ := ok_bind ok
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    have before : Small bits (s.last.getD []) := by
      cases h : s.last with
      | none => exact empty
      | some x => exact last x h
    have small : Small bits (s.table.getD code (s.last.getD [] ++ (s.last.getD []).take 1)) := by
      rw [Array.getD_eq_getD_getElem?]
      cases h : s.table[code]? with
      | some x => exact table x (Array.mem_of_getElem? h)
      | none =>
        intro v mem
        rcases List.mem_append.mp mem with h | h
        · exact before v h
        · exact before v (List.mem_of_mem_take h)
    obtain ⟨rfl, rfl⟩ := ok
    refine ⟨size, ?_, fun x h => ?_, small⟩
    · intro x mem
      simp only at mem
      split at mem
      · rcases Array.mem_push.mp mem with h | rfl
        · exact table x h
        · intro v hv
          rcases List.mem_append.mp hv with h | h
          · exact before v h
          · exact small v (List.mem_of_mem_take h)
      · exact table x mem
    · simp only [Option.some.injEq] at h
      exact h ▸ small

theorem small_read {bits count : Nat} {data : File} (most : Nat) : ∀ (s : Lzw) (i : Nat) (found all : Array Nat), s.bits = bits →
    (∀ x ∈ s.table, Small bits x) → (∀ x, s.last = some x → Small bits x) → (∀ v ∈ found, v < 2 ^ bits) →
    Lzw.read data count most s i found = .ok all → ∀ v ∈ all, v < 2 ^ bits := by
  induction most with
  | zero => intro _ _ _ _ _ _ _ _ ok; cases ok
  | succ most ih =>
    intro s i found all size table last small ok
    unfold Lzw.read at ok
    split at ok
    · simp only [pure, Except.pure, Except.ok.injEq] at ok
      subst ok
      intro v mem
      obtain ⟨k, less, eq⟩ := Array.mem_iff_getElem.mp mem
      rw [← eq, Array.getElem_extract]
      exact small _ (Array.getElem_mem _)
    · obtain ⟨_, _, ok⟩ := ok_bind ok
      obtain ⟨code, _, ok⟩ := ok_bind ok
      obtain ⟨_, _, ok⟩ := ok_bind ok
      obtain ⟨⟨string, next⟩, step, ok⟩ := ok_bind ok
      obtain ⟨size, table, last, more⟩ := small_step size table last step
      refine ih next _ _ all size table last ?_ ok
      intro v mem
      rw [← Array.mem_toList_iff, Places.all_list, List.mem_append, Array.mem_toList_iff] at mem
      rcases mem with h | h
      · exact small v h
      · exact more v h

theorem lzw_small {bits count : Nat} {data : File} {all : Array Nat} (ok : lzw bits data count = .ok all) : ∀ v ∈ all, v < 2 ^ bits := by
  unfold lzw at ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  refine small_read _ (.start bits) 0 #[] all rfl ?_ (fun x h => by simp [Lzw.start] at h) (fun v h => by simp at h) ok
  intro x mem
  simp only [Lzw.start, Array.mem_append, List.mem_toArray, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with ⟨k, less, rfl⟩ | rfl | rfl
  · intro v hv
    rw [List.mem_singleton] at hv
    rw [hv]; exact less
  · intro v hv; cases hv
  · intro v hv; cases hv

theorem fewIndices : FewIndices := by
  intro f m output valid n
  simp only
  intro status decoded i less
  obtain ⟨-, -, table, knows⟩ := knows_all valid
  have know := (knows n).2.2
  rw [status] at know
  obtain ⟨-, own, bs, _, step, sub, get, ok⟩ := know
  unfold Gif.Frame.step at ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨indices, codes, -⟩ := ok_bind ok
  have eq := indices_eq codes (joined_eq sub).2 decoded (Nat.lt_of_le_of_lt (Nat.zero_le i) less)
  have size : i < indices.size := by rw [eq]; simpa using less
  have := lzw_small codes indices[i] (Array.getElem_mem size)
  simpa [eq, Found.frame] using this

end Kotsubu.Spec.GifPlaces
