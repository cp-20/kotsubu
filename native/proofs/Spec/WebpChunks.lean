import Spec.GifPlacesProof
import Spec.Vp8lSame
import Spec.WebpMeaning

/-! # What a valid WebP file has at the places of its chunks

readChunks() in Webp.lean gives a list of chunks, and a reader in C goes from one place in the file to the next. The
statements here say that both see the same bytes. They are for WebpCounted.lean. -/

namespace Kotsubu.Spec.Webp

open Places (at0 at0_small)
open GifPlaces (ok_bind rule_ok part_ok byte_ok at0_extract)

/- ---- Numbers ---- -/

theorem little_ok {f : File} : ∀ (n : Nat) {i v : Nat}, little f i n = .ok v → (n = 0 ∨ i + n ≤ f.size) ∧ v = Places.number f i n := by
  intro n
  induction n with
  | zero => intro i v h; cases h; exact ⟨.inl rfl, rfl⟩
  | succ n ih =>
    intro i v h
    simp only [little] at h
    obtain ⟨a, ha, h⟩ := ok_bind h
    obtain ⟨b, hb, h⟩ := ok_bind h
    cases h
    obtain ⟨less, rfl⟩ := byte_ok ha
    obtain ⟨inside, rfl⟩ := ih hb
    exact ⟨.inr (by omega), rfl⟩

def three (f : File) (i : Nat) : Nat := at0 f i + 256 * at0 f (i + 1) + 65536 * at0 f (i + 2)
def four (f : File) (i : Nat) : Nat := three f i + 16777216 * at0 f (i + 3)

theorem three_ok {f : File} {i v : Nat} (h : little f i 3 = .ok v) : i + 3 ≤ f.size ∧ v = three f i := by
  obtain ⟨inside, rfl⟩ := little_ok 3 h
  refine ⟨by omega, ?_⟩
  simp only [Places.number, three, Nat.add_assoc, Nat.reduceAdd]
  omega

theorem four_ok {f : File} {i v : Nat} (h : little f i 4 = .ok v) : i + 4 ≤ f.size ∧ v = four f i := by
  obtain ⟨inside, rfl⟩ := little_ok 4 h
  refine ⟨by omega, ?_⟩
  simp only [Places.number, four, three, Nat.add_assoc, Nat.reduceAdd]
  omega

theorem four_small (f : File) (i : Nat) : four f i < 2 ^ 32 := by
  have := at0_small f i; have := at0_small f (i + 1); have := at0_small f (i + 2); have := at0_small f (i + 3)
  unfold four three
  omega

theorem lowBits_ok {f : File} : ∀ (n : Nat) {i v : Nat}, lowBits f i n = .ok v → (n = 0 ∨ i + n ≤ 8 * f.size) ∧ v = Places.bits f i n := by
  intro n
  induction n with
  | zero => intro i v h; cases h; exact ⟨.inl rfl, rfl⟩
  | succ n ih =>
    intro i v h
    simp only [lowBits, lowBit] at h
    obtain ⟨a, ha, h⟩ := ok_bind h
    obtain ⟨b, hb, h⟩ := ok_bind h
    cases h
    obtain ⟨c, hc, ha⟩ := ok_bind ha
    cases ha
    obtain ⟨less, rfl⟩ := byte_ok hc
    obtain ⟨inside, rfl⟩ := ih hb
    exact ⟨.inr (by omega), rfl⟩

/- ---- A part of a file ---- -/

/-- g is a part of f that begins at place o. -/
structure Part (f g : File) (o : Nat) : Prop where
  inside : o + g.size ≤ f.size
  bytes : ∀ k, k < g.size → at0 g k = at0 f (o + k)

theorem extracted {f g : File} {i n : Nat} (h : part f i n = .ok g) : Part f g i ∧ g.size = n := by
  obtain ⟨inside, rfl⟩ := part_ok h
  have size : (f.extract i (i + n)).size = n := by rw [ByteArray.size_extract]; omega
  exact ⟨⟨by omega, fun k less => at0_extract f i n k inside (by omega)⟩, size⟩

theorem Part.three {f g : File} {o : Nat} (part : Part f g o) {i : Nat} (inside : i + 3 ≤ g.size) : three g i = Webp.three f (o + i) := by
  unfold Webp.three
  rw [part.bytes i (by omega), part.bytes (i + 1) (by omega), part.bytes (i + 2) (by omega)]
  rfl

theorem Part.four {f g : File} {o : Nat} (part : Part f g o) {i : Nat} (inside : i + 4 ≤ g.size) : four g i = Webp.four f (o + i) := by
  unfold Webp.four
  rw [part.three (by omega), part.bytes (i + 3) (by omega)]
  rfl

/-- The chunk c is at place p of the file. -/
structure At (f : File) (c : Chunk) (p : Nat) : Prop where
  name : c.fourCC = [at0 f p, at0 f (p + 1), at0 f (p + 2), at0 f (p + 3)]
  size : c.payload.size = four f (p + 4)
  part : Part f c.payload (p + 8)

/-- Its name as a number -/
theorem At.is {f : File} {c : Chunk} {p : Nat} (here : At f c p) {name : String} {x y z w : Nat} (letters : ascii name = [x, y, z, w])
    (small : x < 256 ∧ y < 256 ∧ z < 256 ∧ w < 256) : c.is name = true ↔ four f p = x + 256 * y + 65536 * z + 16777216 * w := by
  have := at0_small f p; have := at0_small f (p + 1); have := at0_small f (p + 2); have := at0_small f (p + 3)
  simp only [Chunk.is, here.name, letters, beq_iff_eq, List.cons.injEq, and_true, four, three]
  omega

theorem name_ok {f : File} {i : Nat} {names : List Nat} (h : (List.range 4).mapM (fun k => byte f (i + k)) = .ok names) :
    i + 4 ≤ f.size ∧ names = [at0 f i, at0 f (i + 1), at0 f (i + 2), at0 f (i + 3)] := by
  rw [show List.range 4 = [0, 1, 2, 3] from rfl] at h
  simp only [List.mapM_cons, List.mapM_nil] at h
  obtain ⟨a, ha, h⟩ := ok_bind h
  obtain ⟨as, h1, h⟩ := ok_bind h
  cases h
  obtain ⟨b, hb, h1⟩ := ok_bind h1
  obtain ⟨bs, h2, h1⟩ := ok_bind h1
  cases h1
  obtain ⟨c, hc, h2⟩ := ok_bind h2
  obtain ⟨cs, h3, h2⟩ := ok_bind h2
  cases h2
  obtain ⟨d, hd, h3⟩ := ok_bind h3
  obtain ⟨ds, h4, h3⟩ := ok_bind h3
  cases h3
  cases h4
  obtain ⟨-, rfl⟩ := byte_ok ha
  obtain ⟨-, rfl⟩ := byte_ok hb
  obtain ⟨-, rfl⟩ := byte_ok hc
  obtain ⟨less, rfl⟩ := byte_ok hd
  exact ⟨by omega, rfl⟩

/-- The first of the chunks that are left -/
theorem chunk_ok {f g : File} {o : Nat} (region : Part f g o) {steps i : Nat} {rest : List Chunk} (ok : readChunks g (steps + 1) i = .ok rest)
    (more : i ≠ g.size) :
    ∃ c others, rest = c :: others ∧ At f c (o + i) ∧ i + 8 + c.payload.size + c.payload.size % 2 ≤ g.size ∧
      readChunks g steps (i + 8 + c.payload.size + c.payload.size % 2) = .ok others := by
  unfold readChunks at ok
  rw [ite_eq_right more] at ok
  obtain ⟨name, hname, ok⟩ := ok_bind ok
  obtain ⟨size, hsize, ok⟩ := ok_bind ok
  obtain ⟨payload, hpart, ok⟩ := ok_bind ok
  obtain ⟨_, fits, ok⟩ := ok_bind ok
  obtain ⟨others, next, ok⟩ := ok_bind ok
  cases ok
  obtain ⟨inside, rfl⟩ := name_ok hname
  obtain ⟨inside2, rfl⟩ := four_ok hsize
  obtain ⟨own, size⟩ := extracted hpart
  have fits := of_decide_eq_true (rule_ok fits)
  refine ⟨_, others, rfl, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only
    rw [region.bytes i (by omega), region.bytes (i + 1) (by omega), region.bytes (i + 2) (by omega), region.bytes (i + 3) (by omega)]
    rfl
  · simp only [size]
    rw [region.four inside2]
    rfl
  · have := own.inside
    have := region.inside
    refine ⟨by simp only at *; omega, fun k less => ?_⟩
    simp only at less ⊢
    rw [own.bytes k less, region.bytes _ (by omega)]
    congr 1
    omega
  · simp only [size]; exact fits
  · simp only [size]; exact next

/- ---- Helpers ---- -/

/-- What a function in C sees that gets a pointer to a chunk -/
def behind (data : Nat → Nat) (chunk : Nat) : Nat → Nat := fun k => data (chunk + k)

theorem mapM_ok {α β : Type} {read : α → Read β} : ∀ {l : List α} {found : List β}, l.mapM read = .ok found →
    found.length = l.length ∧ ∀ (i : Nat) (a : α), l[i]? = some a → ∃ b, found[i]? = some b ∧ read a = .ok b := by
  intro l
  induction l with
  | nil => intro found h; cases h; simp
  | cons a l ih =>
    intro found h
    simp only [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := ok_bind h
    obtain ⟨others, all, h⟩ := ok_bind h
    cases h
    obtain ⟨size, each⟩ := ih all
    refine ⟨by simp [size], fun i x get => ?_⟩
    cases i with
    | zero => cases get; exact ⟨b, rfl, hb⟩
    | succ i => exact each i x (by simpa using get)

/- ---- The size of a picture ---- -/

theorem lossless_size {f : File} {p : Picture} (ok : readVp8l f = .ok p) :
    5 ≤ f.size ∧ p.w = 1 + four f 1 % 16384 ∧ p.h = 1 + four f 1 / 16384 % 16384 := by
  unfold readVp8l at ok
  obtain ⟨⟨image, j⟩, read, ok⟩ := ok_bind ok
  cases ok
  unfold Vp8l.readImage at read
  obtain ⟨_, _, start, read⟩ := Vp8l.Same.bind_ok read
  obtain ⟨-, rfl⟩ := Vp8l.Same.readBits_ok start
  obtain ⟨-, read⟩ := Vp8l.Same.rule_ok read
  obtain ⟨w, _, across, read⟩ := Vp8l.Same.bind_ok read
  obtain ⟨bits1, rfl⟩ := Vp8l.Same.readBits_ok across
  obtain ⟨h, _, down, read⟩ := Vp8l.Same.bind_ok read
  obtain ⟨bits2, rfl⟩ := Vp8l.Same.readBits_ok down
  obtain ⟨_, _, hint, read⟩ := Vp8l.Same.bind_ok read
  obtain ⟨-, rfl⟩ := Vp8l.Same.readBits_ok hint
  obtain ⟨_, _, version, read⟩ := Vp8l.Same.bind_ok read
  obtain ⟨bits3, rfl⟩ := Vp8l.Same.readBits_ok version
  obtain ⟨-, read⟩ := Vp8l.Same.rule_ok read
  obtain ⟨wide, high⟩ := Vp8l.readImageStream_size _ _ _ _ _ read
  have first := (lowBits_ok 14 bits1).2
  have second := (lowBits_ok 14 bits2).2
  have inside := (lowBits_ok 3 bits3).1
  simp only at wide high ⊢
  rw [wide, high, first, second, Places.bits_eq f 14 _ 2 (by omega), Places.bits_eq f 14 _ 3 (by omega)]
  simp only [Places.number, four, three, Nat.zero_add, Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.div_one, Nat.mul_zero, Nat.add_zero]
  have := at0_small f 1; have := at0_small f 2; have := at0_small f 3; have := at0_small f 4
  omega

theorem lossy_size {f : File} {v : Video} (ok : readVp8 f = .ok v) :
    10 ≤ f.size ∧ v.w = (at0 f 6 + 256 * at0 f 7) % 16384 ∧ v.h = (at0 f 8 + 256 * at0 f 9) % 16384 := by
  unfold readVp8 at ok
  obtain ⟨t, tag, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  obtain ⟨_, _, ok⟩ := ok_bind ok
  cases ok
  unfold Vp8.readTag at tag
  obtain ⟨_, _, tag⟩ := ok_bind tag
  obtain ⟨_, _, tag⟩ := ok_bind tag
  obtain ⟨_, _, tag⟩ := ok_bind tag
  obtain ⟨_, _, tag⟩ := ok_bind tag
  obtain ⟨_, _, tag⟩ := ok_bind tag
  obtain ⟨w, hw, tag⟩ := ok_bind tag
  obtain ⟨h, hh, tag⟩ := ok_bind tag
  obtain ⟨_, _, tag⟩ := ok_bind tag
  cases tag
  obtain ⟨_, rfl⟩ := little_ok 2 hw
  obtain ⟨inside, rfl⟩ := little_ok 2 hh
  exact ⟨by omega, by simp only [Places.number]; congr 1, by simp only [Places.number]; congr 1⟩

end Kotsubu.Spec.Webp
