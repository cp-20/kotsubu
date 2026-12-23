import Std

/- The two byte lengths are actual Uint8Array lengths. A failed codec
   contributes zero. The order of offers breaks ties deterministically. -/
namespace Proxy

inductive Field where
  | zero | offer | best

inductive Rule where
  | lt (a b : Field)
  | both (p q : Rule)

def Field.value (best offer : Nat) : Field → Nat
  | .zero => 0
  | .best => best
  | .offer => offer

def Rule.test (best offer : Nat) : Rule → Bool
  | .lt a b => decide (a.value best offer < b.value best offer)
  | .both p q => p.test best offer && q.test best offer

def wins : Rule := .both (.lt .zero .offer) (.lt .offer .best)

theorem wins_iff (a b : Nat) : wins.test a b = true ↔ 0 < b ∧ b < a := by
  change (decide (0 < b) && decide (b < a)) = true ↔ _
  rw [Bool.and_eq_true]
  exact ⟨fun ⟨p, q⟩ => ⟨of_decide_eq_true p, of_decide_eq_true q⟩,
         fun ⟨p, q⟩ => ⟨decide_eq_true p, decide_eq_true q⟩⟩

structure Object where
  id : Nat
  bytes : Nat
  deriving DecidableEq

def choose (a b : Object) : Object :=
  if wins.test a.bytes b.bytes then b else a

theorem better (a b : Object) :
    choose a b = a ∨ (choose a b = b ∧ 0 < b.bytes ∧ b.bytes < a.bytes) := by
  unfold choose
  split
  · rename_i ok
    exact Or.inr ⟨rfl, (wins_iff _ _).mp ok⟩
  · exact Or.inl rfl

theorem noGrowth (original : Object) (offers : List Object) :
    offers.foldl choose original = original ∨
    (0 < (offers.foldl choose original).bytes ∧
     (offers.foldl choose original).bytes < original.bytes) := by
  induction offers generalizing original with
  | nil => exact Or.inl rfl
  | cons head tail ih =>
    rw [List.foldl_cons]
    rcases better original head with h | ⟨h, pos, lt⟩
    · rw [h]; exact ih original
    · rw [h]
      rcases ih head with e | ⟨p, s⟩
      · rw [e]; exact Or.inr ⟨pos, lt⟩
      · exact Or.inr ⟨p, Nat.lt_trans s lt⟩

theorem minimum (original : Object) (offers : List Object) (other : Object)
    (h : other ∈ original :: offers) (pos : 0 < other.bytes) :
    (offers.foldl choose original).bytes ≤ other.bytes := by
  induction offers generalizing original with
  | nil => simp at h; simp [h]
  | cons head tail ih =>
    rw [List.foldl_cons]
    simp only [List.mem_cons] at h
    rcases h with e | e | mem
    · subst other
      rcases noGrowth (choose original head) tail with s | ⟨_, s⟩ <;>
        rcases better original head with c | ⟨c, _, lt⟩ <;>
        simp_all <;> omega
    · subst other
      have le : (choose original head).bytes ≤ head.bytes := by
        unfold choose
        split
        · exact Nat.le_refl _
        · rename_i rejected
          rw [wins_iff] at rejected
          omega
      rcases noGrowth (choose original head) tail with s | ⟨_, s⟩
      · rw [s]; exact le
      · exact Nat.le_trans (Nat.le_of_lt s) le
    · exact ih _ (List.mem_cons_of_mem _ mem)

/- Model the exact byte counter in receive(). A length hint can select a
   decoder, but may not replace the count of received bytes. -/
def received (start : Nat) (chunks : List (List UInt8)) : Nat :=
  chunks.foldl (fun n chunk => n + chunk.length) start

theorem countChunks (start : Nat) (chunks : List (List UInt8)) :
    received start chunks = start + chunks.flatten.length := by
  induction chunks generalizing start with
  | nil => simp [received]
  | cons head tail ih =>
    change received (start + head.length) tail = _
    rw [ih]
    simp [Nat.add_assoc]

theorem splitInvariant (id : Nat) (a b : List (List UInt8)) (offers : List Object)
    (same : a.flatten = b.flatten) :
    offers.foldl choose ⟨id, received 0 a⟩ = offers.foldl choose ⟨id, received 0 b⟩ := by
  rw [countChunks, countChunks, same]

/- Discarding a nonempty output solely because it has reached the
   received prefix length can lose a smaller result on a longer body. -/
theorem prefixIsInsufficient (seen offered : Nat) (pos : 0 < offered)
    (already : seen ≤ offered) :
    wins.test seen offered = false ∧
      ∃ rest, wins.test (seen + rest) offered = true := by
  constructor
  · apply Bool.eq_false_iff.mpr
    intro h
    exact Nat.not_lt_of_ge already ((wins_iff _ _).mp h).2
  · exact ⟨offered + 1, (wins_iff _ _).mpr ⟨pos, by omega⟩⟩

/- ANMF is append-only. Its header and each already encoded frame stay
   in the file, even when a later picture reuses an earlier bitstream. -/
theorem discardPrefix (current written rest : Nat) (h : current ≤ written) :
    wins.test current (written + rest) = false := by
  apply Bool.eq_false_iff.mpr
  intro denied
  rw [wins_iff] at denied
  omega

/- picture_chunks checks this even for the extended VP8X case. A cache
   hit appends another copy of the same payload, not a reference. -/
def anmf : Nat := 24
def minPayload : Nat := 14
def frameFloor : Nat := anmf + minPayload

def remaining : List Nat → Nat
  | [] => 0
  | n :: tail => anmf + n + remaining tail

theorem lowerBound (frames : List Nat) (valid : ∀ n ∈ frames, minPayload ≤ n) :
    frameFloor * frames.length ≤ remaining frames := by
  induction frames with
  | nil => simp [remaining]
  | cons head tail ih =>
    have h := valid head (by simp)
    have t := ih (fun n mem => valid n (List.mem_cons_of_mem _ mem))
    simp only [List.length_cons, remaining, Nat.mul_succ]
    unfold frameFloor at *
    omega

theorem earlyStop (best written : Nat) (frames : List Nat)
    (valid : ∀ n ∈ frames, minPayload ≤ n)
    (stop : best ≤ written + frameFloor * frames.length) :
    wins.test best (written + remaining frames) = false := by
  have h := lowerBound frames valid
  have le : best ≤ written + remaining frames := by omega
  simpa using discardPrefix best (written + remaining frames) 0 le

theorem fitsSizeT (written count : Nat)
    (hw : written ≤ 12 * 2^20) (hc : count ≤ 1000) :
    written + frameFloor * count < 2^32 := by
  unfold frameFloor anmf minPayload
  omega

/- Emit the exact comparator used by the worker, without a Lean runtime.
   The printer only needs literal 0, byte lengths, strict order and AND. -/
def Field.js : Field → String
  | .zero => "0"
  | .best => "current.data.byteLength"
  | .offer => "n"

def Rule.js : Rule → String
  | .lt a b => s!"{a.js} < {b.js}"
  | .both p q => s!"{p.js} && {q.js}"

def source := "// Generated by lean --run Size.lean\n" ++
  "export function choose(current, offer) {\n" ++
  "    const n = offer?.data.byteLength ?? 0;\n" ++
  "    return " ++ wins.js ++ " ? offer : current;\n}\n"

/- Offline transfer bounds. Each payload is stored once, so the choice
   has to fit even when the client negotiates a different coding. -/
inductive Coding where
  | identity | gzip6 | br5 | br11
  deriving DecidableEq

def codings : List Coding := [.identity, .gzip6, .br5, .br11]

abbrev Lengths := Coding → Nat

def fits (source offer : Lengths) : Bool :=
  codings.all (fun k => decide (offer k ≤ source k))

theorem fits_iff (source offer : Lengths) :
    fits source offer = true ↔ ∀ k, offer k ≤ source k := by
  simp only [fits, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h k
    apply h k
    cases k <;> simp [codings]
  · exact fun h k _ => h k

theorem noTransferGrowth (source : Lengths) (offers : List Lengths)
    (selected : Lengths) (h : selected ∈ offers.filter (fits source)) :
    ∀ k, selected k ≤ source k :=
  (fits_iff source selected).mp (List.mem_filter.mp h).2

def Coding.index : Coding → Nat
  | .identity => 0
  | .gzip6 => 1
  | .br5 => 2
  | .br11 => 3

theorem allFields : codings.map Coding.index = [0, 1, 2, 3] := rfl

def transfer := "// Generated by lean --run Size.lean transfer\n" ++
  "export function fits(source, offer) {\n    return " ++
  String.intercalate " &&\n        " (codings.map (fun k =>
    s!"offer[{k.index}] <= source[{k.index}]")) ++ ";\n}\n"

def header := "/* Generated by lean --run Size.lean header */\n" ++
  s!"#define PROXY_ANMF_BYTES {anmf}u\n" ++
  s!"#define PROXY_MIN_PAYLOAD {minPayload}u\n" ++
  "static inline int\n" ++
  "proxy_cannot_win(size_t limit, size_t written, unsigned count)\n" ++
  "{\n\treturn limit && written + (PROXY_ANMF_BYTES + PROXY_MIN_PAYLOAD) * count >= limit;\n}\n"

end Proxy

def main (args : List String) : IO Unit :=
  IO.print (match args with
    | ["header"] => Proxy.header
    | ["transfer"] => Proxy.transfer
    | _ => Proxy.source)
