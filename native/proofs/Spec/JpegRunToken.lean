import Spec.JpegEndCodes

/-! # Reading a run placed into one JPEG token

first_ends can replace a short run in place. last_ends can replace
a plain end, with no correction bits, even when the run is longer.
Use the size and remainder checked on that stored token. Its code
and bits must tell either reader the same number of blocks. -/

namespace Kotsubu.Spec.Jpeg.RunToken
open Writer Coefficient

def base (mode : Nat) := 2 ^ (Passes.shift mode + 4)

def width (mode stored : Nat) := stored / base mode

def tail (mode stored : Nat) := stored % base mode

def says (mode stored blocks : Nat) :=
  width mode stored ≤ 15 ∧ tail mode stored < 2 ^ width mode stored ∧
    2 ^ width mode stored + tail mode stored = blocks

def allowed (mode blocks : Nat) :=
  (mode = 1 ∧ blocks ≤ 511) ∨ (mode = 2 ∧ blocks ≤ 32767)

def input (blocks : Nat) : HeaderNames.Input :=
  ⟨Ends.symbol blocks, ⟨2, Ends.symbol blocks, Ends.size blocks⟩, (Ends.payload blocks).value⟩

theorem layouts : base 1 = 4096 ∧ base 2 = 134217728 := by decide

theorem positive {m t n} (h : says m t n) : 0 < n := by
  have bound := Nat.two_pow_pos (width m t)
  have eq := h.2.2
  omega

theorem fields {m t n} (h : says m t n) :
    width m t = Ends.size n ∧ tail m t = (Ends.payload n).value := by
  have nz := positive h
  obtain ⟨_, small, eq⟩ := h
  have lo : width m t ≤ n.log2 := (Nat.le_log2 (Nat.ne_of_gt nz)).mpr (by omega)
  have hi : n < 2 ^ (width m t + 1) := by rw [Nat.pow_succ]; omega
  have up := (Nat.log2_lt (Nat.ne_of_gt nz)).mpr hi
  have widthEq : width m t = Ends.size n := by rw [Ends.log nz]; omega
  have restored := (Ends.restored nz).2
  change 2 ^ Ends.size n + (Ends.payload n).value = n at restored
  rw [widthEq] at eq
  exact ⟨widthEq, by omega⟩

theorem single {m t n} (h : says m t n) (fits : allowed m n) :
    Events.run m n = [input n] := by
  have nz := positive h
  have room : (Ends.payload n).size ≤ (if m = 1 then 8 else 16) := by
    rcases fits with ⟨rfl, short⟩ | ⟨rfl, many⟩
    · exact (Ends.short nz).mpr short
    · have bound := (Ends.category (n := 15) nz).mpr (by omega)
      change Ends.size n ≤ 16
      omega
  unfold Events.run Fragments.put
  rw [ite_eq_right (Nat.not_lt.mpr room)]
  simp only [Fragments.head, Fragments.whole room]
  rfl

theorem full {m t n} (h : says m t n) (fits : allowed m n) :
    Events.fits m [input n] := by
  rw [← single h fits]
  unfold allowed at fits
  exact Events.run_fits (by omega) (positive h) (by omega)

theorem packed {m t n} (h : says m t n) :
    TokenBuffer.value m (input n) = t := by
  obtain ⟨w, rest⟩ := fields h
  have symbol : Ends.symbol n = width m t * 16 := by
    rw [w]; simp [Ends.symbol, Nat.shiftLeft_eq]
  change Ends.symbol n * 2 ^ Passes.shift m + (Ends.payload n).value = t
  rw [symbol, ← rest]
  have align : width m t * 16 * 2 ^ Passes.shift m = base m * width m t := by
    simp [base, Nat.pow_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  rw [align]
  exact Nat.div_add_mod t (base m)

theorem issued {s : HeaderNames.Scan} {xs t n}
    (h : says s.mode t n) (account : Decoded.Account s xs) (here : input n ∈ xs) :
    Entries.names s (input n) ∧ Entries.issued s (s.item (input n)) ∧
      Passes.load s.bits s.mode t = Issued.word s.output (s.item (input n)) ∧
      (Separated.first s.mode (s.item (input n))).extra.join .jpeg (Separated.rest s.mode (s.item (input n))) =
        Ends.payload n := by
  obtain ⟨unique, name, placed, joined⟩ := Entries.value account here
  refine ⟨unique, name, ?_, joined⟩
  rw [← packed h]
  exact placed

theorem read {s : HeaderNames.Scan} {xs t n file}
    (scan : Scan) (c : Cursor) (progressive : scan.progressive)
    (h : says s.mode t n) (fits : allowed s.mode n)
    (account : Decoded.Account s xs) (here : input n ∈ xs)
    (feed : Feeds .jpeg file c.bit (s.stream [input n])) :
    let next := { c with bit := c.bit + (s.stream [input n]).length, ends := n }
    scan.firstAc (book s 2) file c = .ok next ∧ scan.laterAc (book s 2) file c = .ok next := by
  have one := single h fits
  have ok : ready s (Events.run s.mode n) := by
    rw [one]
    intro elem mem
    obtain rfl := List.mem_singleton.mp mem
    exact Decoded.checked account _ here
  rw [← one] at feed ⊢
  unfold allowed at fits
  exact EndCodes.run scan c progressive (positive h) (by omega) ok feed

/-- info: 'Kotsubu.Spec.Jpeg.RunToken.layouts' does not depend on any axioms -/
#guard_msgs in #print axioms layouts

/-- info: 'Kotsubu.Spec.Jpeg.RunToken.positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms positive

/-- info: 'Kotsubu.Spec.Jpeg.RunToken.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fields

/-- info: 'Kotsubu.Spec.Jpeg.RunToken.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms single

/-- info: 'Kotsubu.Spec.Jpeg.RunToken.full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms full

/-- info: 'Kotsubu.Spec.Jpeg.RunToken.packed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms packed

/-- info: 'Kotsubu.Spec.Jpeg.RunToken.issued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms issued

/-- info: 'Kotsubu.Spec.Jpeg.RunToken.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms read

end Kotsubu.Spec.Jpeg.RunToken
