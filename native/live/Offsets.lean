import Std

/- GIF LZW, Appendix F of GIF89a. Model the dictionary after the bit
   reader: `prev ++ [head current]` is the entry the prefix decoder adds.
   The implementation stores just two consecutive starts. This file proves
   the lookup invariant, including out[written] for the KwKwK case, not
   the sub-block reader, arbitrary C memory accesses or the whole codec. -/
namespace Proxy.Offsets

abbrev Bytes := List UInt8

structure Entry where
  start : Nat
  stop : Nat
  phrase : Bytes

def read (buffer : Bytes) (start stop : Nat) :=
  (buffer.drop start).take (stop + 1 - start)

def Valid (buf : Bytes) (e : Entry) : Prop :=
  ∃ left right : Bytes,
    buf = left ++ e.phrase ++ right ∧ e.start = left.length ∧
    e.stop + 1 = e.start + e.phrase.length ∧ e.start < e.stop

theorem lookup {buf : Bytes} {e : Entry} (ok : Valid buf e) :
    read buf e.start e.stop = e.phrase ∧ e.stop < buf.length := by
  obtain ⟨left, right, rfl, start, count, _⟩ := ok
  constructor
  · rw [read, count, Nat.add_sub_cancel_left, start, List.append_assoc]
    simp
  · simp only [List.length_append]
    omega

theorem persists {buf : Bytes} {e : Entry} (ok : Valid buf e) (more : Bytes) :
    Valid (buf ++ more) e := by
  obtain ⟨left, right, rfl, a, b, c⟩ := ok
  exact ⟨left, right ++ more, List.append_assoc _ _ _, a, b, c⟩

def entry (pastBytes previous : Bytes) (b : UInt8) : Entry :=
  ⟨pastBytes.length, pastBytes.length + previous.length, previous ++ [b]⟩

theorem inserted (pastBytes previous : Bytes) (h : 0 < previous.length)
    (b : UInt8) (tail : Bytes) :
    Valid ((pastBytes ++ previous) ++ b :: tail) (entry pastBytes previous b) := by
  refine ⟨pastBytes, tail, ?_, rfl, ?_, ?_⟩
  · simp [entry, List.append_assoc]
  · simp [entry, Nat.add_assoc]
  · simp [entry, h]

/- A clear discards every code but keeps the bytes already written.
   When the table is full, new phrases do not add a slot. Entries are
   listed newest first here; C indexes them by code instead. -/
inductive History : Bytes → List Entry → Prop where
  | clear (buf : Bytes) : History buf []
  | insert {pastBytes previous : Bytes} {t : List Entry}
      (past : History (pastBytes ++ previous) t) (nonempty : 0 < previous.length)
      (head : UInt8) (tail : Bytes) :
      History ((pastBytes ++ previous) ++ head :: tail) (entry pastBytes previous head :: t)
  | keep {buf : Bytes} {t : List Entry} (past : History buf t) (more : Bytes) :
      History (buf ++ more) t

theorem invariant {buf : Bytes} {t : List Entry} (steps : History buf t) :
    ∀ e ∈ t, Valid buf e := by
  induction steps with
  | clear => simp
  | insert _ nonempty head tail ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | old
    · exact inserted _ _ nonempty _ _
    · exact persists (ih e old) _
  | keep _ more ih =>
    intro e member
    exact persists (ih e member) more

theorem decoded {buf : Bytes} {t : List Entry} (steps : History buf t)
    {e : Entry} (mem : e ∈ t) :
    read buf e.start e.stop = e.phrase ∧ e.stop < buf.length :=
  lookup (invariant steps e mem)

/- When the next code is exactly the one about to be added, its first
   symbol is known: use the previous phrase's own first symbol. -/
theorem next_code (pastBytes tail : Bytes) (first : UInt8) :
    let buf := pastBytes ++ first :: tail
    let start := pastBytes.length
    let written := buf.length
    let seed := buf[start]'(by simp [buf, start])
    read (buf ++ [seed]) start written = (first :: tail) ++ [first] := by
  dsimp
  have get : (pastBytes ++ first :: tail)[pastBytes.length]'(by simp) = first := by
    simp
  rw [get, read]
  simp [List.append_assoc, Nat.add_assoc]
  exact List.take_of_length_le (by simp)

theorem dictionary_bound (code next : Nat) (ok : code ≤ next) (fits : code < 4096) :
    code + 1 ≤ (if next < 4096 then next + 1 else 4096) ∧
    (code = next → next < 4096) := by
  split <;> omega

theorem padded_copy (start stop written pixels : Nat)
    (previous : start < stop) (available : stop ≤ written)
    (in_frame : written < pixels) (budget : stop + 1 - start ≤ pixels - written)
    (limit : pixels ≤ 65536) :
    start + 16 ≤ pixels + 16 ∧ written + 16 ≤ pixels + 16 ∧
    written + (stop + 1 - start) ≤ pixels ∧ start + (stop + 1 - start) ≤ pixels ∧
    stop + 1 ≤ 65536 := by
  omega

end Proxy.Offsets
