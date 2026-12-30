import Spec.Vp8lTallyFollowed
import Spec.Vp8lSame

/-! # Slots for the tables of a line of WebP tiles

groups_fit keeps a line number at each group. It charges a group at
most once on a line, even for tiles that are not neighbours. A slot
can be reused on the next line. The charge against the budget for
reading codes again lasts for the entire picture. -/

namespace Kotsubu.Spec.Vp8l.Tiles
open TallyFollowed

/-- The tile numbers passed to find_group and groups_fit agree,
    including the fallback to the first group. -/
def number (groups tile : Nat) := if tile < groups then tile else 0

theorem number_eq (groups tile : Nat) (small : groups ≤ 65536) :
    tileGroup default default tile groups = number groups tile := by
  have eq : ((groups : Int) % 2 ^ 32).toNat = groups := by omega
  unfold tileGroup number
  rw [eq]
  by_cases h : tile < groups
  · simp [h, Same.small tile (by omega)]
  · simp [h]

/-- A list of tiles, most recent first. -/
def names : List Nat → List Nat
  | [] => []
  | k :: ks => if k ∈ ks then names ks else k :: names ks

theorem member (g : Nat) (ks : List Nat) : g ∈ names ks ↔ g ∈ ks := by
  induction ks with
  | nil => simp [names]
  | cons k ks ih =>
    rw [names]
    split
    next seen =>
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun eq => eq.symm ▸ seen) id⟩
    · simp [ih]

theorem once (ks : List Nat) : (names ks).Nodup := by
  induction ks with
  | nil => simp [names]
  | cons k ks ih =>
    rw [names]
    split
    · exact ih
    next fresh => simp [List.nodup_cons, member, fresh, ih]

structure Checked where
  count : TileTally
  last : Nat → Int

/-- A slot holds -1 before the first line. -/
def initial : Checked := ⟨tileBegin default default default, fun _ => -1⟩

def take (s : Checked) (width slots budget key : Nat) : Checked :=
  let t := tileTake default default s.count width slots budget (s.last key)
  ⟨t, fun k => if k = key then t.line else s.last k⟩

/-- The charge up to this point. «paid» counts earlier complete
    lines, and the list belongs only to the current line. -/
structure Count (s : Checked) (row : Int) (paid : Nat) (ks : List Nat) : Prop where
  here : s.count.line = row
  some : s.count.some = (names ks).length
  all : s.count.all = paid + (names ks).length
  stamps : ∀ k, s.last k ≤ row ∧ (s.last k = row ↔ k ∈ ks)

theorem empty : Count initial 0 0 [] := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro k
  simp [initial]

/-- The line and charge just before the old stamp is compared. -/
def front (s : Checked) (width : Nat) : Checked :=
  if s.count.x = width then
    { s with count := { s.count with line := s.count.line + 1, some := 0, x := 0 } }
  else s

variable {s : Checked} {row : Int} {paid width slots budget key : Nat} {ks : List Nat}

theorem Count.new_line (h : Count s row paid ks) (ends : s.count.x = width) :
    Count (front s width) (row + 1) (paid + (names ks).length) [] := by
  simp only [front, ends, ite_true]
  refine ⟨by simp [h.here], rfl, by simpa [names] using h.all, ?_⟩
  intro k
  have := (h.stamps k).1
  simp only [List.not_mem_nil, iff_false]
  constructor <;> omega

theorem Count.again (h : Count s row paid ks) (more : s.count.x < width) :
    Count (front s width) row paid ks := by
  simpa [front, Nat.ne_of_lt more] using h

private theorem same_last (s : Checked) (width : Nat) : (front s width).last = s.last := by
  unfold front; split <;> rfl

private theorem take_eq (s : Checked) (width slots budget key : Nat)
    (small : s.count.x ≤ 4096) (few : s.count.all ≤ 2 ^ 25) :
    let t := (front s width).count
    let byOne : Nat := if s.last key = t.line then 0 else 1
    let u := (take s width slots budget key).count
    u.x = t.x + 1 ∧ u.line = t.line ∧ u.some = t.some + byOne ∧ u.all = t.all + byOne ∧
      (u.refused = 0 ↔ u.some ≤ (slots : Int) ∧ u.all ≤ budget) := by
  dsimp only [take, tileTake, front]
  by_cases edge : s.count.x = width
  · by_cases hit : s.last key = s.count.line + 1 <;>
      simp [edge, hit, bne_iff_ne, Bool.toNat, Nat.mod_eq_of_lt (show s.count.all < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show s.count.all + 1 < 2 ^ 32 by omega)] <;>
      split <;> simp_all <;> omega
  · by_cases hit : s.last key = s.count.line <;>
      simp [edge, hit, bne_iff_ne, Bool.toNat, Nat.mod_eq_of_lt (show s.count.x + 1 < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show s.count.all < 2 ^ 32 by omega),
        Nat.mod_eq_of_lt (show s.count.all + 1 < 2 ^ 32 by omega)] <;>
      split <;> simp_all <;> omega

/-- For a successful line every distinct group fits. A refusal can
    only be caused by a distinct group beyond one of the two limits. -/
theorem Count.next (h : Count (front s width) row paid ks)
    (small : s.count.x ≤ 4096) (few : s.count.all ≤ 2 ^ 25) (slots budget key : Nat) :
    let u := take s width slots budget key
    u.count.x = (front s width).count.x + 1 ∧ Count u row paid (key :: ks) ∧
      (u.count.refused = 0 ↔ (names (key :: ks)).length ≤ slots ∧
        paid + (names (key :: ks)).length ≤ budget) := by
  obtain ⟨x, line, one, all, refuses⟩ := take_eq s width slots budget key small few
  have rowAt := line.trans h.here
  have hit := (h.stamps key).2
  rw [same_last] at hit
  simp only [h.here, h.some, hit] at one
  simp only [h.here, h.all, hit] at all
  have n : (names (key :: ks)).length = (names ks).length + (if key ∈ ks then 0 else 1) := by
    rw [names]
    split <;> simp [*]
  have inLine : (take s width slots budget key).count.some = (names (key :: ks)).length := by
    rw [n]; omega
  have charge : (take s width slots budget key).count.all = paid + (names (key :: ks)).length := by
    rw [n]; omega
  refine ⟨x, ⟨rowAt, inLine, charge, ?_⟩, ?_⟩
  · intro k
    have old := h.stamps k
    rw [same_last] at old
    have saved : (take s width slots budget key).last k =
        if k = key then (take s width slots budget key).count.line else s.last k := rfl
    rw [saved, rowAt]
    by_cases eq : k = key
    · simp [eq]
    · simpa [eq] using old
  · rw [refuses, inLine, charge]
    omega

theorem distinct_le (ks : List Nat) : (names ks).length ≤ ks.length := by
  induction ks with
  | nil => simp [names]
  | cons k ks ih =>
    rw [names]
    split <;> simp <;> omega

/-- A nonempty prefix specified in reverse order. A new line
    starts with the first tile after the preceding complete line. -/
inductive Line (start : Checked) (width slots budget : Nat) : List Nat → Checked → Prop
  | one {k : Nat} (ok : (take start width slots budget k).count.refused = 0) :
      Line start width slots budget [k] (take start width slots budget k)
  | more {k : Nat} {ks : List Nat} {t : Checked} (previous : Line start width slots budget ks t)
      (ok : (take t width slots budget k).count.refused = 0) :
      Line start width slots budget (k :: ks) (take t width slots budget k)

theorem Line.fits {start : Checked} (l : Line start width slots budget ks s)
    (begin : Count (front start width) row paid []) (zero : (front start width).count.x = 0)
    (inLine : start.count.x ≤ width) (cap : width ≤ 4096)
    (space : paid + ks.length ≤ 2 ^ 25) (len : ks.length ≤ width) :
    s.count.x = ks.length ∧ Count s row paid ks ∧
      (names ks).length ≤ slots ∧ paid + (names ks).length ≤ budget := by
  induction l with
  | @one k ok =>
    have seen : start.count.all = paid := by
      have startAt := begin.all
      unfold front at startAt
      split at startAt <;> simpa [names] using startAt
    obtain ⟨x, count, iff⟩ := begin.next (by omega) (by omega) slots budget k
    exact ⟨by rw [x, zero]; rfl, count, iff.mp ok⟩
  | @more k ks t prev ok ih =>
    simp only [List.length_cons] at len space
    obtain ⟨x, count, _⟩ := ih (by omega) (by omega)
    have more : t.count.x < width := by omega
    have enough : t.count.all ≤ 2 ^ 25 := by
      rw [count.all]
      have := distinct_le ks
      omega
    obtain ⟨next, counted, iff⟩ := (count.again more).next (by omega) enough slots budget k
    exact ⟨by simpa [front, show ks.length ≠ width by omega, x] using next, counted, iff.mp ok⟩

/-- If different slot numbers each name a different group on this
    line, their total is no larger than the list of groups. -/
private theorem occupied (pool : List Nat) (n : Nat) (stored : Nat → Nat)
    (inPool : ∀ i, i < n → stored i ∈ pool)
    (unique : ∀ i j, i < j → j < n → stored i ≠ stored j) : n ≤ pool.length := by
  induction n generalizing pool with
  | zero => omega
  | succ n ih =>
    have inLast := inPool n (by omega)
    have other : ∀ i, i < n → stored i ∈ pool.erase (stored n) := by
      intro i h
      rw [List.mem_erase_of_ne (unique i n h (by omega))]
      exact inPool i (by omega)
    have bound := ih (pool.erase (stored n)) other (fun i j lt hi => unique i j lt (by omega))
    rw [List.length_erase_of_mem inLast] at bound
    have := List.length_pos_of_mem inLast
    omega

/-- Every slot with the current line number contains a group in
    that line. Its group also names this slot. Other lines may
    have stale numbers. -/
structure Tables (slots : Nat) (ks : List Nat) where
  marked : Nat → Bool
  group : Nat → Nat
  slot : Nat → Nat
  inLine : ∀ i, i < slots → marked i → group i ∈ ks
  points : ∀ i, i < slots → marked i → slot (group i) = i

/-- The failure condition of free_slot cannot hold on a miss.
    Requests may skip tiles or revisit the same tile. -/
theorem Tables.free (t : Tables slots ks) (fits : (names ks).length ≤ slots)
    (needed : key ∈ ks) (miss : ∀ i, i < slots → t.marked i → t.group i ≠ key) :
    ∃ i, i < slots ∧ t.marked i = false := by
  apply Classical.byContradiction
  intro bad
  have used : ∀ i, i < slots → t.marked i := by
    intro i hi
    cases e : t.marked i
    · exact False.elim (bad ⟨i, hi, e⟩)
    · rfl
  let all := fun i => if i = slots then key else t.group i
  have seen : ∀ i, i < slots + 1 → all i ∈ names ks := by
    intro i hi
    rw [member]
    unfold all
    split
    · exact needed
    · exact t.inLine i (by omega) (used i (by omega))
  have distinct : ∀ i j, i < j → j < slots + 1 → all i ≠ all j := by
    intro i j lt hi
    have fresh := used i (by omega)
    have no := miss i (by omega) fresh
    unfold all
    rw [ite_eq_right (by omega : ¬ i = slots)]
    split
    · exact no
    next other =>
      intro same
      have pi := t.points i (by omega) fresh
      have pj := t.points j (by omega) (used j (by omega))
      rw [same, pj] at pi
      omega
  have := occupied (names ks) _ _ seen distinct
  omega

/-- A hit can also come from an earlier line. A stale number is
    harmless unless its slot still names this same group. -/
def Tables.hit (t : Tables slots ks) (k : Nat) : Prop :=
  t.slot k < slots ∧ t.group (t.slot k) = k

structure Choice (t : Tables slots ks) (key pos : Nat) : Prop where
  valid : pos < slots
  hit : t.hit key → pos = t.slot key
  miss : ¬t.hit key → t.marked pos = false

theorem Tables.choose (t : Tables slots ks) (fits : (names ks).length ≤ slots)
    (needed : key ∈ ks) : ∃ pos, Choice t key pos := by
  by_cases present : t.hit key
  · exact ⟨_, present.1, fun _ => rfl, fun no => False.elim (no present)⟩
  · have absent : ∀ i, i < slots → t.marked i → t.group i ≠ key := by
      intro i lo live eq
      have place := t.points i lo live
      rw [eq] at place
      apply present
      unfold Tables.hit
      rw [place]
      exact ⟨lo, eq⟩
    obtain ⟨i, inside, free⟩ := t.free fits needed absent
    exact ⟨i, inside, fun yes => False.elim (present yes), fun _ => free⟩

variable {t : Tables slots ks} {pos : Nat}

theorem Choice.same (c : Choice t key pos) {i : Nat} (valid : i < slots) (mark : t.marked i) :
    i = pos ↔ t.group i = key := by
  constructor
  · rintro rfl
    by_cases ok : t.hit key
    · rw [c.hit ok]; exact ok.2
    · rw [c.miss ok] at mark; contradiction
  · intro group
    have place := t.points i valid mark
    rw [group] at place
    have ok : t.hit key := by
      unfold Tables.hit
      rw [place]
      exact ⟨valid, group⟩
    exact (c.hit ok |>.trans place).symm

/-- The assignments of fill_slot and find_group. On a hit the
    group and slot already agree, and only the line is changed. -/
def Choice.load (c : Choice t key pos) (needed : key ∈ ks) : Tables slots ks where
  marked i := if i = pos then true else t.marked i
  group i := if i = pos then key else t.group i
  slot k := if k = key then pos else t.slot k
  inLine i lo mark := by
    split
    · exact needed
    next ne => exact t.inLine i lo (by simpa [ne] using mark)
  points i lo mark := by
    by_cases eq : i = pos
    · simp [eq]
    have before : t.marked i := by simpa [eq] using mark
    have ne : t.group i ≠ key := fun h => eq ((c.same lo before).mpr h)
    simp [eq, ne, t.points i lo before]

def Live (t : Tables slots ks) (seen : List Nat) :=
  ∀ g, g ∈ seen → ∃ i, i < slots ∧ t.marked i ∧ t.group i = g

theorem Choice.stays (c : Choice t key pos) (needed : key ∈ ks) {seen : List Nat}
    (before : Live t seen) : Live (c.load needed) (key :: seen) := by
  intro g present
  by_cases same : g = key
  · exact ⟨pos, c.valid, by simp [Choice.load], by simp [Choice.load, same]⟩
  obtain ⟨i, lo, mark, group⟩ := before g ((List.mem_cons.mp present).resolve_left same)
  have ne : i ≠ pos := fun h => same (group.symm.trans ((c.same lo mark).mp h))
  exact ⟨i, lo, by simp [Choice.load, ne, mark], by simp [Choice.load, ne, group]⟩

theorem Live.hit {seen : List Nat} (live : Live t seen) (again : key ∈ seen) : t.hit key := by
  obtain ⟨i, lo, mark, group⟩ := live key again
  have place := t.points i lo mark
  rw [group] at place
  unfold Tables.hit
  rw [place]
  exact ⟨lo, group⟩

/-- Each miss on this line belongs to a different group. Record
    the actual misses, independently of the order of tile requests. -/
structure Loaded (t : Tables slots ks) (misses : List Nat) : Prop where
  live : Live t misses
  once : misses.Nodup
  used : ∀ k, k ∈ misses → k ∈ ks

theorem Loaded.begin (t : Tables slots ks) : Loaded t [] :=
  ⟨by simp [Live], .nil, by simp⟩

theorem Loaded.step {misses : List Nat} (ready : Loaded t misses)
    (c : Choice t key pos) (needed : key ∈ ks) :
    let next := c.load needed
    (t.hit key → Loaded next misses) ∧
    (¬ t.hit key → Loaded next (key :: misses)) := by
  have live := c.stays needed ready.live
  constructor
  · intro _
    exact ⟨fun g h => live g (List.mem_cons_of_mem _ h), ready.once, ready.used⟩
  · intro new
    have fresh : key ∉ misses := fun h => new (ready.live.hit h)
    refine ⟨live, List.nodup_cons.mpr ⟨fresh, ready.once⟩, ?_⟩
    intro g h
    rcases List.mem_cons.mp h with rfl|h
    · exact needed
    · exact ready.used _ h

private theorem length_le (xs ys : List Nat) (once : xs.Nodup)
    (each : ∀ k, k ∈ xs → k ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have head := each x (by simp)
    obtain ⟨fresh, later⟩ := List.nodup_cons.mp once
    have le := ih (ys.erase x) later (by
      intro k mem
      have ne : k ≠ x := by rintro rfl; exact fresh mem
      rw [List.mem_erase_of_ne ne]
      exact each k (by simp [mem]))
    rw [List.length_erase_of_mem head] at le
    have := List.length_pos_of_mem head
    rw [List.length_cons]
    omega

theorem Loaded.room {start : Checked} {misses : List Nat} (ready : Loaded t misses)
    (line : Line start width slots budget ks s)
    (begin : Count (front start width) row paid []) (zero : (front start width).count.x = 0)
    (inLine : start.count.x ≤ width) (cap : width ≤ 4096)
    (space : paid + ks.length ≤ 2 ^ 25) (len : ks.length ≤ width) :
    misses.length ≤ (names ks).length ∧ paid + misses.length ≤ budget ∧
      ∀ k, k ∈ ks → ∃ index, Choice t k index := by
  obtain ⟨_, _, fits, total⟩ := line.fits begin zero inLine cap space len
  have le := length_le misses (names ks) ready.once (fun k h => (member k ks).mpr (ready.used k h))
  exact ⟨le, by omega, fun _ needed => t.choose fits needed⟩

/-- The successive starting bits of the groups in readGroups.
    An unused group still takes part in the file order. -/
def Located (f : File) (bits : Nat) (groups : List Group) (start : Nat → Nat) :=
  ∀ k, k < groups.length → readGroup bits f (start k) = .ok (groups[k]!, start (k + 1))

theorem locations {f : File} {bits begin stop : Nat} {groups : List Group} (keys : List Nat)
    (read : (keys.mapM fun _ => readGroup bits) f begin = .ok (groups, stop)) :
    ∃ start, Located f bits groups start ∧ start 0 = begin ∧ start groups.length = stop ∧
      groups.length = keys.length := by
  induction keys generalizing begin groups with
  | nil =>
    change (Except.ok ([], begin) : Read (List Group × Nat)) = _ at read
    cases read
    exact ⟨fun _ => stop, by simp [Located], rfl, rfl, rfl⟩
  | cons k keys ih =>
    rw [List.mapM_cons] at read
    obtain ⟨g, j, first, tail⟩ := Same.bind_ok read
    obtain ⟨gs, q, rest, last⟩ := Same.bind_ok tail
    change (Except.ok (g :: gs, q) : Read (List Group × Nat)) = _ at last
    cases last
    obtain ⟨pos, found, zero, finish, size⟩ := ih rest
    refine ⟨fun n => if n = 0 then begin else pos (n - 1), ?_, rfl, ?_, ?_⟩
    · intro n inside
      cases n with
      | zero => simpa [zero] using first
      | succ n => simpa using found n (by simpa using inside)
    · simpa using finish
    · simp [size]

/-- The slot lookup may compact and reuse groups. At every selected
    group, reading at the recorded start gives all five original
    codes, and finishes exactly where the next group starts. -/
theorem reread {f : File} {bits n begin stop : Nat} {groups : List Group}
    (read : ((List.range n).mapM fun _ => readGroup bits) f begin = .ok (groups, stop)) :
    ∃ start : Nat → Nat, start 0 = begin ∧ start n = stop ∧
      ∀ (rank : Nat → Option Nat) (remembered : Nat → Nat),
        (∀ i id, i < n → rank i = some id → remembered id = start i) →
      ∀ i id, i < n → rank i = some id → readGroup bits f (remembered id) = .ok (groups[i]!, start (i + 1)) := by
  obtain ⟨start, found, zero, last, size⟩ := locations _ read
  rw [List.length_range] at size
  rw [size] at last
  refine ⟨start, zero, last, ?_⟩
  intro rank remembered keep i id hi kept
  rw [keep i id hi kept]
  exact found i (by omega)

/-- A history of slot choices on this line. The number and order of
    requests are arbitrary. In particular a group can be requested
    on every pixel row of its tile. -/
inductive Requests (slots : Nat) (ks : List Nat) : Tables slots ks → List Nat → Prop
  | start (t : Tables slots ks) (clear : ∀ i, i < slots → t.marked i = false) :
      Requests slots ks t []
  | hit {t : Tables slots ks} {ms : List Nat} {k i : Nat}
      (previous : Requests slots ks t ms) (present : t.hit k)
      (c : Choice t k i) (needed : k ∈ ks) : Requests slots ks (c.load needed) ms
  | miss {t : Tables slots ks} {ms : List Nat} {k i : Nat}
      (previous : Requests slots ks t ms) (absent : ¬ t.hit k)
      (c : Choice t k i) (needed : k ∈ ks) : Requests slots ks (c.load needed) (k :: ms)

theorem Requests.loaded {ms : List Nat} (history : Requests slots ks t ms) :
    Loaded t ms := by
  induction history with
  | start t _ => exact Loaded.begin t
  | hit _ present c needed ih => exact (ih.step c needed).1 present
  | miss _ absent c needed ih => exact (ih.step c needed).2 absent

/-- A group needed later on this line cannot run out of places.
    If free_slot finds only marked slots, it has contradicted the
    successful tally of this line. -/
theorem Requests.available {ms : List Nat} (history : Requests slots ks t ms)
    (fits : (names ks).length ≤ slots) (needed : key ∈ ks) :
    (∃ i, Choice t key i) ∧ ((∀ i, i < slots → t.marked i) → t.hit key) ∧
      (key ∈ ms → t.hit key) := by
  refine ⟨t.choose fits needed, ?_, history.loaded.live.hit⟩
  intro full
  by_cases absent : t.hit key
  · exact absent
  exfalso
  obtain ⟨i, chosen⟩ := t.choose fits needed
  have := full i chosen.valid
  simp [chosen.miss absent] at this

/-- Both lists grow at the front, just like the tile keys on a line.
    The two sums distinguish a reserved read from an actual miss. -/
def reserved : List (List Nat) → Nat
  | [] => 0
  | ks :: rows => reserved rows + (names ks).length

inductive Picture (width slots budget : Nat) : List (List Nat) → Checked → Nat → Prop
  | start : Picture width slots budget [] initial 0
  | line {rows : List (List Nat)} {before after : Checked}
      {ks ms : List Nat} {reads : Nat} {t : Tables slots ks}
      (previous : Picture width slots budget rows before reads)
      (complete : ks.length = width)
      (accepted : Line before width slots budget ks after)
      (used : Requests slots ks t ms) :
      Picture width slots budget (ks :: rows) after (reads + ms.length)

variable {rows : List (List Nat)} {reads : Nat}

theorem Picture.bill (p : Picture width slots budget rows s reads)
    (wide : 0 < width) (cap : width ≤ 4096) (size : rows.length * width ≤ 2 ^ 25) :
    Count (front s width) (rows.length : Int) (reserved rows) [] ∧
      (front s width).count.x = 0 ∧ s.count.x ≤ width ∧
      reads ≤ reserved rows ∧ reserved rows ≤ rows.length * width ∧ reserved rows ≤ budget ∧
      ∀ line ∈ rows, (names line).length ≤ slots := by
  induction p with
  | start =>
    have h : initial.count.x ≠ width := Nat.ne_of_lt wide
    simp only [List.length_nil, front, h, ite_false, reserved]
    exact ⟨empty, rfl, Nat.zero_le _, Nat.le_refl 0, Nat.zero_le _, Nat.zero_le _, by simp⟩
  | @line rows before after ks ms n t previous complete accepted used ih =>
    simp only [List.length_cons, Nat.succ_mul] at size
    obtain ⟨ready, zero, upto, old, bound, _, fit⟩ := ih (by omega)
    have space : reserved rows + ks.length ≤ 2 ^ 25 := by omega
    obtain ⟨usedSlots, tally, slotsOk, budgetOk⟩ :=
      accepted.fits ready zero upto cap space (by omega)
    obtain ⟨misses, _⟩ := used.loaded.room accepted ready zero upto cap space (by omega)
    have ends : after.count.x = width := by omega
    simp only [List.length_cons, Nat.succ_mul, reserved]
    refine ⟨by simpa using tally.new_line ends, by simp [front, ends], by omega, by omega, ?_, budgetOk, ?_⟩
    · have := distinct_le ks
      omega
    · intro line inside
      rcases List.mem_cons.mp inside with rfl | tail
      · exact slotsOk
      · exact fit line tail

/-- The subtraction by groups_fit covers all re-reads on all the lines,
    including lines with only hits and groups reused between lines. -/
theorem Picture.enough (p : Picture width slots budget rows s reads)
    (wide : 0 < width) (cap : width ≤ 4096) (size : rows.length * width ≤ 2 ^ 25) :
    s.count.all = reserved rows ∧ reads + (budget - s.count.all) ≤ budget ∧
      s.count.all ≤ budget ∧ ∀ line ∈ rows, (names line).length ≤ slots := by
  obtain ⟨tally, _, _, paid, _, fits, each⟩ := p.bill wide cap size
  have h : s.count.all = reserved rows := by
    have total := tally.all
    simp only [names, List.length_nil, Nat.add_zero] at total
    unfold front at total
    split at total <;> exact total
  exact ⟨h, by omega, by omega, each⟩

end Kotsubu.Spec.Vp8l.Tiles
