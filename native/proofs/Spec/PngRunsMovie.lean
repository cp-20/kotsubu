import Spec.PngEndsSame
import Spec.PngInfoSame

/-! # What a file with one picture has

If the definition has a single picture for a file, and this is the one of the image data, then the reader for still
pictures never leaves it to the reader for animations. -/

namespace Kotsubu.Spec.Png.Places

open ReadFacts

/- ---- Animations with one frame ---- -/

theorem frames_front : ∀ l : List Chunk, (byFrame l).1 = l.takeWhile (·.type != "fcTL")
  | [] => rfl
  | c :: more => by
    have ih := frames_front more
    unfold byFrame
    generalize byFrame more = found at ih
    obtain ⟨front, frames⟩ := found
    by_cases is : c.type = "fcTL"
    · simp [is]
    · simpa [is] using ih

theorem frames_join : ∀ l : List Chunk, join l "IDAT" = join (byFrame l).1 "IDAT" ++ ((byFrame l).2.map fun e => join e.2 "IDAT").foldr (· ++ ·) .empty
  | [] => by simp [byFrame, join_nil]
  | c :: more => by
    have ih := frames_join more
    unfold byFrame
    generalize byFrame more = found at ih
    obtain ⟨front, frames⟩ := found
    rw [join_cons]
    by_cases is : c.type = "fcTL"
    · have other : c.type ≠ "IDAT" := by rw [is]; decide
      simp only [is, ite_true, List.map_cons, List.foldr_cons, join_nil, ByteArray.empty_append]
      rw [ite_eq_right (by decide)]; exact ih
    · simp only [is, ite_false]
      by_cases data : c.type = "IDAT"
      · rw [ite_eq_left data, ih, join_cons, ite_eq_left data, ByteArray.append_assoc]
      · rw [ite_eq_right data, ih, join_cons, ite_eq_right data]; simp only [ByteArray.empty_append]

theorem frames_mem : ∀ {l : List Chunk} {c : Chunk}, c ∈ l → c.type ≠ "fcTL" → c ∈ (byFrame l).1 ∨ ∃ e ∈ (byFrame l).2, c ∈ e.2
  | [], _, hc, _ => by cases hc
  | d :: more, c, hc, other => by
    have ih := fun h => frames_mem (l := more) (c := c) h other
    unfold byFrame
    generalize byFrame more = found at ih
    obtain ⟨front, frames⟩ := found
    dsimp only at ih ⊢
    rcases List.mem_cons.mp hc with rfl | hc
    · rw [ite_eq_right other]; exact .inl (by simp)
    · split
      · rcases ih hc with old | ⟨e, he, inside⟩
        · exact .inr ⟨_, List.mem_cons_self, old⟩
        · exact .inr ⟨e, List.mem_cons_of_mem _ he, inside⟩
      · rcases ih hc with old | there
        · exact .inl (List.mem_cons_of_mem _ old)
        · exact .inr there

theorem join_filter {keep : Chunk → Bool} (keeps : ∀ c, c.type = "IDAT" → keep c = true) : ∀ cs : List Chunk, join (cs.filter keep) "IDAT" = join cs "IDAT"
  | [] => rfl
  | c :: cs => by
    have ih := join_filter keeps cs
    rw [join_cons, List.filter_cons]
    by_cases kept : keep c = true
    · rw [ite_eq_left kept, join_cons, ih]
    · rw [ite_eq_right kept, ite_eq_right (fun is => kept (keeps c is)), ih, ByteArray.empty_append]

/-- The first fcTL chunk is in front of the image data. So nothing of that is in front of the first frame. -/
theorem framed_first {keep : Chunk → Bool} (keeps : ∀ c, c.type = "fcTL" → keep c = true) : ∀ cs : List Chunk,
    (∃ c ∈ cs.takeWhile (·.type != "IDAT"), c.type = "fcTL") → ∀ d ∈ (cs.filter keep).takeWhile (·.type != "fcTL"), d.type ≠ "IDAT"
  | [], ⟨_, hc, _⟩, _, _ => by cases hc
  | c :: cs, there, d, hd => by
    by_cases data : c.type = "IDAT"
    · simp [data] at there
    by_cases first : c.type = "fcTL"
    · simp [List.filter_cons, keeps c first, first] at hd
    · have rest : ∃ c ∈ cs.takeWhile (·.type != "IDAT"), c.type = "fcTL" := by
        obtain ⟨e, he, is⟩ := there
        rw [List.takeWhile_cons_of_pos (by simpa using data)] at he
        rcases List.mem_cons.mp he with rfl | he
        · exact absurd is first
        · exact ⟨e, he, is⟩
      rw [List.filter_cons] at hd
      split at hd
      · rw [List.takeWhile_cons_of_pos (by simpa using first)] at hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact data
        · exact framed_first keeps cs rest d hd
      · exact framed_first keeps cs rest d hd

theorem one_frame {l : Look} {cs : List Chunk} {actl : File} {steps : List Kotsubu.Spec.Step} {plays : Option Nat} {image : Image}
    (ok : animation l cs actl = .ok (steps, plays)) (one : steps.map (·.image) = [image]) (there : ∃ c ∈ cs, c.type = "IDAT")
    (first : ∃ c ∈ cs.takeWhile (·.type != "IDAT"), c.type = "fcTL") :
    actl.size = 8 ∧ big32 actl 0 = 1 ∧ l.image l.header.w l.header.h (join cs "IDAT") = .ok image := by
  unfold animation at ok
  obtain ⟨size, ok⟩ := rule_ok.mp ok
  obtain ⟨frames, number, ok⟩ := bind_ok.mp ok
  obtain ⟨_, _, ok⟩ := bind_ok.mp ok
  dsimp only at ok
  obtain ⟨_, _, ok⟩ := bind_ok.mp ok
  obtain ⟨_, ok⟩ := rule_ok.mp ok
  have joined := frames_join (cs.filter fun c => ["fcTL", "IDAT", "fdAT"].contains c.type)
  have front := frames_front (cs.filter fun c => ["fcTL", "IDAT", "fdAT"].contains c.type)
  rw [join_filter (by intro c is; simp [is])] at joined
  have early := framed_first (keep := fun c => ["fcTL", "IDAT", "fdAT"].contains c.type) (by intro c is; simp [is]) cs first
  rw [← front] at early
  have none' := join_none early
  obtain ⟨⟨before, parts⟩, found'⟩ : ∃ found, byFrame (cs.filter fun c => ["fcTL", "IDAT", "fdAT"].contains c.type) = found := ⟨_, rfl⟩
  rw [found'] at ok joined none' early
  dsimp only at ok joined none' early
  obtain ⟨_, ok⟩ := rule_ok.mp ok
  obtain ⟨many, ok⟩ := rule_ok.mp ok
  obtain ⟨steps', made, ok⟩ := bind_ok.mp ok
  cases pure_ok.mp ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at many
  rw [none', ByteArray.empty_append] at joined
  match parts, many, made, joined with
  | [], many, _, _ => simp at many; omega
  | [(fctl, chs)], many, made, joined =>
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mapM_cons, List.mapM_nil] at made
    obtain ⟨step, framed, made⟩ := bind_ok.mp made
    obtain ⟨_, nothing, made⟩ := bind_ok.mp made
    cases pure_ok.mp nothing
    cases pure_ok.mp made
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at one
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, ByteArray.append_empty] at joined
    refine ⟨by simpa using size, by rw [← number_of' number]; simpa using many.2.symm, ?_⟩
    have some : chs.any (·.type == "IDAT") = true := by
      cases no : chs.any (·.type == "IDAT") with
      | true => rfl
      | false =>
        obtain ⟨c, hc, is⟩ := there
        have there := frames_mem (l := cs.filter fun c => ["fcTL", "IDAT", "fdAT"].contains c.type) (List.mem_filter.mpr ⟨hc, by simp [is]⟩) (by rw [is]; decide)
        rw [found'] at there
        rcases there with old | ⟨e, he, inside⟩
        · exact absurd is (early c old)
        · rw [List.mem_singleton.mp he] at inside
          have := List.any_eq_false.mp no c inside
          simp [is] at this
    unfold frame at framed
    obtain ⟨_, framed⟩ := rule_ok.mp framed
    obtain ⟨w, _, framed⟩ := bind_ok.mp framed
    obtain ⟨h, _, framed⟩ := bind_ok.mp framed
    obtain ⟨_, _, framed⟩ := bind_ok.mp framed
    obtain ⟨_, _, framed⟩ := bind_ok.mp framed
    obtain ⟨_, framed⟩ := rule_ok.mp framed
    obtain ⟨_, framed⟩ := rule_ok.mp framed
    obtain ⟨_, _, framed⟩ := bind_ok.mp framed
    obtain ⟨_, _, framed⟩ := bind_ok.mp framed
    obtain ⟨_, _, framed⟩ := bind_ok.mp framed
    dsimp only at framed one
    split at framed
    all_goals
      obtain ⟨_, after, framed⟩ := bind_ok.mp framed
      first
      | (cases after; done)
      | (obtain ⟨_, _, framed⟩ := bind_ok.mp framed
         obtain ⟨_, framed⟩ := rule_ok.mp framed
         simp only [some, decide_true, Bool.true_and, Bool.and_self, eq_self, ite_true] at framed
         obtain ⟨_, framed⟩ := rule_ok.mp framed
         obtain ⟨sides, framed⟩ := rule_ok.mp framed
         obtain ⟨_, which, framed⟩ := bind_ok.mp framed
         cases pure_ok.mp which
         obtain ⟨image', drawn, framed⟩ := bind_ok.mp framed
         cases pure_ok.mp framed
         simp only [Bool.and_eq_true, decide_eq_true_eq] at sides
         dsimp only at one
         rw [joined, ← sides.1, ← sides.2, ← one]; exact drawn)
  | a :: b :: more, _, made, _ =>
    simp only [List.zipIdx_cons, List.mapM_cons] at made
    obtain ⟨_, _, made⟩ := bind_ok.mp made
    obtain ⟨_, two, made⟩ := bind_ok.mp made
    obtain ⟨_, _, two⟩ := bind_ok.mp two
    obtain ⟨_, _, two⟩ := bind_ok.mp two
    cases pure_ok.mp two
    cases pure_ok.mp made
    simp at one

/- ---- The answer 416 ---- -/

/-- read_info() only leaves a file to the reader for animations if the acTL chunk says so. -/
theorem follow_moves {i : Info} {cs : List Chunk} (ok : i.follow cs = .error 416) :
    (∃ c ∈ cs.takeWhile (·.type != "IDAT"), c.type = "acTL" ∧ (c.data.size ≠ 8 ∨ big32 c.data 0 ≠ 1)) ∨
      (i.framed = false ∧ (∀ c ∈ cs.takeWhile (·.type != "IDAT"), c.type ≠ "fcTL") ∧ (i.moving = true ∨ ∃ c ∈ cs.takeWhile (·.type != "IDAT"), c.type = "acTL")) := by
  induction cs generalizing i with
  | nil => cases ok
  | cons c cs ih =>
    rw [Info.follow] at ok
    by_cases head : c.type = "IHDR"
    · rw [ite_eq_left head] at ok; cases ok
    rw [ite_eq_right head] at ok
    by_cases data : c.type = "IDAT"
    · rw [ite_eq_left data] at ok
      by_cases empty : i.type = 3 ∧ i.entries = 0
      · rw [ite_eq_left empty] at ok; cases ok
      rw [ite_eq_right empty] at ok
      by_cases moves : i.moving = true ∧ ¬i.framed = true
      · exact .inr ⟨by simpa using moves.2, by simp [data], .inl moves.1⟩
      · rw [ite_eq_right moves] at ok; cases ok
    rw [ite_eq_right data] at ok
    rw [List.takeWhile_cons_of_pos (by simpa using data)]
    cases next : i.chunk c with
    | error e =>
      rw [next] at ok
      cases ok
      refine .inl ⟨c, by simp, ?_⟩
      unfold Info.chunk at next
      split at next
      · cases next
      · cases next
      · cases next
      · cases next
      · cases next
      · next is =>
        split at next
        · next wrong => exact ⟨is, wrong⟩
        · cases next
      · cases next
      · cases next
    | ok j =>
      rw [next] at ok
      have same : (c.type ≠ "fcTL" → j.framed = i.framed) ∧ (c.type = "fcTL" → j.framed = true) ∧ (j.moving = true → i.moving = true ∨ c.type = "acTL") := by
        unfold Info.chunk at next
        split at next
        · next is => cases next; unfold Info.colors; split <;> exact ⟨fun _ => rfl, fun h => absurd (is.symm.trans h) (by decide), fun h => .inl h⟩
        · next is => cases next; unfold Info.hidden; (repeat' split) <;> exact ⟨fun _ => rfl, fun h => absurd (is.symm.trans h) (by decide), fun h => .inl h⟩
        · next is => cases next; split <;> exact ⟨fun _ => rfl, fun h => absurd (is.symm.trans h) (by decide), fun h => .inl h⟩
        · next is => cases next; exact ⟨fun _ => rfl, fun h => absurd (is.symm.trans h) (by decide), fun h => .inl h⟩
        · next is => cases next; split <;> exact ⟨fun _ => rfl, fun h => absurd (is.symm.trans h) (by decide), fun h => .inl h⟩
        · next is =>
          split at next
          · cases next
          · cases next; exact ⟨fun _ => rfl, fun h => absurd (is.symm.trans h) (by decide), fun _ => .inr is⟩
        · next is => cases next; exact ⟨fun h => absurd is h, fun _ => rfl, fun h => .inl h⟩
        · next _ _ _ _ _ _ no => cases next; exact ⟨fun _ => rfl, fun h => absurd h no, fun h => .inl h⟩
      rcases ih ok with ⟨d, hd, wrong⟩ | ⟨framed, none', moves⟩
      · exact .inl ⟨d, List.mem_cons_of_mem _ hd, wrong⟩
      · have other : c.type ≠ "fcTL" := fun is => by rw [same.2.1 is] at framed; cases framed
        refine .inr ⟨by rw [← same.1 other]; exact framed, fun d hd => ?_, ?_⟩
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact other
          · exact none' d hd
        · rcases moves with moves | ⟨d, hd, is⟩
          · rcases same.2.2 moves with old | is
            · exact .inl old
            · exact .inr ⟨c, by simp, is⟩
          · exact .inr ⟨d, List.mem_cons_of_mem _ hd, is⟩

/- ---- The file ---- -/

/-- What the definition and the reader say about a file with one picture -/
structure Single (f : File) (movie : Movie) (picture : Grid Light) (cs : List Chunk) (l : Look) (i : Info) : Prop where
  all : chunks f f.size 8 = .ok cs
  order : ordered cs = .ok ()
  image : l.image i.w i.h (join cs "IDAT") = .ok (.pixels picture)
  sides : movie.w = i.w ∧ movie.h = i.h
  kind : movie.kind = .png
  reads : readInfo cs = .ok i
  shows : i.Shows l
  known : ∃ n depths, (n, l.header.type, depths) ∈ colorTypes ∧ l.header.depth ∈ depths

theorem header_known {data : File} {h : Header} (ok : header data = .ok h) : ∃ n depths, (n, h.type, depths) ∈ colorTypes ∧ h.depth ∈ depths := by
  unfold header at ok
  obtain ⟨_, ok⟩ := rule_ok.mp ok
  obtain ⟨_, _, ok⟩ := bind_ok.mp ok
  obtain ⟨_, _, ok⟩ := bind_ok.mp ok
  obtain ⟨_, ok⟩ := rule_ok.mp ok
  obtain ⟨_, _, ok⟩ := bind_ok.mp ok
  obtain ⟨n, _, ok⟩ := bind_ok.mp ok
  split at ok
  · cases ok
  · next type depths found =>
    obtain ⟨fits, ok⟩ := rule_ok.mp ok
    obtain ⟨_, _, ok⟩ := bind_ok.mp ok
    obtain ⟨_, ok⟩ := rule_ok.mp ok
    obtain ⟨_, _, ok⟩ := bind_ok.mp ok
    obtain ⟨_, ok⟩ := rule_ok.mp ok
    obtain ⟨_, _, ok⟩ := bind_ok.mp ok
    obtain ⟨_, ok⟩ := rule_ok.mp ok
    cases pure_ok.mp ok
    refine ⟨n, depths, ?_, by simpa using fits⟩
    match n, found with
    | 0, h | 2, h | 3, h | 4, h | 6, h => cases h; simp [colorTypes]
    | 1, h | 5, h => cases h
    | n + 7, h => simp [colorTypes, List.lookup] at h

theorem single {f : File} {movie : Movie} {picture : Grid Light} (ok : readPng f = .ok movie) (one : movie.steps.map (·.image) = [.pixels picture])
    (cover : movie.cover = false) (wide : movie.w ≤ 8192) (high : movie.h ≤ 8192) : ∃ cs l i, Single f movie picture cs l i := by
  have whole := ok
  unfold readPng at ok
  obtain ⟨_, ok⟩ := rule_ok.mp ok
  obtain ⟨cs, all, ok⟩ := bind_ok.mp ok
  obtain ⟨order, image, _⟩ := image_there whole all
  obtain ⟨_, _, ok⟩ := bind_ok.mp ok
  obtain ⟨h, head, ok⟩ := bind_ok.mp ok
  obtain ⟨l, look', ok⟩ := bind_ok.mp ok
  obtain ⟨still, made, ok⟩ := bind_ok.mp ok
  have is := (look_ok look').1
  dsimp only at ok
  obtain ⟨⟨steps, plays⟩, moves, rfl⟩ : ∃ found : List Kotsubu.Spec.Step × Option Nat,
      (match find (cs.takeWhile (·.type != "IDAT")) "acTL" with
        | some actl => animation l cs actl
        | none => pure ([{ place := ⟨0, 0, h.w, h.h⟩, image := still }], some 1)) = .ok found ∧
      movie = {
        kind := .png
        animated := (find (cs.takeWhile (·.type != "IDAT")) "acTL").isSome
        w := h.w
        h := h.h
        steps := found.1
        plays := found.2
        orientation := ((find cs "eXIf").map orientation).getD 1
        profile := l.profile
        cover := (find (cs.takeWhile (·.type != "IDAT")) "acTL").isSome && (find (cs.takeWhile (·.type != "IDAT")) "fcTL").isNone } := by
    cases acts : find (cs.takeWhile (·.type != "IDAT")) "acTL" with
    | none => rw [acts] at ok; obtain ⟨found, moves, ok⟩ := bind_ok.mp ok; exact ⟨found, moves, (pure_ok.mp ok).symm⟩
    | some actl => rw [acts] at ok; obtain ⟨found, moves, ok⟩ := bind_ok.mp ok; exact ⟨found, moves, (pure_ok.mp ok).symm⟩
  dsimp only at one cover wide high
  have info := info_statement cs h l order image head look' (by omega) (by omega)
  have front : (fun c : Chunk => decide (c.type ≠ "IDAT")) = fun c => c.type != "IDAT" := by funext c; by_cases is : c.type = "IDAT" <;> simp [is]
  -- The picture is that of the image data, and the reader doesn't answer 416.
  have right : l.image h.w h.h (join cs "IDAT") = .ok (.pixels picture) ∧ ∃ i, readInfo cs = .ok i ∧ i.Shows l := by
    cases acts : find (cs.takeWhile (·.type != "IDAT")) "acTL" with
    | none =>
      rw [acts] at moves
      cases moves
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at one
      refine ⟨by rw [made, one], ?_⟩
      cases reads : readInfo cs with
      | ok i => rw [reads] at info; exact ⟨i, rfl, info⟩
      | error e => rw [reads] at info; dsimp only at info; rw [front, acts] at info; exact absurd info.2 (by simp)
    | some actl =>
      rw [acts] at moves cover
      have framed : ∃ c ∈ cs.takeWhile (·.type != "IDAT"), c.type = "fcTL" := by
        simp only [Option.isSome_some, Bool.true_and] at cover
        cases none' : find (cs.takeWhile (·.type != "IDAT")) "fcTL" with
        | none => rw [none'] at cover; cases cover
        | some data =>
          unfold find at none'
          obtain ⟨c, hc, _⟩ := Option.map_eq_some_iff.mp none'
          exact ⟨c, List.mem_of_find?_eq_some hc, by simpa using List.find?_some hc⟩
      obtain ⟨size, one', image'⟩ := one_frame moves one image framed
      rw [is] at image'
      refine ⟨image', ?_⟩
      cases reads : readInfo cs with
      | ok i => rw [reads] at info; exact ⟨i, rfl, info⟩
      | error e =>
        rw [reads] at info; dsimp only at info
        obtain ⟨rfl, _⟩ := info
        exfalso
        cases cs with
        | nil => cases reads
        | cons c cs =>
          rw [readInfo] at reads
          by_cases first : c.type = "IHDR"
          · rw [ite_eq_left first] at reads
            have skip : (c :: cs).takeWhile (·.type != "IDAT") = c :: cs.takeWhile (·.type != "IDAT") := List.takeWhile_cons_of_pos (by simp [first])
            rw [skip] at acts framed
            rw [find_cons, ite_eq_right (by rw [first]; decide)] at acts
            cases begins : Info.begin c.data with
            | error e =>
              rw [begins] at reads
              cases reads
              unfold Info.begin at begins
              dsimp only at begins
              split at begins
              · cases begins
              · split at begins
                · cases begins
                · split at begins
                  · cases begins
                  · split at begins <;> cases begins
            | ok i =>
              rw [begins] at reads
              rcases follow_moves reads with ⟨d, hd, type, wrong⟩ | ⟨_, none', _⟩
              · have once := (in_order order).once "acTL" (by simp)
                have same : d.data = actl := by
                  unfold find at acts
                  obtain ⟨e, he, eq⟩ := Option.map_eq_some_iff.mp acts
                  obtain ⟨x, y, split⟩ := List.append_of_mem (List.mem_of_find?_eq_some he)
                  have type' : e.type = "acTL" := by simpa using List.find?_some he
                  have few : (cs.takeWhile (·.type != "IDAT")).countP (·.type == "acTL") ≤ 1 :=
                    Nat.le_trans (List.Sublist.countP_le (List.takeWhile_sublist _)) (Nat.le_trans (by rw [List.countP_cons]; exact Nat.le_add_right _ _) once)
                  rw [split, List.countP_append, List.countP_cons_of_pos (by simp [type'])] at few
                  have a : x.countP (·.type == "acTL") = 0 := by omega
                  have b : y.countP (·.type == "acTL") = 0 := by omega
                  rw [split] at hd
                  rcases List.mem_append.mp hd with hd | hd
                  · exact absurd type (by simpa using List.countP_eq_zero.mp a d hd)
                  · rcases List.mem_cons.mp hd with rfl | hd
                    · exact eq
                    · exact absurd type (by simpa using List.countP_eq_zero.mp b d hd)
                rw [same] at wrong
                rcases wrong with wrong | wrong
                · exact wrong size
                · exact wrong one'
              · obtain ⟨d, hd, type⟩ := framed
                rcases List.mem_cons.mp hd with rfl | hd
                · rw [first] at type; exact absurd type (by decide)
                · exact none' d hd type
          · rw [ite_eq_right first] at reads; cases reads
  obtain ⟨image', i, reads, shows⟩ := right
  obtain ⟨w', h', _, _⟩ := shows.sides
  rw [is] at w' h'
  exact ⟨cs, l, i, all, order, by rw [w', h']; exact image', ⟨w'.symm, h'.symm⟩, rfl, reads, shows, by rw [is]; exact header_known head⟩

/-- info: 'Kotsubu.Spec.Png.Places.single' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms single

end Kotsubu.Spec.Png.Places
