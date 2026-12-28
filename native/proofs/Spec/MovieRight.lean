import Spec.Contract

/-! # An animation is right if everybody keeps their part

The claims of Results.lean are about the whole way from a source to a result. Different parts of the
code are responsible for them, and each one is proven on its own. This file says what each part has to
prove, and `movie_right` that this is enough: then the result is `Correct`.

It's about one conversion that has a result, of a source with two pictures or more, to WebP or PNG. There
is one list of pictures between both files (`b`), and all parts speak about this one. -/

namespace Kotsubu.Spec.MovieRight

/-- All of these are true. -/
def All (claims : Claims) : Prop := ∀ claim ∈ claims, claim.2 = true

/-- The empty screen in front of the first step -/
def blank (r : Result) : Reduced := .pixels (.make r.w r.h fun _ _ => default)

/-- The pictures for which the screens stand -/
def shown (b : Between) : List Reduced := if b.shown.isEmpty then b.reduced else b.shown

/-- The milliseconds of each step, before a format rounds them -/
def millis (source : Movie) : List Nat :=
  (source.ends.zip (0 :: source.ends)).map fun (stop, start) => min mostTime (stop - start)

/-- What is known before the first frame: `dimensions()`, the sums of all pixels, and the options -/
structure Checked (job : Job) (source : Movie) : Prop where
  allowed : job.allowed source = true
  together : job.together source = true
  holds : job.holds (job.size source).1 (job.size source).2 source.steps.length = true
  box : job.width.all ((job.size source).1 ≤ ·) = true ∧ job.height.all ((job.size source).2 ≤ ·) = true

/-- What the result says about itself. The names come from JavaScript. -/
structure Told (job : Job) (source : Movie) (r : Result) : Prop where
  size : (r.w, r.h) = job.size source
  frames : r.frames = source.steps.length
  format : r.format = job.format.kind.name
  type : r.contentType = job.format.kind.type

/-- What the readers and the callers of the movie have made. `ms`, `plays` and `profile` are what they hand over. -/
structure Handed (t : Trusted) (job : Job) (source : Movie) (b : Between) (r : Result) (ms : List Nat) (plays : Option Nat)
    (profile : Option File) : Prop where
  sound : source.sound = true
  kind : t.kind job.file = some source.kind
  parts : b.parts = []
  reduced : All (reductionClaims job source r.w r.h b)
  times : ms = millis source
  plays : plays = source.plays
  profile : profile = job.profile source

/-- What the screens show of a lossy WebP file. In all others, they show the reduced pictures. -/
def Showed (job : Job) (b : Between) (r : Result) : Prop :=
  b.shown = [] ∨ (job.format = .webp ∧ job.lossy = true ∧ All (shownClaims (slackOf job.quality) b.reduced b.shown (blank r)))

/-- What the writer has made: a file whose steps bring each screen in front of a viewer -/
structure Wrote (t : Trusted) (job : Job) (target : Movie) (b : Between) (r : Result) (ms : List Nat) (plays : Option Nat)
    (profile : Option File) : Prop where
  strict : job.format.strict t r.file = true
  small : r.file.size ≤ mostAnimation
  sound : target.sound = true
  fits : job.format.fits job.quality target = true
  size : target.w = r.w ∧ target.h = r.h
  moves : target.animated = true ∧ target.cover = false ∧ target.orientation = 1
  keeps : ∀ s ∈ target.steps, s.after = .keep
  times : target.steps.map (·.time) = ms.map fun n => (job.format.time n : Rat)
  plays : target.plays = plays.map (min (job.format.mostPlays (ms.map job.format.time).sum))
  profile : target.profile = profile
  quality : ∀ s ∈ target.steps, All (s.image.claims job true)
  colors : alike ((target.steps.zip (shown b)).flatMap fun (s, now) => s.paints now) = true
  steps : All (stepClaims t job true target.steps (shown b) b.targets (blank r))

/- ---- The numbers of steps and their times ---- -/

theorem go_length : ∀ (values : List Rat) (sum : Rat), (sums.go sum values).length = values.length
  | [], _ => rfl
  | _ :: more, sum => by simp only [sums.go, List.length_cons, go_length more]

theorem millis_length (source : Movie) : (millis source).length = source.steps.length := by
  have : source.ends.length = source.steps.length := by simp only [Movie.ends, List.length_map, sums, go_length]
  simp only [millis, List.length_map, List.length_zip, List.length_cons, this]
  omega

theorem millis_most (source : Movie) : ∀ n ∈ millis source, n ≤ mostTime := by
  intro n mem
  simp only [millis, List.mem_map] at mem
  obtain ⟨_, _, rfl⟩ := mem
  exact Nat.min_le_left ..

theorem png_time (n : Nat) : Format.time .png n =
    if n ≤ 65535 then n else if n ≤ 655350 then (n + 5) / 10 * 10 else if n ≤ 6553500 then (n + 50) / 100 * 100 else (n + 500) / 1000 * 1000 := by
  by_cases h1 : n ≤ 65535
  · simp [Format.time, List.find?, h1]
  · by_cases h2 : n ≤ 655350
    · simp [Format.time, List.find?, h1, h2]
    · by_cases h3 : n ≤ 6553500
      · simp [Format.time, List.find?, h1, h2, h3]
      · simp [Format.time, List.find?, h1, h2, h3]

/-- The time that a file has for such a picture is one that it has for itself. -/
theorem time_again {f : Format} (kind : f = .webp ∨ f = .png) {n : Nat} (less : n ≤ mostTime) :
    f.time n ≤ mostTime ∧ f.time (f.time n) = f.time n := by
  rcases kind with rfl | rfl
  · exact ⟨less, rfl⟩
  · simp only [mostTime] at *
    simp only [png_time]
    constructor
    · (repeat' split) <;> omega
    · (repeat' split) <;> omega

theorem floor_nat (n : Nat) : ((n : Rat).floor).toNat = n := by
  rw [show (n : Rat) = ((n : Int) : Rat) from rfl, Rat.floor_intCast, Int.toNat_natCast]

/- ---- All claims ---- -/

section
variable {t : Trusted} {job : Job} {source target : Movie} {b : Between} {r : Result} {ms : List Nat} {plays : Option Nat} {profile : Option File}

theorem steps_length (handed : Handed t job source b r ms plays profile) (wrote : Wrote t job target b r ms plays profile) :
    target.steps.length = source.steps.length := by
  have := congrArg List.length wrote.times
  simpa only [List.length_map, handed.times, millis_length] using this

/-- The whole milliseconds of the steps in the file -/
theorem whole_times (wrote : Wrote t job target b r ms plays profile) : target.steps.map (·.time.floor.toNat) = ms.map job.format.time := by
  have := congrArg (List.map fun x : Rat => x.floor.toNat) wrote.times
  simpa only [List.map_map, Function.comp_def, floor_nat] using this

theorem source_moves (many : 2 ≤ source.steps.length) (checked : Checked job source) : source.kind.moves = true := by
  have := checked.allowed
  simp only [Request.allowed, Request.within, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
  rcases this.2 with one | more
  · omega
  · exact more.1.1.1

theorem form_right (kind : job.format = .webp ∨ job.format = .png) (many : 2 ≤ source.steps.length) (checked : Checked job source)
    (told : Told job source r) (handed : Handed t job source b r ms plays profile) (wrote : Wrote t job target b r ms plays profile) :
    All (formClaims t job target r) := by
  have moving : decide (r.frames > 1) = true := by rw [told.frames]; exact decide_eq_true (by omega)
  have w : r.w = (job.size source).1 := congrArg Prod.fst told.size
  have h : r.h = (job.size source).2 := congrArg Prod.snd told.size
  have same : target.kind = job.format.kind := by
    have := wrote.fits
    unfold Format.fits at this
    rw [Bool.and_eq_true] at this
    exact of_decide_eq_true this.1
  have number := steps_length handed wrote
  have whole := whole_times wrote
  intro claim mem
  simp only [formClaims, moving, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at mem
  rcases mem with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨s, inside, mem⟩
  · exact wrote.strict
  · exact wrote.sound
  · simp only [wrote.fits, told.format, told.type, same, decide_true, Bool.and_self]
  · simp only [wrote.size.1, wrote.size.2, number, told.frames, decide_true, Bool.and_self]
  · simp only [w, h, checked.box.1, checked.box.2, Bool.and_self]
  · simp only [w, h, told.frames, checked.holds, wrote.small, decide_true, Bool.or_true, Bool.and_self]
  · simp only [wrote.moves.2.2, decide_true]
  · simp only [wrote.moves.1, wrote.moves.2.1, show (r.frames > 1) = True from eq_true (of_decide_eq_true moving), Bool.not_false, Bool.and_true, decide_true]
  · simp only [Bool.true_or]
  · simp only [List.all_eq_true, decide_eq_true_eq]
    exact wrote.keeps
  · simp only [handed.kind, Option.any_some, source_moves many checked, Bool.or_true]
  · simp only [Bool.not_true, Bool.false_or, List.all_eq_true]
    rintro ⟨s, n⟩ mem
    obtain ⟨i, less, eq⟩ := List.mem_iff_getElem.mp mem
    have small : i < ms.length := by
      have := congrArg List.length wrote.times
      simp only [List.length_map, List.length_zip] at this less
      omega
    have time : (target.steps[i]'(by simp only [List.length_zip, List.length_map] at less; omega)).time = (job.format.time ms[i] : Rat) := by
      have := congrArg (fun l => l[i]?) wrote.times
      simp only [List.getElem?_map] at this
      rw [List.getElem?_eq_getElem (by simp only [List.length_zip, List.length_map] at less; omega), List.getElem?_eq_getElem small] at this
      simpa using this
    rw [List.getElem_zip, List.getElem_map, Prod.mk.injEq] at eq
    obtain ⟨rfl, rfl⟩ := eq
    have most : ms[i] ≤ mostTime := millis_most source _ (handed.times ▸ List.getElem_mem small)
    have again := time_again kind most
    simp only [time, floor_nat, again.1, again.2, decide_true, Bool.and_self]
  · simp only [Bool.not_true, Bool.false_or, whole, wrote.plays]
    cases plays with
    | none => rfl
    | some n => simp only [Option.map_some, Option.all_some, decide_eq_true_eq]; exact Nat.min_le_left ..
  · -- Such a file has no photos.
    rw [Bool.or_eq_true]
    refine .inr (List.all_eq_true.mpr fun s inside => ?_)
    have fits := wrote.fits
    unfold Format.fits at fits
    rw [Bool.and_eq_true] at fits
    have := List.all_eq_true.mp fits.2 s inside
    split
    · rename_i photo
      rcases kind with k | k <;> simp [k, photo] at this
    · rfl
  · rw [wrote.profile, handed.profile]
    unfold Job.profile
    have more : decide (source.steps.length > 1) = true := decide_eq_true (by omega)
    rw [more]
    cases can : carries source.kind job.format true with
    | false => simp only [Bool.false_eq_true, ite_false, Option.isNone_none, Bool.true_or]
    | true => simp only [handed.kind, Option.any_some, can, Bool.or_true]
  · exact wrote.quality s inside claim mem

theorem file_right (many : 2 ≤ source.steps.length) (checked : Checked job source) (told : Told job source r)
    (handed : Handed t job source b r ms plays profile) (wrote : Wrote t job target b r ms plays profile) : All (fileClaims job source target r) := by
  have times : job.format.times source = ms.map job.format.time := by
    rw [handed.times]
    simp only [Format.times, millis, List.map_map, Function.comp_def]
  have moving : decide (source.steps.length > 1) = true := decide_eq_true (by omega)
  intro claim mem
  simp only [fileClaims, moving, times, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact handed.sound
  · exact checked.allowed
  · simp only [told.size, decide_true]
  · simp only [checked.together, Bool.or_true]
  · simp only [told.frames, decide_true]
  · simp only [Bool.not_true, Bool.false_or, wrote.times, List.map_map, Function.comp_def, decide_true]
  · simp only [Bool.not_true, Bool.false_or, wrote.plays, handed.plays, decide_true]
  · simp only [wrote.profile, handed.profile, decide_true]

/-- **An animation is right** if its size was checked, and if the callers, the screens and the writer have kept their part, all
    for the same pictures. -/
theorem movie_right (kind : job.format = .webp ∨ job.format = .png) (read : job.source t = .ok source) (many : 2 ≤ source.steps.length)
    (written : ({ file := r.file } : Request).source t = .ok target) (checked : Checked job source) (told : Told job source r)
    (handed : Handed t job source b r ms plays profile) (showed : Showed job b r) (wrote : Wrote t job target b r ms plays profile) :
    Correct t job r := by
  refine ⟨target, written, ?_⟩
  rw [read]
  refine ⟨b, ?_⟩
  intro claim mem
  simp only [claims, List.mem_append] at mem
  rcases mem with (((((form | file) | photo) | reduce) | left) | colors) | steps
  · exact form_right kind many checked told handed wrote claim form
  · exact file_right many checked told handed wrote claim file
  · split at photo
    · rename_i eq
      rw [eq] at many
      simp at many
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at photo
      subst photo
      simp only [handed.parts, List.isEmpty_nil]
  · exact handed.reduced claim reduce
  · rcases showed with none' | ⟨webp, lossy, right⟩
    · rw [none'] at left
      simp at left
    · split at left
      · simp at left
      · rcases List.mem_cons.mp left with rfl | more
        · simp only [wrote.moves.1, webp, lossy, decide_true, Bool.and_self]
        · exact right claim more
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at colors
    subst colors
    exact wrote.colors
  · rw [wrote.moves.1] at steps
    simp only [Bool.true_or] at steps
    exact wrote.steps claim steps
end

end Kotsubu.Spec.MovieRight
