import Spec.Results

/-! # What Kotsubu promises

`Right`, `RightBest` and `RightFacts` are the promises of `convert()`, `optimize()` and
`metadata()`, for every input and all options: a result is right, and an error always has
a reason. They only speak of what these functions get and give back, and of what the
formats say about the files. Results.lean lists all claims for a right result.

For JPEG, PNG, GIF, BMP and WebP files, the functions in Read.lean say what is in them.
`Trusted` says it for other kinds. The promises hold for whatever it says, so they don't
tell whether that is right. -/

namespace Kotsubu.Spec

/- ---- convert() ---- -/

/-- What is wrong before anybody looks at the picture. The first one of these counts. -/
def Job.early (job : Job) (t : Trusted) : Option Code :=
  if !job.valid then some .invalidOptions
  else if !job.writes then some .unsupportedFormat
  else if mostBytes < job.file.size then some .limitExceeded
  else if job.file.size = 0 then some .invalidInput
  else if (t.kind job.file).any job.reads then none
  else some .unsupportedFormat

/-- A right result. It keeps all rules of its format, has the stated size and number of
    frames, and all claims are true for the picture in the source.

    If the source is damaged, a program may show something else, and only the form of the
    result matters. If it's of a kind that Kotsubu doesn't read, no result is right. -/
def Correct (t : Trusted) (job : Job) (r : Result) : Prop :=
  ∃ target, ({ file := r.file } : Request).source t = .ok target ∧
  match job.source t with
  | .ok source => ∃ b, ∀ claim ∈ claims t job source target b r, claim.2 = true
  | .error (.damaged _) => ∀ claim ∈ formClaims t job target r, claim.2 = true
  | .error _ => False

/-- Is this a reason why a picture has no result?

    - It can be too large, or an animation for a format that has none.
    - If the file is damaged, a program may notice something else first. So all codes for
      images are fine.
    - If it's of an unsupported kind, this is the reason. But a program may first see that it's
      too large, or that it looks like an animation, and nothing here knows this about it. -/
def Job.Reason (job : Job) (t : Trusted) (code : Code) : Prop :=
  match code, job.source t with
  | .limitExceeded, .ok source => job.sure source = false
  | .unsupportedConversion, .ok source => job.possible source = false
  | .limitExceeded, .error _ => True
  | .unsupportedConversion, .error _ => job.format.moves = false
  | .unsupportedFormat, .error _ => True
  | .decodeFailed, .error (.damaged _) => True
  | _, _ => False

/-- **The promise of `convert()`** -/
def Right (t : Trusted) (job : Job) (outcome : Except Code Result) : Prop :=
  match job.early t, outcome with
  | some code, outcome => outcome = .error code
  | none, .ok r => Correct t job r
  | none, .error code => job.Reason t code

/-- So every valid file has a right result, if the options are allowed, all sizes are below
    the lower limits, and the entry and the format can do it. -/
theorem always {t job outcome source} (right : Right t job outcome) (fine : job.early t = none)
    (valid : job.source t = .ok source) (small : job.sure source = true) (possible : job.possible source = true) :
    ∃ r, outcome = .ok r ∧ Correct t job r := by
  match outcome, right with
  | .ok r, right => exact ⟨r, rfl, by simpa [Right, fine] using right⟩
  | .error code, reason => cases code <;> simp_all [Right, Job.Reason]

/- ---- optimize() ---- -/

/-- Is this the file of the job, with the name of its kind? -/
def Best.isOriginal (best : Best) (t : Trusted) (job : Job) : Prop :=
  match best with
  | .original file format contentType =>
    file = job.file ∧ ∃ kind, t.kind file = some kind ∧ format = kind.name ∧ contentType = kind.type
  | .encoded _ => False

/-- **The promise of `optimize()`**, except for SVG files. `converted` is how the conversion of
    the same job ended.

    The result is this one if it's smaller than the original, and otherwise the original. The
    original also comes back if there is no result because of its size, or because the format
    can't hold an animation. A program can stop as soon as it knows that the original is smaller.
    So it may miss that the rest of the file is damaged. -/
def RightBest (t : Trusted) (job : Job) (converted : Except Code Result) (best : Except Code Best) : Prop :=
  Right t job converted ∧
  match job.early t, converted, best with
  | some code, _, best => best = .error code
  | none, .ok r, .ok (.encoded s) => s = r ∧ r.file.size < job.file.size
  | none, .ok r, .ok best => best.isOriginal t job ∧ job.file.size ≤ r.file.size
  | none, .ok _, .error _ => False
  | none, .error code, .ok best => best.isOriginal t job ∧
    (code = .limitExceeded ∨ code = .unsupportedConversion ∨ ∃ why, job.source t = .error (.damaged why))
  | none, .error code, .error same => same = code ∧ code ≠ .limitExceeded ∧ code ≠ .unsupportedConversion

/- ---- metadata() ---- -/

/-- Are these the facts about a source? -/
def Facts.describe (facts : Facts) (t : Trusted) (request : Request) (source : Movie) : Prop :=
  facts.format = source.kind.name ∧ facts.contentType = source.kind.type ∧
  (facts.originalWidth, facts.originalHeight) = request.original t source ∧
  (facts.width, facts.height) = request.size source ∧ facts.frames = source.steps.length

/-- **The promise of `metadata()`**, which has the same reasons for errors as a conversion to
    WebP -/
def RightFacts (t : Trusted) (request : Request) (outcome : Except Code Facts) : Prop :=
  let job : Job := { toRequest := request }
  match job.early t, outcome with
  | some code, outcome => outcome = .error code
  | none, .ok facts => facts.byteLength = request.file.size ∧
    match request.source t with
    | .ok source => source.sound = true ∧ request.allowed source = true ∧ facts.describe t request source
    | .error (.damaged _) =>
      -- These facts are only possible ones.
      ∃ kind, t.kind request.file = some kind ∧ kind ≠ .svg ∧
        facts.format = kind.name ∧ facts.contentType = kind.type ∧
        request.within kind facts.originalWidth facts.originalHeight facts.frames (kind.most (facts.frames > 1)) = true ∧
        (facts.width, facts.height) = fitted facts.originalWidth facts.originalHeight request.width request.height
    | .error _ => False
  | none, .error .limitExceeded =>
    match request.source t with
    | .ok source => request.sure source = false
    | .error _ => True
  | none, .error code => job.Reason t code

/-- So every valid file up to the lower limits has its facts. -/
theorem always_known {t request outcome source} (right : RightFacts t request outcome)
    (fine : ({ toRequest := request } : Job).early t = none) (valid : request.source t = .ok source)
    (small : request.sure source = true) :
    ∃ facts, outcome = .ok facts ∧ facts.describe t request source := by
  match outcome, right with
  | .ok facts, right =>
    simp only [RightFacts, fine, valid] at right
    exact ⟨facts, rfl, right.2.2.2⟩
  | .error code, reason => cases code <;> simp_all [RightFacts, Job.Reason, Job.possible, Format.moves]

end Kotsubu.Spec
