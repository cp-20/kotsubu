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

/-- A right result. It's a valid file with the stated format, size and number of frames, and
    all claims are true for the picture in the source.

    If the source is damaged, a program may show something else, and only the form of the
    result matters. If it's of a kind that Kotsubu doesn't read, no result is right. -/
def Correct (t : Trusted) (job : Job) (r : Result) : Prop :=
  ∃ target, ({ file := r.file } : Request).source t = .ok target ∧
  match job.source t with
  | .ok source => ∃ b, ∀ claim ∈ claims t job source target b r, claim.2 = true
  | .error (.unsupported _) => False
  | .error _ => ∀ claim ∈ formClaims job target r, claim.2 = true

/-- What can be wrong with an image and its box.

    If a file is damaged, a program may notice something else first, so all codes for images
    are fine. If it's of an unsupported kind, this is the reason, or its size. -/
def Request.Reason (r : Request) (t : Trusted) (code : Code) : Prop :=
  match code, r.source t with
  | .invalidInput, _ => r.file.size = 0
  | .invalidOptions, _ => r.valid = false
  | .unsupportedConversion, _ => False
  | .unsupportedFormat, .ok source => r.reads source.kind = false
  | .limitExceeded, .ok source => r.sure source = false
  | .decodeFailed, .ok _ => False
  | .decodeFailed, .error (.unsupported _) => False
  | _, .error _ => True

/-- What else can be wrong with a job. An animation can't become a JPEG file. A damaged file,
    or one with an unsupported kind, can look like an animation. -/
def Job.Reason (job : Job) (t : Trusted) (code : Code) : Prop :=
  job.toRequest.Reason t code ∨
  match code, job.source t with
  | .invalidOptions, _ => job.valid = false
  | .unsupportedFormat, _ => job.writes = false
  | .limitExceeded, .ok source => job.sure source = false
  | .unsupportedConversion, .ok source => job.possible source = false
  | .unsupportedConversion, .error (.unsupported _) => False
  | .unsupportedConversion, .error _ => True
  | _, _ => False

/-- **The promise of `convert()`** -/
def Right (t : Trusted) (job : Job) : Except Code Result → Prop
  | .ok r => job.valid = true ∧ Correct t job r
  | .error code => job.Reason t code

/-- So every valid file has a right result, if the options are allowed, all sizes are below
    the lower limits, and the entry and the format can do it. -/
theorem always {t job outcome source} (right : Right t job outcome) (options : job.valid = true)
    (valid : job.source t = .ok source) (reads : job.reads source.kind = true) (writes : job.writes = true)
    (small : job.sure source = true) (possible : job.possible source = true) (some : job.file.size ≠ 0) :
    ∃ r, outcome = .ok r ∧ Correct t job r := by
  have box : job.toRequest.valid = true := by simp_all [Job.valid]
  have sure : job.toRequest.sure source = true := by simp_all [Job.sure]
  match outcome, right with
  | .ok r, right => exact ⟨r, rfl, right.2⟩
  | .error code, reason => cases code <;> simp_all [Right, Job.Reason, Request.Reason]

/- ---- optimize() ---- -/

/-- Is this the file of the job, with the name of its format? The first bytes of a damaged
    file also tell its format. -/
def Best.isOriginal (best : Best) (t : Trusted) (job : Job) : Prop :=
  match best with
  | .original file format contentType => file = job.file ∧
    match job.source t with
    | .ok source => format = source.kind.name ∧ contentType = source.kind.type
    | .error _ => ∀ kind ∈ signature job.file, format = kind.name ∧ contentType = kind.type
  | .encoded _ => False

/-- **The promise of `optimize()`**, except for SVG files. `converted` is what `convert()`
    gives for the same job.

    The result is this one if it's smaller than the original, and otherwise the original. The
    original also comes back if there is no result because of its size, or because the format
    can't hold an animation. But a file with more than 8 MiB is always an error. -/
def RightBest (t : Trusted) (job : Job) (converted : Except Code Result) (best : Except Code Best) : Prop :=
  Right t job converted ∧
  match converted, best with
  | .ok r, .ok (.encoded s) => s = r ∧ r.file.size < job.file.size
  | .ok r, .ok best => best.isOriginal t job ∧ job.file.size ≤ r.file.size
  | .error code, .ok best => best.isOriginal t job ∧ job.file.size ≤ mostBytes ∧
    (code = .limitExceeded ∨ code = .unsupportedConversion)
  | .error code, .error same => same = code ∧ code ≠ .unsupportedConversion ∧
    (code = .limitExceeded → mostBytes < job.file.size)
  | .ok _, .error _ => False

/- ---- metadata() ---- -/

/-- Are these the facts about a source? An SVG file is drawn in the size of the result, so
    this doesn't say anything about its original size. -/
def Facts.describe (facts : Facts) (request : Request) (source : Movie) : Prop :=
  request.reads source.kind = true ∧ request.allowed source = true ∧
  facts.format = source.kind.name ∧ facts.contentType = source.kind.type ∧
  (source.kind = .svg ∨ (facts.originalWidth, facts.originalHeight) = source.size) ∧
  (facts.width, facts.height) = request.size source ∧ facts.frames = source.steps.length

/-- **The promise of `metadata()`** -/
def RightFacts (t : Trusted) (request : Request) : Except Code Facts → Prop
  | .ok facts =>
    request.valid = true ∧ facts.byteLength = request.file.size ∧ request.file.size ≤ mostBytes ∧
    match request.source t with
    | .ok source => source.sound = true ∧ facts.describe request source
    | .error (.unsupported _) => False
    | .error _ =>
      -- The file is damaged. Its facts are only possible ones.
      (∀ kind ∈ signature request.file, facts.format = kind.name ∧ facts.contentType = kind.type) ∧
      1 ≤ facts.originalWidth ∧ facts.originalWidth ≤ 8192 ∧ 1 ≤ facts.originalHeight ∧ facts.originalHeight ≤ 8192 ∧
      (facts.width, facts.height) = fitted facts.originalWidth facts.originalHeight request.width request.height ∧
      1 ≤ facts.frames ∧ facts.frames ≤ 1000
  | .error code => request.Reason t code

/-- So every valid file up to the lower limits has its facts. -/
theorem always_known {t request outcome source} (right : RightFacts t request outcome) (box : request.valid = true)
    (valid : request.source t = .ok source) (reads : request.reads source.kind = true)
    (small : request.sure source = true) (some : request.file.size ≠ 0) :
    ∃ facts, outcome = .ok facts ∧ facts.describe request source := by
  match outcome, right with
  | .ok facts, right =>
    unfold RightFacts at right
    rw [valid] at right
    exact ⟨facts, rfl, right.2.2.2.2⟩
  | .error code, reason => cases code <;> simp_all [RightFacts, Request.Reason]

end Kotsubu.Spec
