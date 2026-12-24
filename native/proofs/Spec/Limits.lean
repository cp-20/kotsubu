import Spec.Jobs

/-! # How large images can be

docs/api.md has the same numbers for users. There are two limits for most of them.
Everything up to the lower one *surely* has a result, and nothing above the upper one is
*allowed* to have one. In between, it depends on how much memory a program needs. -/

namespace Kotsubu.Spec

/- ---- Sources ---- -/

/-- Is it of a kind that needs much more memory than other photos? -/
def Photo.rare (p : Photo) : Bool :=
  let first := (p.components.head?.map fun c => (c.across, c.down)).getD (1, 1)
  p.scans > 1 && (p.bits != 8 || p.scans > 128 || p.components.any fun c =>
    c.across > 2 || c.down > 2 || first.1 < c.across || first.2 < c.down)

/-- The lower and the upper limit for the pixels of a source.

    The limits for TIFF, AVIF and HEIC in docs/api.md also depend on how these files are
    made, which isn't defined here. So there is no lower one. -/
def Movie.limits (m : Movie) : Nat × Nat :=
  let moving := m.steps.length > 1
  match m.kind with
  | .jpeg =>
    let rare := m.steps.any fun s => match s.image with | .photo p => p.rare | _ => false
    (if rare then 2097152 else 52428800, 52428800)
  | .png => if moving || m.cover then (2097152, 2097152) else (12000000, 16777216)
  | .webp => if moving then (2097152, 6000000) else (12000000, 12000000)
  | .gif => if moving then (2097152, 12000000) else (12000000, 12000000)
  | .bmp => (4194304, 4194304)
  | .tiff | .avif | .heic => (0, 4194304)
  | .svg => (0, 2097152)

/-- The bytes that a file of any kind can have -/
def mostBytes : Nat := 8 * 2 ^ 20

/-- Can a source have this many pixels, or fewer? -/
def Request.within (r : Request) (source : Movie) (pixels : Nat) : Bool :=
  let frames := source.steps.length
  r.file.size ≤ (if source.kind = .svg then 2 ^ 20 else mostBytes) &&
  source.w ≤ 8192 && source.h ≤ 8192 && source.w * source.h ≤ pixels &&
  (frames = 1 || (frames ≤ 1000 && frames * (source.w * source.h) ≤ 2 ^ 26))

/-- Can every program for this contract read a source of this size? -/
def Request.sure (r : Request) (source : Movie) : Bool := r.within source source.limits.1

/-- May any of them read it? -/
def Request.allowed (r : Request) (source : Movie) : Bool := r.within source source.limits.2

/- ---- Results ---- -/

/-- Can a result have this size? An AVIF file has squares of 64 × 64 pixels. -/
def Job.holds (job : Job) (w h frames : Nat) : Bool :=
  let whole (n : Nat) := (n + 63) / 64 * 64
  1 ≤ w && w ≤ 8192 && 1 ≤ h && h ≤ 8192 &&
  (frames = 1 || (frames ≤ 1000 && frames * (w * h) ≤ 2 ^ 24)) &&
  match job.format with
  | .webp => w * h ≤ if job.quality < 100 then 6000000 else 2400000
  | .avif => whole w * whole h ≤ 1200000
  | _ => w * h ≤ 6000000

/-- The bytes that an animation can have -/
def mostAnimation : Nat := 12 * 2 ^ 20

/-- No frame of an animation needs more bytes than this, however little its pixels
    compress. -/
def Format.most (f : Format) (w h : Nat) : Nat :=
  match f with
  | .webp => 4 * w * h + 128
  | .avif => 8 * w * h + 4096
  | _ => (4 * w + 1) * h * 101 / 100 + 256

/-- Does this source surely have a result? The file of an animation is always small enough
    if there is room for all frames and the color profile. -/
def Job.sure (job : Job) (source : Movie) : Bool :=
  let (w, h) := job.size source
  let frames := source.steps.length
  let profile := (source.profile.map (·.size)).getD 0
  job.toRequest.sure source && job.holds w h frames &&
  (frames = 1 || ((job.format != .avif || (w ≤ 512 && h ≤ 512)) &&
    frames * job.format.most w h + min profile (2 ^ 18) ≤ mostAnimation - 1024))

end Kotsubu.Spec
