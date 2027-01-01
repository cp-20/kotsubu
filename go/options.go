package kotsubu

import (
	"fmt"
	"math"
	"time"
)

// Format is the name of a picture format.
type Format string

const (
	WebP Format = "webp"
	PNG  Format = "png"
	JPEG Format = "jpeg"
	// BaselineJPEG is only for Options. It makes a JPEG file that is not progressive, for old programs and devices.
	// The result has the format JPEG.
	BaselineJPEG Format = "baseline-jpeg"
	// AutoFormat is only for Options. It picks the format that is probably the smallest for this picture at the same look: AVIF or WebP if
	// Options.Accept allows them, and otherwise JPEG or PNG. Animations become AVIF files if they are opaque and that doesn't take
	// too long, see Options.CPUTime, and otherwise WebP files, or without that PNG files.
	AutoFormat Format = "auto"
	// SVG as an output is only for Optimize, and only from another SVG file.
	SVG  Format = "svg"
	GIF  Format = "gif"
	TIFF Format = "tiff"
	BMP  Format = "bmp"
	// This package can write AVIF, but not read it.
	AVIF Format = "avif"
	// HEIC is recognized, but this package can't read or write it.
	HEIC Format = "heic"
)

var contentTypes = map[Format]string{
	WebP: "image/webp", PNG: "image/png", JPEG: "image/jpeg", SVG: "image/svg+xml", GIF: "image/gif",
	TIFF: "image/tiff", BMP: "image/bmp", AVIF: "image/avif", HEIC: "image/heic",
}

// AutoQuality is the default of Options.Quality, like 0. It looks at a still picture first, or at the first frame of an animation, and gives the
// file the quality that this picture needs: WebP from 50 to 88, AVIF from 45 to 80, and JPEG from 60 to 88. If a later frame of an animation needs more, the rest gets that. AVIF animations get at most 73.
const AutoQuality = -1

// Effort weighs time against bytes, for about the same look.
type Effort string

const (
	// Balanced is the default.
	Balanced Effort = "balanced"
	// Fast also makes pictures smaller with a shorter filter, so pixels differ slightly.
	Fast Effort = "fast"
	// Small takes longer, often about twice as long for animations without losses.
	Small Effort = "small"
)

// Colors weighs thin colored lines and edges against time and bytes.
type Colors string

const (
	// AutoColors is the default: it follows from the format and the quality.
	AutoColors   Colors = "auto"
	SimpleColors Colors = "simple"
	FineColors   Colors = "fine"
)

// Lossless says whether a WebP file keeps exactly the same pixels. PNG files always do, so they take Exact, too.
type Lossless string

const (
	// AutoLossless is the default: the smaller kind, and exact pixels at quality 100.
	AutoLossless Lossless = "auto"
	// Exact asks for exactly the same pixels.
	Exact Lossless = "true"
	// Lossy asks for losses. Frames of an animation can still be lossless if that makes them smaller.
	Lossy Lossless = "false"
)

// Fit tells what Width and Height mean.
type Fit string

const (
	// Inside is the default: all of the picture is there, and one side can be shorter than its bound.
	Inside Fit = "inside"
	// Cover cuts off what is too much. A picture with fewer pixels doesn't grow, but still gets this shape.
	Cover Fit = "cover"
)

// Position is a point of a picture, from 0 to 1 for each direction. {0, 0} is the corner at the top left.
type Position struct {
	X, Y float64
}

// Options tell how to convert a picture. The zero value of every field means its default, so nil and &Options{} are the same.
type Options struct {
	// The picture fits inside of Width and Height, from 1 to 8192, and keeps its proportions. 0 means no bound.
	// Only SVG files grow.
	Width, Height int
	// With Cover, the picture fills Width and Height, and what is too much at two sides is cut off. It needs both of them. The default is Inside.
	Fit Fit
	// Position is for Cover, and tells which part stays: as in object-position of CSS, {0.3, 0.5} puts the point at 30 % of the width of the picture at 30 % of the
	// width of the result. So that point is always in it. The default is the middle.
	Position *Position
	// DPR is how many pixels of the screen are in the width of one CSS pixel, from 1 to 4. Width and Height are CSS pixels then, so 360 and a DPR of 2 give
	// up to 720 pixels. With AutoQuality, the picture only has to look good at the size in which it is shown, which takes far fewer bytes. 0 means 1.
	DPR float64
	// Format of the result: WebP, PNG, JPEG, BaselineJPEG, AVIF or AutoFormat. Optimize also takes SVG. The default is AutoFormat with Accept,
	// and WebP without it.
	Format Format
	// Accept is for AutoFormat: the header Accept of a request, which says what the program at the other end can show. WebP only
	// counts if it is in there. Without a header, it counts. The answer then depends on that header, so caches need "Vary: Accept".
	Accept string
	// Quality from 1 to 100, where 90 keeps small details, too. The default is AutoQuality, which finds a quality for each picture.
	// WebP is lossless at 100, and below that if it takes about as few bytes. PNG ignores the quality. With AutoFormat, the result looks
	// about as good as a lossy WebP file with this number.
	Quality  int
	Effort   Effort
	Colors   Colors
	Lossless Lossless
	// CPUTime is how long a conversion should take. The default is 10 ms, or Unlimited with the effort Small. These are milliseconds of the npm package on
	// Cloudflare, which are about the same for this package on a server with an EPYC 9V74. With more time, more pictures become AVIF files with
	// AutoFormat, Optimize repacks larger JPEG files, and some WebP files get smaller. This is a wish, which never makes a conversion fail: how long
	// one takes is only estimated, and the same options always give the same file.
	CPUTime time.Duration
	// Still is for an animation: only its frame number Frame, as a still picture. The first one has the number 0. If there are fewer, it's the last one. The
	// first one is the fastest, because all frames before the one that you want have to be read, too. Still pictures don't change. Optimize doesn't return
	// an animation as it is then.
	Still bool
	Frame int
}

// Unlimited is a value for Options.CPUTime.
const Unlimited time.Duration = math.MaxInt64

const maxSide = 8192

// What the module gets to know about the options
type settings struct {
	width, height, quality int
	format                 Format
	// Only with Cover: where the part of the picture is, see bounds
	place *[2]int
	// DPR if the quality follows from it, and otherwise 0
	dense float64
	// The values of Effort, Colors, Lossless and CPUTime in one number
	ways uint32
	// Take ways that need less memory, but more time.
	careful bool
	// Only this frame of an animation, and whether those before it have to be drawn, too
	still bool
	frame int
	drawn bool
	// Only with AutoFormat: what somebody can show, and what an animation gets
	shown  map[Format]bool
	moving *settings
	// Only for an AVIF file of an animation: what it gets if that isn't the better choice
	instead *settings
}

// bounds puts the place of the part that stays into the numbers for both sides: see native/options.h.
func (s *settings) bounds() (uint64, uint64) {
	if s.place == nil {
		return uint64(s.width), uint64(s.height)
	}
	return uint64(s.width + (s.place[0]+1)<<14), uint64(s.height + (s.place[1]+1)<<14)
}

// look is the bit in ways for a quality that follows from the picture.
const look = 1 << 10

// The time stands above all other bits in ways, in tenths of a ms. 0 is the usual limit of 10 ms. See native/took.h.
const (
	timePlace = 11
	noLimit   = 1<<20 - 1
)

func timeWays(limit time.Duration, effort Effort) uint32 {
	if limit == 0 && effort == Small {
		limit = Unlimited
	}
	if limit == 0 || limit == 10*time.Millisecond {
		return 0
	}
	const tenth = time.Millisecond / 10
	return uint32(min(noLimit, max(1, limit/tenth+(limit%tenth+tenth/2)/tenth))) << timePlace
}

// room tells how many times the usual time there is.
func (s *settings) room() float64 {
	switch n := s.ways >> timePlace; n {
	case 0:
		return 1
	case noLimit:
		return math.Inf(1)
	default:
		return float64(n) / 100
	}
}

// with puts how dense the screen is into the number of a quality: see native/options.h. The result may have fewer pixels than somebody asked for. Without its
// sides, they are 0, and the module knows them.
func (s *settings) with(quality, width, height int) uint64 {
	if s.dense == 0 {
		return uint64(quality)
	}
	share := 0.0
	if s.width > 0 {
		share = float64(width) / float64(s.width)
	}
	if s.height > 0 {
		share = max(share, float64(height)/float64(s.height))
	}
	if share <= 0 || share > 1 {
		share = 1
	}
	return uint64(quality + 128*int(math.Floor(100*s.dense*share+0.5)))
}

// The values of an option in the order of native/options.h, where the first one is the default
var (
	efforts  = []Effort{Balanced, Fast, Small}
	colors   = []Colors{AutoColors, SimpleColors, FineColors}
	lossless = []Lossless{AutoLossless, Exact, Lossy}
)

func position[T ~string](name string, values []T, value T) (uint32, error) {
	if value == "" {
		return 0, nil
	}
	for i, v := range values {
		if v == value {
			return uint32(i), nil
		}
	}
	return 0, invalid("Unknown value for %s: %q. Expected one of %q.", name, value, values)
}

func invalid(message string, values ...any) error {
	return &Error{Code: ErrInvalidOptions, Message: fmt.Sprintf(message, values...)}
}

func (o *Options) settings(op operation) (settings, error) {
	if o == nil {
		o = &Options{}
	}
	s := settings{width: o.Width, height: o.Height, quality: o.Quality, format: o.Format, still: o.Still, frame: o.Frame}
	if op == metadata && *o != (Options{Width: o.Width, Height: o.Height, Fit: o.Fit, Position: o.Position, DPR: o.DPR}) {
		return s, invalid("Metadata only knows the options Width, Height, Fit, Position and DPR.")
	}
	if s.width < 0 || s.width > maxSide || s.height < 0 || s.height > maxSide {
		return s, invalid("Width and Height must be from 1 to %d, or 0 for no bound.", maxSide)
	}
	if s.frame < 0 || s.frame > 0 && !s.still {
		return s, invalid("Frame must be a number from 0, and needs Still.")
	}
	switch o.Fit {
	case "", Inside:
		if o.Position != nil {
			return s, invalid("Position is only for the fit Cover.")
		}
	case Cover:
		if s.width == 0 || s.height == 0 {
			return s, invalid("With the fit Cover, the picture needs a Width and a Height.")
		}
		if s.format == SVG {
			return s, invalid("A drawing stays whole, so the fit Cover needs another format than SVG.")
		}
		p := Position{0.5, 0.5}
		if o.Position != nil {
			p = *o.Position
		}
		if !(p.X >= 0 && p.X <= 1 && p.Y >= 0 && p.Y <= 1) {
			return s, invalid("The numbers of Position must be from 0 to 1.")
		}
		s.place = &[2]int{int(math.Floor(65536*p.X + 0.5)), int(math.Floor(65536*p.Y + 0.5))}
	default:
		return s, invalid("Unknown value for Fit: %q. Expected one of %q.", o.Fit, []Fit{Inside, Cover})
	}
	auto := s.quality == 0 || s.quality == AutoQuality
	if o.DPR != 0 {
		if !(o.DPR >= 1 && o.DPR <= 4) {
			return s, invalid("DPR must be from 1 to 4, or 0 for 1.")
		}
		// No side is longer than maxSide, so the screen counts as less dense then.
		dense, most := 0.0, o.DPR
		// The shape for Cover has to stay, so both sides get as many pixels then.
		if s.place != nil {
			most = min(most, maxSide/float64(s.width), maxSide/float64(s.height))
		}
		for _, side := range []*int{&s.width, &s.height} {
			if *side > 0 {
				all := min(maxSide, int(math.Floor(float64(*side)*most+0.5)))
				dense = max(dense, float64(all)/float64(*side))
				*side = all
			}
		}
		if dense == 0 || dense > o.DPR {
			dense = o.DPR
		}
		if auto && dense > 1 {
			s.dense = dense
		}
	}
	if auto {
		s.quality = 90
	}
	if s.quality < 1 || s.quality > 100 {
		return s, invalid("Quality must be from 1 to 100, 0 for the default, or AutoQuality.")
	}
	if o.Accept != "" && s.format == "" {
		s.format = AutoFormat
	}
	if o.Accept != "" && s.format != AutoFormat {
		return s, invalid("With Accept, the format can only be AutoFormat.")
	}
	switch s.format {
	case "":
		s.format = WebP
	case WebP, PNG, JPEG, BaselineJPEG, AVIF, AutoFormat:
	case SVG:
		if op != optimize {
			return s, invalid("Only Optimize can produce SVG.")
		}
	default:
		return s, invalid("Unsupported output format: %q.", s.format)
	}
	effort, err := position("Effort", efforts, o.Effort)
	if err != nil {
		return s, err
	}
	color, err := position("Colors", colors, o.Colors)
	if err != nil {
		return s, err
	}
	exact, err := position("Lossless", lossless, o.Lossless)
	if err != nil {
		return s, err
	}
	if o.CPUTime < 0 {
		return s, invalid("CPUTime must be above 0, or 0 for the default.")
	}
	s.ways = effort<<4 | color<<6 | exact<<8 | timeWays(o.CPUTime, o.Effort)
	if auto {
		s.ways |= look
		if n := enough[s.format]; n != 0 {
			s.quality = n
		}
	}
	if s.format == AutoFormat {
		s.shown = accepted(o.Accept)
		s.pick(o.Lossless == Exact || o.Lossless != Lossy && o.Quality == 100)
		if o.Lossless == Exact && s.format == JPEG {
			return s, invalid("JPEG files can't have exact pixels, and Accept leaves no other format.")
		}
		return s, nil
	}
	// Exact pixels are a promise, so formats refuse what they can't keep or what makes no sense. Only WebP has all values.
	if exact != 0 && s.format != WebP && !(s.format == PNG && o.Lossless == Exact) {
		return s, invalid("Lossless: %q makes no sense for %s.", o.Lossless, s.format)
	}
	return s, nil
}
