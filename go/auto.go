package kotsubu

import (
	"regexp"
	"strings"
)

// The module decides between two formats for each picture: either is AVIF or WebP, and simple is the smaller one of JPEG and PNG.
const (
	either Format = "auto"
	simple Format = "simple"
)

// What a picture gets with AutoQuality: nearly all look good with that. It gets what it needs instead, unless it's too small for a guess.
var enough = map[Format]int{WebP: 80, either: 80, JPEG: 75, BaselineJPEG: 75, simple: 75, AVIF: 69}

// likeWebP has qualities of WebP, and those of AVIF and JPEG files that look as good. ../src/engine/pick.mjs says where they come from.
var likeWebP = [][3]int{{1, 1, 1}, {45, 50, 50}, {60, 56, 59}, {70, 60, 64}, {75, 62, 67}, {80, 68, 76}, {85, 76, 82}, {90, 82, 86},
	{94, 88, 89}, {99, 96, 96}, {100, 100, 100}}

// like returns the quality of a format that looks like this one of a WebP file.
func like(format Format, quality int) int {
	column := 0
	switch format {
	case AVIF:
		column = 1
	case JPEG, simple:
		column = 2
	}
	i := 1
	for likeWebP[i][0] < quality {
		i++
	}
	a, b := likeWebP[i-1], likeWebP[i]
	width := b[0] - a[0]
	return a[column] + (2*(b[column]-a[column])*(quality-a[0])+width)/(2*width)
}

var weightless = regexp.MustCompile(`^q\s*=\s*0(\.0*)?$`)

// accepted returns the formats that somebody can show who sends this header. Every browser shows most of them, so these count
// unless the header refuses them. But WebP, AVIF and TIFF have to be in it: browsers without them also send image/* and */*.
func accepted(header string) map[Format]bool {
	shown := map[Format]bool{WebP: header == "", JPEG: true, PNG: true, GIF: true, SVG: true, BMP: true}
	if header == "" {
		return shown
	}
	for entry := range strings.SplitSeq(strings.ToLower(header), ",") {
		parts := strings.Split(entry, ";")
		wanted := true
		for _, part := range parts[1:] {
			wanted = wanted && !weightless.MatchString(strings.TrimSpace(part))
		}
		for format, name := range contentTypes {
			if name == strings.TrimSpace(parts[0]) {
				shown[format] = wanted
			}
		}
	}
	return shown
}

// qualityFor returns the quality of this format that looks like the one of a WebP file, or the one that is enough.
func (s *settings) qualityFor(format Format) int {
	if s.ways&look == 0 {
		return like(format, s.quality)
	}
	if n := enough[format]; n != 0 {
		return n
	}
	return 90
}

// pick replaces the format by the one for a still picture, and says what an animation gets. If AVIF and WebP can be shown, either stays:
// that depends on the picture, so the module decides.
func (s *settings) pick(exactly bool) {
	as := func(format Format) settings {
		p := *s
		p.format, p.quality = format, 100
		if !exactly {
			p.quality = s.qualityFor(format)
		}
		return p
	}
	still, moving := WebP, WebP
	switch {
	case s.shown[WebP] && s.shown[AVIF] && !exactly:
		still = either
	case !s.shown[WebP]:
		switch {
		case s.shown[AVIF] && (!exactly || !s.shown[PNG]):
			still = AVIF
		case s.shown[PNG] && (exactly || !s.shown[JPEG]):
			still = PNG
		case s.shown[PNG]:
			still = simple
		case s.shown[JPEG]:
			still = JPEG
		}
		moving = still
		if s.shown[PNG] {
			moving = PNG
		}
	}
	other, movie := as(moving), as(AVIF)
	*s = as(still)
	s.moving = &other
	// Files of AVIF animations are much smaller, but Safari on older iPhones and Macs doesn't know which pixels are transparent.
	if s.shown[AVIF] && !exactly && moving != AVIF {
		movie.instead = &other
		s.moving = &movie
	}
}

// shows tells whether the result can have this format. Without Accept, all of them are fine.
func (s *settings) shows(format Format) bool { return s.shown == nil || s.shown[format] }
