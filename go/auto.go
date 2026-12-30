package kotsubu

import (
	"regexp"
	"strings"
)

// simple is the smaller one of JPEG and PNG for a picture. The module decides that.
const simple Format = "simple"

// What a still picture gets with AutoQuality: nearly all look good with that. A WebP file gets less if it doesn't need as much.
var enough = map[Format]int{WebP: 80, JPEG: 75, BaselineJPEG: 75, simple: 75}

// likeWebP has qualities of WebP, and those of JPEG files that look as good. ../src/engine/pick.mjs says where they come from.
var likeWebP = [][2]int{{1, 1}, {45, 50}, {60, 59}, {70, 64}, {75, 67}, {80, 76}, {85, 82}, {90, 86}, {94, 89}, {99, 96}, {100, 100}}

// like returns the quality of a format that looks like this one of a WebP file.
func like(format Format, quality int) int {
	if format != JPEG && format != simple {
		return quality
	}
	i := 1
	for likeWebP[i][0] < quality {
		i++
	}
	a, b := likeWebP[i-1], likeWebP[i]
	width := b[0] - a[0]
	return a[1] + (2*(b[1]-a[1])*(quality-a[0])+width)/(2*width)
}

var weightless = regexp.MustCompile(`^q\s*=\s*0(\.0*)?$`)

// accepted returns the formats that somebody can show who sends this header. Every browser shows most of them, so these count
// unless the header refuses them. But WebP and TIFF have to be in it: browsers without them also send image/* and */*.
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

// pick replaces AutoFormat by the format for a still picture, and says what an animation gets.
func (s *settings) pick(exactly bool) {
	as := func(format Format) settings {
		p := *s
		p.format = format
		switch {
		case exactly:
			p.quality = 100
		case s.ways&look == 0:
			p.quality = like(format, s.quality)
		case enough[format] != 0:
			p.quality = enough[format]
		default:
			p.quality = 90
		}
		return p
	}
	still, moving := WebP, WebP
	if !s.shown[WebP] {
		switch {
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
	other := as(moving)
	*s = as(still)
	s.moving = &other
}

// shows tells whether the result can have this format. Without AutoFormat, all of them are fine.
func (s *settings) shows(format Format) bool { return s.shown == nil || s.shown[format] }
