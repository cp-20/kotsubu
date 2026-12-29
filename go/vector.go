package kotsubu

import (
	"bytes"
	"regexp"
	"strings"
)

var (
	// Names, styles and texts can depend on what a file looks like.
	fragile = regexp.MustCompile(`(?i) (?:id|style|class|[\w-]*:?href)=|url\s*\(`)
	shapes  = regexp.MustCompile(`^</?(?:svg|path|rect|g|circle|ellipse)[ />]`)
	gaps    = regexp.MustCompile(`>\s+<`)
	unused  = regexp.MustCompile(` xmlns:xlink="http://www.w3.org/1999/xlink"| xml:space="preserve"`)
	painted = regexp.MustCompile(`(?i) (?:fill|stroke)="#[0-9a-f]{6}"`)
	tags    = regexp.MustCompile(`<\w[^<]*`)
	filled  = regexp.MustCompile(`(?i) fill="#[0-9a-f]{3,6}"`)
)

// shorterVector makes a cleaned SVG file shorter if it only consists of shapes. Anything that could depend on names, styles,
// texts or other files stays as it is.
func shorterVector(file []byte) []byte {
	text := bytes.TrimPrefix(file, []byte("\xef\xbb\xbf"))
	if len(file) > 65536 || !onlyShapes(text) {
		return file
	}
	text = gaps.ReplaceAll(text, []byte("><"))
	text = unused.ReplaceAll(text, nil)
	text = painted.ReplaceAllFunc(text, shortColor)
	if short := shareColor(string(text)); len(short) < len(file) {
		return []byte(short)
	}
	return file
}

func onlyShapes(text []byte) bool {
	for i, c := range text {
		if c != '\n' && (c < ' ' || c > '~') || c == '\'' || c == '&' || c == '<' && !shapes.Match(text[i:min(i+10, len(text))]) {
			return false
		}
	}
	return bytes.Count(text, []byte("<svg")) < 2 && !fragile.Match(text)
}

// shortColor writes the color at the end of an attribute with three digits if that is the same.
func shortColor(attribute []byte) []byte {
	at := len(attribute) - 7
	digits := attribute[at : at+6]
	for i := 0; i < 6; i += 2 {
		if !bytes.EqualFold(digits[i:i+1], digits[i+1:i+2]) {
			return attribute
		}
	}
	return append(append([]byte{}, attribute[:at]...), digits[0], digits[2], digits[4], '"')
}

// shareColor gives the most frequent color to the root element if all shapes have one of their own.
func shareColor(text string) string {
	// A value can contain ">", but never "<". Here the tags are adjacent.
	root, body, ok := strings.Cut(text, "><")
	body = "<" + body
	if !ok || strings.Contains(root, " fill=") || strings.Contains(body, "<g") {
		return text
	}
	// What a color saves, without its first use, which moves to the root
	saved := map[string]int{}
	best := ""
	for _, shape := range tags.FindAllString(body, -1) {
		fill := filled.FindString(shape)
		if fill == "" {
			return text
		}
		if _, again := saved[fill]; again {
			saved[fill] += len(fill)
		} else {
			saved[fill] = 0
		}
		if saved[fill] > saved[best] {
			best = fill
		}
	}
	if best == "" {
		return text
	}
	return root + best + ">" + strings.ReplaceAll(body, best, "")
}
