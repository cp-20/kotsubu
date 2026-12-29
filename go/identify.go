package kotsubu

import (
	"bytes"
	"encoding/binary"
)

// identify returns the format of a file by its first bytes, or "" for an unknown one.
func identify(file []byte) Format {
	starts := func(signature string) bool { return bytes.HasPrefix(file, []byte(signature)) }
	switch {
	case starts("BM"):
		return BMP
	case jpegStart(file) >= 0:
		return JPEG
	case starts("\x89PNG\r\n\x1a\n"):
		return PNG
	case starts("GIF87a"), starts("GIF89a"):
		return GIF
	case starts("RIFF") && len(file) >= 12 && string(file[8:12]) == "WEBP":
		return WebP
	case starts("II*\x00"), starts("MM\x00*"), starts("II+\x00"), starts("MM\x00+"):
		return TIFF
	}
	if format := brand(file); format != "" {
		return format
	}
	if isSVG(file) {
		return SVG
	}
	return ""
}

// jpegStart returns where a JPEG file starts: at FF D8, with another marker behind it. Every marker can have more bytes FF
// in front of it (T.81, B.1.1.2). It is -1 for other files.
func jpegStart(file []byte) int {
	i := 0
	for i < len(file) && file[i] == 0xff {
		i++
	}
	if i > 0 && bytes.HasPrefix(file[i:], []byte{0xd8, 0xff}) {
		return i - 1
	}
	return -1
}

// AVIF and HEIC files begin with a box that lists their brands: the major one, a version, and all others
// (ISO/IEC 14496-12, 4.2 and 4.3). One of them says how the pictures are compressed.
func brand(file []byte) (format Format) {
	if len(file) < 16 || string(file[4:8]) != "ftyp" {
		return ""
	}
	// The size of a box can also have 64 bits behind its type. 0 means that it's the last one.
	start, size := 8, uint64(binary.BigEndian.Uint32(file))
	switch size {
	case 0:
		size = uint64(len(file))
	case 1:
		start, size = 16, binary.BigEndian.Uint64(file[8:])
	}
	end := int(min(size, uint64(len(file))))
	for i := start; i+4 <= end; i += 4 {
		if i == start+4 {
			continue
		}
		switch string(file[i : i+4]) {
		case "avif", "avis":
			return AVIF
		case "heic", "heix", "hevc", "hevx", "mif1": // An AVIF file can have mif1, too.
			format = HEIC
		}
	}
	return format
}

func isSpace(c byte) bool { return c == ' ' || c == '\n' || c == '\r' || c == '\t' }

// svgName tells whether the name at the start of text is svg, which can have a prefix, and returns what follows it.
func svgName(text []byte) (rest []byte, ok bool) {
	end := bytes.IndexAny(text, " \n\r\t/>[")
	if end < 0 {
		return nil, false
	}
	prefix, ok := bytes.CutSuffix(text[:end], []byte("svg"))
	return text[end:], ok && (len(prefix) == 0 || len(prefix) > 1 && prefix[len(prefix)-1] == ':')
}

// after returns what follows the first end that isn't within the first skip bytes.
func after(text []byte, skip int, end string) []byte {
	text = text[min(skip, len(text)):]
	if i := bytes.Index(text, []byte(end)); i >= 0 {
		return text[i+len(end):]
	}
	return nil
}

// isSVG tells whether svg is the first element. In front of it, there can be declarations, comments and a document type,
// which may define entities. SVG inside of HTML, of a comment or of a processing instruction doesn't count.
func isSVG(text []byte) bool {
	text = bytes.TrimPrefix(text, []byte("\xef\xbb\xbf"))
	// Are we in a document type, and there between the brackets around its definitions?
	inType, definitions := false, false
	for len(text) > 0 {
		c := text[0]
		switch {
		case bytes.HasPrefix(text, []byte("<!--")):
			text = after(text, 4, "-->")
			continue
		case bytes.HasPrefix(text, []byte("<?")):
			text = after(text, 2, "?>")
			continue
		case inType:
			switch c {
			case '"', '\'':
				text = after(text, 1, string(c))
				continue
			case '[', ']':
				definitions = c == '['
			case '>':
				inType = definitions
			}
		case bytes.HasPrefix(text, []byte("<!DOCTYPE")):
			var ok bool
			if text, ok = svgName(bytes.TrimLeft(text[9:], " \n\r\t")); !ok {
				return false
			}
			inType = true
			continue
		case !isSpace(c):
			if c != '<' {
				return false
			}
			_, ok := svgName(text[1:])
			return ok
		}
		text = text[1:]
	}
	return false
}
