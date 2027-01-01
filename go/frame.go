package kotsubu

import "encoding/binary"

// cut is upTo() of ../src/engine/frame.mjs: the option Still takes one frame of an animation, and nobody reads what comes later. The second result tells whether
// this is an animation. If more than its first frame has to be drawn, s.drawn is true then.
func (s *settings) cut(file []byte, kind Format) (part []byte, moves bool) {
	if !s.still {
		return file, false
	}
	first := false
	switch kind {
	case GIF:
		part, first = cutGIF(file, s.frame)
	case WebP:
		part, first = cutWebP(file, s.frame)
	case PNG:
		part, first = cutPNG(file, s.frame)
	}
	if part == nil {
		return file, false
	}
	s.drawn = !first
	return part, true
}

func cutGIF(b []byte, index int) (part []byte, first bool) {
	byteAt := func(i int) int {
		if i < len(b) {
			return int(b[i])
		}
		return 0
	}
	colors := func(i int) int {
		if byteAt(i)&128 == 0 {
			return 0
		}
		return 6 << (byteAt(i) & 7)
	}
	at, count, end := 13+colors(10), 0, 0
	// Another picture has to be there, or this isn't an animation.
	for at < len(b) && (end == 0 || count < 2) {
		kind := b[at]
		if kind == 0x21 {
			at += 2
		} else if kind != 0x2c {
			break
		} else if end > 0 {
			// The next picture after the one that somebody wants
			count++
			break
		} else {
			at += 11 + colors(at+9)
		}
		for byteAt(at) != 0 {
			at += byteAt(at) + 1
		}
		at++
		if kind == 0x2c && at <= len(b) {
			if count++; count > index {
				end = at
			}
		}
	}
	if count < 2 {
		return nil, false
	}
	if end == 0 {
		return b, false
	}
	return append(append(make([]byte, 0, end+1), b[:end]...), 0x3b), index == 0
}

// keep returns the parts of a file that stay. part says how long the one at this place is, and whether it does.
func keep(b []byte, at int, part func(at int) (length uint64, stays bool)) []byte {
	all := append([]byte(nil), b[:at]...)
	for at+8 <= len(b) {
		length, stays := part(at)
		end := int(min(uint64(at)+length, uint64(len(b))))
		if stays {
			all = append(all, b[at:end]...)
		}
		at = end
	}
	return all
}

func cutWebP(b []byte, index int) (part []byte, first bool) {
	count := 0
	part = keep(b, 12, func(at int) (uint64, bool) {
		length := uint64(binary.LittleEndian.Uint32(b[at+4:]))
		stays := string(b[at:at+4]) != "ANMF"
		if !stays {
			stays = count <= index
			count++
		}
		return 8 + length + length%2, stays
	})
	if count < 2 {
		return nil, false
	}
	binary.LittleEndian.PutUint32(part[4:], uint32(len(part)-8))
	return part, index == 0
}

func cutPNG(b []byte, index int) (part []byte, first bool) {
	var moves, data bool
	part = keep(b, 8, func(at int) (uint64, bool) {
		stays := true
		switch string(b[at+4 : at+8]) {
		case "IEND":
			return uint64(len(b)), false
		case "IDAT":
			data = true
		case "acTL":
			if !data {
				moves = at+12 <= len(b) && binary.BigEndian.Uint32(b[at+8:]) > 1
			}
			stays = false
		case "fcTL":
			first, stays = first || !data, false
		case "fdAT":
			stays = false
		}
		return 12 + uint64(binary.BigEndian.Uint32(b[at:])), stays
	})
	if !moves {
		return nil, false
	}
	if index > 0 || !first {
		return b, false
	}
	return append(part, "\x00\x00\x00\x00IEND\xaeB`\x82"...), true
}
