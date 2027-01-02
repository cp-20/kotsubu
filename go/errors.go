package kotsubu

// ErrorCode says what kind of problem stopped a conversion. The codes are errors themselves, so that errors.Is finds them:
//
//	if errors.Is(err, kotsubu.ErrUnsupportedFormat) {
//		http.Error(w, "Please send another kind of picture", http.StatusUnsupportedMediaType)
//	}
type ErrorCode string

// These are all codes. They have the same values as in the JavaScript package.
const (
	// ErrInvalidInput means that there is no picture at all: the input is empty.
	ErrInvalidInput ErrorCode = "INVALID_INPUT"
	// ErrInvalidOptions means that an option has a value which doesn't exist, or which makes no sense for this format.
	ErrInvalidOptions ErrorCode = "INVALID_OPTIONS"
	// ErrLimitExceeded means that the file has more than MaxInputBytes, or that the picture is too large.
	ErrLimitExceeded ErrorCode = "LIMIT_EXCEEDED"
	// ErrUnsupportedFormat means that this is no picture, or one of a kind that this package can't read or write.
	ErrUnsupportedFormat ErrorCode = "UNSUPPORTED_FORMAT"
	// ErrUnsupportedConversion means that this format can't hold the result, for example an animation as a JPEG file.
	ErrUnsupportedConversion ErrorCode = "UNSUPPORTED_CONVERSION"
	// ErrDecodeFailed means that the file is damaged.
	ErrDecodeFailed ErrorCode = "DECODE_FAILED"
	// ErrCodec means that something went wrong inside of this package.
	ErrCodec ErrorCode = "CODEC_ERROR"
)

func (c ErrorCode) Error() string { return string(c) }

// Error is the type of all errors that a file or its options can cause. Besides these, there are ErrClosed and the errors of a context,
// which come back as they are.
type Error struct {
	Code    ErrorCode
	Message string
	// Cause is the error of the runtime behind an ErrCodec, if there is one.
	Cause error
}

func (e *Error) Error() string {
	if e.Cause != nil {
		return "kotsubu: " + e.Message + " " + e.Cause.Error()
	}
	return "kotsubu: " + e.Message
}

// Is makes errors.Is(err, ErrDecodeFailed) work.
func (e *Error) Is(target error) bool { return target == e.Code }

func (e *Error) Unwrap() error { return e.Cause }

// What the module returns instead of a picture
const (
	statusOptions    = 400
	statusConversion = 409
	statusLimit      = 413
	statusFormat     = 415
	statusDecode     = 422
	statusCodec      = 500
	statusSuccess    = 0
	// An SVG file with text in HTML. The module has the number for a format, and says this in another place.
	statusHTML = 1
)

func statusError(status uint32, cause error) error {
	switch status {
	case statusOptions:
		return &Error{ErrInvalidOptions, "The codec rejected the requested options.", cause}
	case statusConversion:
		return &Error{ErrUnsupportedConversion, "This output cannot preserve the animation. Try WebP.", cause}
	case statusLimit:
		return &Error{ErrLimitExceeded, "The image exceeds a codec limit. Try a smaller input or output size.", cause}
	case statusFormat:
		return &Error{ErrUnsupportedFormat, "No supported representation of this image is available.", cause}
	case statusHTML:
		return &Error{ErrUnsupportedFormat, "Kotsubu can't draw the HTML text in this SVG file (foreignObject). Save it with plain SVG text instead. For Mermaid, that is the option htmlLabels: false.", cause}
	case statusDecode:
		return &Error{ErrDecodeFailed, "The decoder could not read this image.", cause}
	}
	return &Error{ErrCodec, "The image codec failed.", cause}
}
