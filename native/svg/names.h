/* The elements and attributes that are kept when an SVG file is cleaned. All
 * others are left out: scripts, their events, content of other languages, and
 * what no browser draws. Both lists are in alphabetical order. */
#pragma once

/* What a value can hold, besides plain words and numbers */
enum {
	STYLE = 1,      /* the syntax of style sheets */
	LINK = 2,       /* a URL */
	TARGET = 4,     /* the name of an attribute */
	PROPERTY = 8,   /* Style sheets can set it too. */
	SHEET = 16,     /* As an attribute, it has no effect. */
};

#define ELEMENTS(X) \
	X(A, "a") X(ANIMATE, "animate") X(ANIMATE_MOTION, "animateMotion") X(ANIMATE_TRANSFORM, "animateTransform") \
	X(CIRCLE, "circle") X(CLIP_PATH, "clipPath") X(DEFS, "defs") X(DESC, "desc") X(ELLIPSE, "ellipse") X(FE_BLEND, "feBlend") \
	X(FE_COLOR_MATRIX, "feColorMatrix") X(FE_COMPONENT_TRANSFER, "feComponentTransfer") X(FE_COMPOSITE, "feComposite") \
	X(FE_CONVOLVE_MATRIX, "feConvolveMatrix") X(FE_DIFFUSE_LIGHTING, "feDiffuseLighting") \
	X(FE_DISPLACEMENT_MAP, "feDisplacementMap") X(FE_DISTANT_LIGHT, "feDistantLight") X(FE_DROP_SHADOW, "feDropShadow") \
	X(FE_FLOOD, "feFlood") X(FE_FUNC_A, "feFuncA") X(FE_FUNC_B, "feFuncB") X(FE_FUNC_G, "feFuncG") X(FE_FUNC_R, "feFuncR") \
	X(FE_GAUSSIAN_BLUR, "feGaussianBlur") X(FE_IMAGE, "feImage") X(FE_MERGE, "feMerge") X(FE_MERGE_NODE, "feMergeNode") \
	X(FE_MORPHOLOGY, "feMorphology") X(FE_OFFSET, "feOffset") X(FE_POINT_LIGHT, "fePointLight") \
	X(FE_SPECULAR_LIGHTING, "feSpecularLighting") X(FE_SPOT_LIGHT, "feSpotLight") X(FE_TILE, "feTile") \
	X(FE_TURBULENCE, "feTurbulence") X(FILTER, "filter") X(G, "g") X(IMAGE, "image") X(LINE, "line") \
	X(LINEAR_GRADIENT, "linearGradient") X(MARKER, "marker") X(MASK, "mask") X(MPATH, "mpath") X(PATH, "path") \
	X(PATTERN, "pattern") X(POLYGON, "polygon") X(POLYLINE, "polyline") X(RADIAL_GRADIENT, "radialGradient") X(RECT, "rect") \
	X(SET, "set") X(STOP, "stop") X(STYLE, "style") X(SVG, "svg") X(SWITCH, "switch") X(SYMBOL, "symbol") X(TEXT, "text") \
	X(TEXT_PATH, "textPath") X(TITLE, "title") X(TSPAN, "tspan") X(USE, "use")

#define ATTRIBUTES(X) \
	X(ACCUMULATE, "accumulate", 0) X(ADDITIVE, "additive", 0) X(ALIGNMENT_BASELINE, "alignment-baseline", PROPERTY) \
	X(AMPLITUDE, "amplitude", 0) X(ATTRIBUTE_NAME, "attributeName", TARGET) X(ATTRIBUTE_TYPE, "attributeType", 0) \
	X(AZIMUTH, "azimuth", 0) X(BACKGROUND_COLOR, "background-color", PROPERTY) X(BASE_FREQUENCY, "baseFrequency", 0) \
	X(BASELINE_SHIFT, "baseline-shift", PROPERTY) X(BEGIN, "begin", 0) X(BIAS, "bias", 0) X(BY, "by", STYLE) \
	X(CALC_MODE, "calcMode", 0) X(CLASS, "class", 0) X(CLIP, "clip", PROPERTY) X(CLIP_PATH, "clip-path", STYLE | PROPERTY) \
	X(CLIP_RULE, "clip-rule", PROPERTY) X(CLIP_PATH_UNITS, "clipPathUnits", 0) X(COLOR, "color", PROPERTY) \
	X(COLOR_INTERPOLATION, "color-interpolation", PROPERTY) \
	X(COLOR_INTERPOLATION_FILTERS, "color-interpolation-filters", PROPERTY) X(CX, "cx", 0) X(CY, "cy", 0) X(D, "d", 0) \
	X(DIFFUSE_CONSTANT, "diffuseConstant", 0) X(DIRECTION, "direction", PROPERTY) X(DISPLAY, "display", PROPERTY) \
	X(DIVISOR, "divisor", 0) X(DOMINANT_BASELINE, "dominant-baseline", PROPERTY) X(DUR, "dur", 0) X(DX, "dx", 0) X(DY, "dy", 0) \
	X(EDGE_MODE, "edgeMode", 0) X(ELEVATION, "elevation", 0) X(END, "end", 0) X(EXPONENT, "exponent", 0) \
	X(FILL, "fill", STYLE | PROPERTY) X(FILL_OPACITY, "fill-opacity", PROPERTY) X(FILL_RULE, "fill-rule", PROPERTY) \
	X(FILTER, "filter", STYLE | PROPERTY) X(FILTER_UNITS, "filterUnits", 0) X(FLOOD_COLOR, "flood-color", PROPERTY) \
	X(FLOOD_OPACITY, "flood-opacity", PROPERTY) X(FONT, "font", PROPERTY) X(FONT_FAMILY, "font-family", PROPERTY) \
	X(FONT_FEATURE_SETTINGS, "font-feature-settings", 0) X(FONT_KERNING, "font-kerning", PROPERTY | SHEET) \
	X(FONT_OPTICAL_SIZING, "font-optical-sizing", PROPERTY) X(FONT_SIZE, "font-size", PROPERTY) \
	X(FONT_SIZE_ADJUST, "font-size-adjust", PROPERTY) X(FONT_STRETCH, "font-stretch", PROPERTY) \
	X(FONT_STYLE, "font-style", PROPERTY) X(FONT_VARIANT, "font-variant", PROPERTY) \
	X(FONT_VARIATION_SETTINGS, "font-variation-settings", PROPERTY) X(FONT_WEIGHT, "font-weight", PROPERTY) X(FR, "fr", 0) \
	X(FROM, "from", STYLE) X(FX, "fx", 0) X(FY, "fy", 0) X(GLYPH_ORIENTATION_VERTICAL, "glyph-orientation-vertical", PROPERTY) \
	X(GRADIENT_TRANSFORM, "gradientTransform", 0) X(GRADIENT_UNITS, "gradientUnits", 0) X(HEIGHT, "height", 0) \
	X(HREF, "href", LINK) X(ID, "id", 0) X(IMAGE_RENDERING, "image-rendering", PROPERTY) X(IN, "in", 0) X(IN2, "in2", 0) \
	X(INTERCEPT, "intercept", 0) X(ISOLATION, "isolation", PROPERTY | SHEET) X(K1, "k1", 0) X(K2, "k2", 0) X(K3, "k3", 0) \
	X(K4, "k4", 0) X(KERNEL_MATRIX, "kernelMatrix", 0) X(KERNING, "kerning", PROPERTY) X(KEY_POINTS, "keyPoints", 0) \
	X(KEY_SPLINES, "keySplines", 0) X(KEY_TIMES, "keyTimes", 0) X(LANG, "lang", 0) X(LENGTH_ADJUST, "lengthAdjust", 0) \
	X(LETTER_SPACING, "letter-spacing", PROPERTY) X(LIGHTING_COLOR, "lighting-color", PROPERTY) \
	X(LIMITING_CONE_ANGLE, "limitingConeAngle", 0) X(LINE_HEIGHT, "line-height", 0) X(MARKER, "marker", STYLE | PROPERTY) \
	X(MARKER_END, "marker-end", STYLE | PROPERTY) X(MARKER_MID, "marker-mid", STYLE | PROPERTY) \
	X(MARKER_START, "marker-start", STYLE | PROPERTY) X(MARKER_HEIGHT, "markerHeight", 0) X(MARKER_UNITS, "markerUnits", 0) \
	X(MARKER_WIDTH, "markerWidth", 0) X(MASK, "mask", STYLE | PROPERTY) X(MASK_CLIP, "mask-clip", 0) \
	X(MASK_COMPOSITE, "mask-composite", 0) X(MASK_IMAGE, "mask-image", STYLE) X(MASK_MODE, "mask-mode", 0) \
	X(MASK_ORIGIN, "mask-origin", 0) X(MASK_POSITION, "mask-position", 0) X(MASK_REPEAT, "mask-repeat", 0) \
	X(MASK_SIZE, "mask-size", 0) X(MASK_TYPE, "mask-type", PROPERTY) X(MASK_CONTENT_UNITS, "maskContentUnits", 0) \
	X(MASK_UNITS, "maskUnits", 0) X(MAX, "max", 0) X(MEDIA, "media", 0) X(METHOD, "method", 0) X(MIN, "min", 0) \
	X(MIX_BLEND_MODE, "mix-blend-mode", PROPERTY | SHEET) X(MODE, "mode", 0) X(NUM_OCTAVES, "numOctaves", 0) \
	X(OFFSET, "offset", 0) X(OPACITY, "opacity", PROPERTY) X(OPERATOR, "operator", 0) X(ORDER, "order", 0) X(ORIENT, "orient", 0) \
	X(OVERFLOW, "overflow", PROPERTY) X(PAINT_ORDER, "paint-order", PROPERTY) X(PATH, "path", 0) X(PATH_LENGTH, "pathLength", 0) \
	X(PATTERN_CONTENT_UNITS, "patternContentUnits", 0) X(PATTERN_TRANSFORM, "patternTransform", 0) \
	X(PATTERN_UNITS, "patternUnits", 0) X(POINTS, "points", 0) X(POINTS_AT_X, "pointsAtX", 0) X(POINTS_AT_Y, "pointsAtY", 0) \
	X(POINTS_AT_Z, "pointsAtZ", 0) X(PRESERVE_ALPHA, "preserveAlpha", 0) X(PRESERVE_ASPECT_RATIO, "preserveAspectRatio", 0) \
	X(PRIMITIVE_UNITS, "primitiveUnits", 0) X(R, "r", 0) X(RADIUS, "radius", 0) X(REF_X, "refX", 0) X(REF_Y, "refY", 0) \
	X(REPEAT_COUNT, "repeatCount", 0) X(REPEAT_DUR, "repeatDur", 0) X(REQUIRED_EXTENSIONS, "requiredExtensions", 0) \
	X(REQUIRED_FEATURES, "requiredFeatures", 0) X(RESTART, "restart", 0) X(RESULT, "result", 0) X(ROLE, "role", 0) \
	X(ROTATE, "rotate", 0) X(RX, "rx", 0) X(RY, "ry", 0) X(SCALE, "scale", 0) X(SEED, "seed", 0) \
	X(SHAPE_RENDERING, "shape-rendering", PROPERTY) X(SIDE, "side", 0) X(SLOPE, "slope", 0) X(SPACING, "spacing", 0) \
	X(SPECULAR_CONSTANT, "specularConstant", 0) X(SPECULAR_EXPONENT, "specularExponent", 0) X(SPREAD_METHOD, "spreadMethod", 0) \
	X(START_OFFSET, "startOffset", 0) X(STD_DEVIATION, "stdDeviation", 0) X(STITCH_TILES, "stitchTiles", 0) \
	X(STOP_COLOR, "stop-color", PROPERTY) X(STOP_OPACITY, "stop-opacity", PROPERTY) X(STROKE, "stroke", STYLE | PROPERTY) \
	X(STROKE_DASHARRAY, "stroke-dasharray", PROPERTY) X(STROKE_DASHOFFSET, "stroke-dashoffset", PROPERTY) \
	X(STROKE_LINECAP, "stroke-linecap", PROPERTY) X(STROKE_LINEJOIN, "stroke-linejoin", PROPERTY) \
	X(STROKE_MITERLIMIT, "stroke-miterlimit", PROPERTY) X(STROKE_OPACITY, "stroke-opacity", PROPERTY) \
	X(STROKE_WIDTH, "stroke-width", PROPERTY) X(STYLE, "style", STYLE) X(SURFACE_SCALE, "surfaceScale", 0) \
	X(SYSTEM_LANGUAGE, "systemLanguage", 0) X(TABLE_VALUES, "tableValues", 0) X(TARGET_X, "targetX", 0) X(TARGET_Y, "targetY", 0) \
	X(TEXT_ALIGN, "text-align", 0) X(TEXT_ANCHOR, "text-anchor", PROPERTY) X(TEXT_DECORATION, "text-decoration", PROPERTY) \
	X(TEXT_DECORATION_COLOR, "text-decoration-color", 0) X(TEXT_DECORATION_LINE, "text-decoration-line", 0) \
	X(TEXT_DECORATION_STYLE, "text-decoration-style", 0) X(TEXT_INDENT, "text-indent", 0) \
	X(TEXT_ORIENTATION, "text-orientation", 0) X(TEXT_RENDERING, "text-rendering", PROPERTY) X(TEXT_LENGTH, "textLength", 0) \
	X(TO, "to", STYLE) X(TRANSFORM, "transform", PROPERTY) X(TRANSFORM_BOX, "transform-box", 0) \
	X(TRANSFORM_ORIGIN, "transform-origin", PROPERTY) X(TYPE, "type", 0) X(UNICODE_BIDI, "unicode-bidi", PROPERTY) \
	X(VALUES, "values", STYLE) X(VECTOR_EFFECT, "vector-effect", PROPERTY) X(VIEW_BOX, "viewBox", 0) \
	X(VISIBILITY, "visibility", PROPERTY) X(WHITE_SPACE, "white-space", PROPERTY) X(WIDTH, "width", 0) \
	X(WORD_SPACING, "word-spacing", PROPERTY) X(WRITING_MODE, "writing-mode", PROPERTY) X(X, "x", 0) X(X1, "x1", 0) \
	X(X2, "x2", 0) X(X_CHANNEL_SELECTOR, "xChannelSelector", 0) X(XML_LANG, "xml:lang", 0) X(XML_SPACE, "xml:space", 0) \
	X(Y, "y", 0) X(Y1, "y1", 0) X(Y2, "y2", 0) X(Y_CHANNEL_SELECTOR, "yChannelSelector", 0) X(Z, "z", 0)
