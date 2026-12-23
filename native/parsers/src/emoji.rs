//! Direct square stamp rendering. Handle only a viewBox and geometry filled
//! with one color. Any other structure delegates the entire document to Skia.
use ab_glyph_rasterizer::{point, Rasterizer};
use svgtypes::{Color, SimplePathSegment as Segment, SimplifyingPathParser, Transform};
use xmlparser::{ElementEnd, Token, Tokenizer};

#[cfg(test)]
mod tests;

/// What a shape takes over from the elements around it.
#[derive(Clone, Copy)]
struct Paint {
    bgr: Option<[u8; 3]>,
    opacity: f32,
    even_odd: bool,
    place: Transform,
}

fn color(text: &str) -> Option<[u8; 3]> {
    let c: Color = text.parse().ok()?;
    (c.alpha == 255).then_some([c.blue, c.green, c.red])
}

fn opacity(text: &str) -> Option<f32> {
    let v: f64 = text.parse().ok()?;
    (!v.is_nan()).then_some(v.clamp(0., 1.) as f32)
}

/// Apply `inner` before `outer`.
fn combine(outer: &Transform, inner: &Transform) -> Transform {
    let (m, n) = (outer, inner);
    Transform::new(
        m.a * n.a + m.c * n.b,
        m.b * n.a + m.d * n.b,
        m.a * n.c + m.c * n.d,
        m.b * n.c + m.d * n.d,
        m.a * n.e + m.c * n.f + m.e,
        m.b * n.e + m.d * n.f + m.f,
    )
}

type Attributes<'a> = Vec<(&'a str, &'a str)>;

// A small left and right gutter handles paths whose controls extend beyond
// the viewport. Keep every curve's convex hull within the working buffer.
fn shape(
    name: &str,
    attrs: &Attributes<'_>,
    place: &Transform,
    raster: &mut Rasterizer,
    budget: &mut usize,
    scale: f32,
    pad: usize,
) -> Option<()> {
    let get = |key: &str| attrs.iter().find(|(k, _)| *k == key).map(|(_, v)| *v);
    let number = |key: &str, default: f64| {
        let value = match get(key) {
            Some(v) => v.parse::<f64>().ok()?,
            None => default,
        };
        (value.abs() <= 72.).then_some(value)
    };
    let point = |x: f64, y: f64| {
        let (x, y) = (
            place.a * x + place.c * y + place.e,
            place.b * x + place.d * y + place.f,
        );
        ((-8.0..=44.).contains(&x) && y.abs() <= 108.)
            .then_some(point(x as f32 * scale + pad as f32, y as f32 * scale))
    };
    raster.clear();
    if name == "path" {
        let d = get("d")?.trim();
        if d.len() > 16384 || !d.starts_with(['m', 'M']) {
            return None;
        }
        let mut start = point(0., 0.)?;
        let mut last = start;
        for item in SimplifyingPathParser::from(d) {
            *budget = budget.checked_sub(1)?;
            let next = match item.ok()? {
                Segment::MoveTo { x, y } => {
                    if last != start {
                        raster.draw_line(last, start);
                    }
                    start = point(x, y)?;
                    start
                }
                Segment::LineTo { x, y } => {
                    let p = point(x, y)?;
                    raster.draw_line(last, p);
                    p
                }
                Segment::CurveTo {
                    x1,
                    y1,
                    x2,
                    y2,
                    x,
                    y,
                } => {
                    let p = point(x, y)?;
                    raster.draw_cubic(last, point(x1, y1)?, point(x2, y2)?, p);
                    p
                }
                Segment::Quadratic { x1, y1, x, y } => {
                    let p = point(x, y)?;
                    raster.draw_quad(last, point(x1, y1)?, p);
                    p
                }
                Segment::ClosePath => {
                    raster.draw_line(last, start);
                    start
                }
            };
            last = next;
        }
        if last != start {
            raster.draw_line(last, start);
        }
        return Some(());
    }
    let (x, y, w, h, rx, ry) = match name {
        "ellipse" | "circle" => {
            let (cx, cy) = (number("cx", 0.)?, number("cy", 0.)?);
            let (rx, ry) = if name == "circle" {
                let r = number("r", 0.)?;
                (r, r)
            } else {
                (number("rx", 0.)?, number("ry", 0.)?)
            };
            (cx - rx, cy - ry, rx * 2., ry * 2., rx, ry)
        }
        "rect" => {
            let (x, y) = (number("x", 0.)?, number("y", 0.)?);
            let (w, h) = (number("width", 0.)?, number("height", 0.)?);
            let rx = number("rx", number("ry", 0.)?)?;
            let ry = number("ry", rx)?;
            (x, y, w, h, rx.min(w * 0.5), ry.min(h * 0.5))
        }
        _ => return None,
    };
    if w <= 0. || h <= 0. || rx < 0. || ry < 0. {
        return None;
    }
    // A circle or ellipse is a rounded rectangle with no straight spans.
    let x2 = x + w;
    let y2 = y + h;
    let (rx, ry) = if rx == 0. || ry == 0. {
        (0., 0.)
    } else {
        (rx, ry)
    };
    let (a, b) = (rx * 0.44771525, ry * 0.44771525);
    for (p, q, c, d, r) in [
        (
            (x + rx, y),
            (x2 - rx, y),
            (x2 - a, y),
            (x2, y + b),
            (x2, y + ry),
        ),
        (
            (x2, y + ry),
            (x2, y2 - ry),
            (x2, y2 - b),
            (x2 - a, y2),
            (x2 - rx, y2),
        ),
        (
            (x2 - rx, y2),
            (x + rx, y2),
            (x + a, y2),
            (x, y2 - b),
            (x, y2 - ry),
        ),
        (
            (x, y2 - ry),
            (x, y + ry),
            (x, y + b),
            (x + a, y),
            (x + rx, y),
        ),
    ] {
        let from = point(p.0, p.1)?;
        let to = point(q.0, q.1)?;
        raster.draw_line(from, to);
        if rx > 0. {
            raster.draw_cubic(to, point(c.0, c.1)?, point(d.0, d.1)?, point(r.0, r.1)?);
        }
    }
    Some(())
}

// Source-over in premultiplied BGRA. Convert to straight alpha only once.
fn over(pixel: &mut [u8], coverage: f32, bgr: [u8; 3], paint: &Paint) {
    let coverage = if paint.even_odd {
        1.0 - ((coverage % 2.) - 1.).abs()
    } else {
        coverage.min(1.)
    };
    // Keep the same antialiasing for both proxy profiles.
    let levels = 8u32;
    let a = ((coverage * levels as f32 + 0.5) as u32 * 255 + levels / 2) / levels;
    let a = (a as f32 * paint.opacity + 0.5) as u32;
    if a == 0 {
        return;
    }
    if a == 255 {
        pixel.copy_from_slice(&[bgr[0], bgr[1], bgr[2], 255]);
        return;
    }
    for i in 0..3 {
        pixel[i] = ((u32::from(bgr[i]) * a + u32::from(pixel[i]) * (255 - a) + 127) / 255) as u8;
    }
    pixel[3] = (a + (u32::from(pixel[3]) * (255 - a) + 127) / 255) as u8;
}

fn render(svg: &str, pixels: &mut [u8], edge: u32) -> Option<()> {
    if !(1..=128).contains(&edge)
        || pixels.len() != (4 * edge * edge) as usize
        || svg.len() > 32768
        || !svg.starts_with("<svg ")
        || !svg.is_ascii()
    {
        return None;
    }
    let mut stack = Vec::<(&str, Paint)>::new();
    let mut attrs = Attributes::new();
    let mut tag = None;
    let mut seen = false;
    let mut shapes = 0;
    let mut budget = 4096usize;
    let scale = edge as f32 / 36.;
    let side = edge as usize;
    let pad = side.div_ceil(4) + 1;
    let stride = side + pad * 2;
    let mut raster = Rasterizer::new(stride, side);
    pixels.fill(0);
    for token in Tokenizer::from(svg) {
        match token.ok()? {
            Token::Text { text } if text.as_str().trim().is_empty() => {}
            Token::ElementStart { prefix, local, .. } if prefix.is_empty() => {
                if stack.len() >= 8 || stack.last().is_some_and(|t| !matches!(t.0, "svg" | "g")) {
                    return None;
                }
                tag = Some(local.as_str());
                attrs.clear();
            }
            Token::Attribute {
                prefix,
                local,
                value,
                ..
            } => {
                if !prefix.is_empty() {
                    match (prefix.as_str(), local.as_str(), value.as_str()) {
                        ("xml", "space", "preserve")
                        | ("xmlns", "xlink", "http://www.w3.org/1999/xlink") => continue,
                        _ => return None,
                    }
                }
                if attrs.len() >= 16 || attrs.iter().any(|(k, _)| *k == local.as_str()) {
                    return None;
                }
                attrs.push((local.as_str(), value.as_str()));
            }
            Token::ElementEnd {
                end: ElementEnd::Close(prefix, name),
                ..
            } => {
                if !prefix.is_empty() || stack.pop()?.0 != name.as_str() {
                    return None;
                }
            }
            Token::ElementEnd { end, .. } => {
                let name = tag.take()?;
                if name == "svg" {
                    if seen
                        || !attrs.contains(&("xmlns", "http://www.w3.org/2000/svg"))
                        || !attrs.contains(&("viewBox", "0 0 36 36"))
                    {
                        return None;
                    }
                    seen = true;
                } else if stack.is_empty() {
                    return None;
                }
                let mut paint = stack.last().map_or(
                    Paint {
                        bgr: Some([0, 0, 0]),
                        opacity: 1.,
                        even_odd: false,
                        place: Transform::default(),
                    },
                    |s| s.1,
                );
                let container = matches!(name, "svg" | "g");
                // An opacity blends the whole element. Only for a single
                // shape is this the same as an opacity of its fill.
                let mut blend = 1.;
                for &(key, value) in &attrs {
                    match (name, key) {
                        (_, "fill") if value == "none" => paint.bgr = None,
                        (_, "fill") => paint.bgr = Some(color(value)?),
                        (_, "fill-opacity") => paint.opacity = opacity(value)?,
                        (_, "opacity") if !container => blend = opacity(value)?,
                        (_, "transform") if name != "svg" => {
                            paint.place = combine(&paint.place, &value.parse().ok()?)
                        }
                        // This has no effect outside of a clipPath.
                        (_, "clip-rule") if matches!(value, "nonzero" | "evenodd") => {}
                        (_, "fill-rule") => {
                            paint.even_odd = match value {
                                "nonzero" => false,
                                "evenodd" => true,
                                _ => return None,
                            }
                        }
                        ("svg", "viewBox" | "xmlns")
                        | ("path", "d")
                        | ("ellipse" | "circle", "cx" | "cy")
                        | ("circle", "r")
                        | ("ellipse" | "rect", "rx" | "ry")
                        | ("rect", "x" | "y" | "width" | "height")
                        | (_, "id") => {}
                        _ => return None,
                    }
                }
                paint.opacity *= blend;
                if !container {
                    shapes += 1;
                    if shapes > 128 {
                        return None;
                    }
                    shape(
                        name,
                        &attrs,
                        &paint.place,
                        &mut raster,
                        &mut budget,
                        scale,
                        pad,
                    )?;
                }
                if let (false, Some(bgr)) = (container, paint.bgr) {
                    raster.for_each_pixel(|index, a| {
                        // Coverage rounds to zero below 1/16. A conservative
                        // cutoff also skips address calculation on empty spans.
                        if a < 1. / 32. {
                            return;
                        }
                        let x = (index % stride).wrapping_sub(pad);
                        if x < side {
                            let j = (index / stride * side + x) * 4;
                            over(&mut pixels[j..j + 4], a, bgr, &paint);
                        }
                    });
                }
                if end == ElementEnd::Open {
                    stack.push((name, paint));
                }
            }
            _ => return None,
        }
    }
    if !seen || shapes == 0 || !stack.is_empty() || tag.is_some() {
        return None;
    }
    for pixel in pixels.chunks_exact_mut(4) {
        let a = u32::from(pixel[3]);
        if a > 0 && a < 255 {
            for c in &mut pixel[..3] {
                *c = ((u32::from(*c) * 255 + a / 2) / a).min(255) as u8;
            }
        }
    }
    Some(())
}

#[no_mangle]
extern "C" fn stamp_svg(data: *const u8, len: usize, output: *mut u8, edge: u32) -> i32 {
    if data.is_null() || output.is_null() || !(1..=128).contains(&edge) || len > 32768 {
        return 0;
    }
    // The adapter owns two disjoint, live allocations of these exact sizes.
    let source = unsafe { std::slice::from_raw_parts(data, len) };
    let dst = unsafe { std::slice::from_raw_parts_mut(output, (4 * edge * edge) as usize) };
    std::str::from_utf8(source)
        .ok()
        .and_then(|s| render(s, dst, edge))
        .is_some() as i32
}
