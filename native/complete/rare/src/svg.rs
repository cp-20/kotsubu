use super::{Image, Refusal};
use resvg::{tiny_skia, usvg};
use std::str;
use usvg::roxmltree::Document;
use xmlparser::{Token, Tokenizer};

const NS: &str = "http://www.w3.org/2000/svg";
const FONT: &[u8] = include_bytes!(env!("PROXY_FONT"));

// svg-hush may turn a remote URL into a relative URL. On a proxy even
// a relative path would issue a second request against the proxy origin.
fn external(name: &str, value: &str) -> bool {
    name == "href" && !value.starts_with('#') && !value.starts_with("data:image/")
}

// The font is loaded only for a document with text. No system font scan,
// filesystem access, external stylesheets or network resolution.
fn fonts() -> usvg::fontdb::Database {
    let mut db = usvg::fontdb::Database::new();
    db.load_font_data(FONT.to_vec());
    db.set_serif_family("Abel");
    db.set_sans_serif_family("Abel");
    db.set_monospace_family("Abel");
    db
}

// Missing glyphs can make a raster spuriously small (even blank). A
// vector can still draw them with the viewer's own fallback fonts.
fn can_draw_text(doc: &Document) -> bool {
    use skrifa::{FontRef, MetadataProvider};
    let Ok(font) = FontRef::new(FONT) else {
        return false;
    };
    let map = font.charmap();
    doc.descendants()
        .filter(|n| n.is_text() && n.ancestors().any(|p| p.has_tag_name((NS, "text"))))
        .filter_map(|n| n.text())
        .flat_map(str::chars)
        .all(|ch| ch.is_whitespace() || map.map(ch).is_some_and(|id| id.to_u32() != 0))
}

// If filtering removed an element, attribute, URL, CSS or processing
// instruction, the original must not win a byte comparison on its own.
fn same_content(source: &str, clean: &Document) -> bool {
    let Ok(doc) = Document::parse(source) else {
        return false;
    };
    if doc.descendants().any(|n| n.is_pi()) {
        return false;
    }
    let mut expected = clean.descendants().filter(|n| n.is_element());
    for element in doc.descendants().filter(|n| n.is_element()) {
        let Some(other) = expected.next() else {
            return false;
        };
        if element.tag_name() != other.tag_name()
            || element.attributes().len() != other.attributes().len()
            || element.attributes().any(|attr| {
                if external(attr.name(), attr.value()) {
                    return true;
                }
                let value = match attr.namespace() {
                    Some(ns) => other.attribute((ns, attr.name())),
                    None => other.attribute(attr.name()),
                };
                value != Some(attr.value())
            })
            || (element.tag_name().name() == "style" && element.text() != other.text())
        {
            return false;
        }
    }
    expected.next().is_none()
}

// Remove the declaration and indentation added by the XML writer. Never
// collapse text, CDATA or spaces between tspans. Only the sanitizer's
// output is rewritten, never the unparsed original.
fn compact(xml: &str, text: bool) -> Option<Vec<u8>> {
    let mut result = String::with_capacity(xml.len());
    let mut end = 0;
    for item in Tokenizer::from(xml) {
        let token = item.ok()?;
        let span = token.span();
        if span.start() > end {
            result.push_str(&xml[end..span.start()]);
        }
        end = span.end();
        match token {
            Token::Declaration { .. } | Token::Comment { .. } => (),
            Token::Attribute { local, value, .. } if external(local.as_str(), value.as_str()) => (),
            Token::Text { text: value, .. }
                if (!text || result.is_empty()) && value.as_str().trim().is_empty() =>
            {
                ()
            }
            _ => result.push_str(span.as_str()),
        }
    }
    Some(result.trim().as_bytes().to_vec())
}

fn fit(w: f32, h: f32, x: u32, y: u32, scalable: bool) -> Option<(u32, u32)> {
    if !(w > 0. && h > 0. && w.is_finite() && h.is_finite()) {
        return None;
    }
    let mut s = if scalable && (x != 0 || y != 0) {
        f64::INFINITY
    } else {
        1.0
    };
    if x != 0 {
        s = s.min(x as f64 / w as f64);
    }
    if y != 0 {
        s = s.min(y as f64 / h as f64);
    }
    let width = ((w as f64 * s + 1e-8) as u32).max(1);
    let height = ((h as f64 * s + 1e-8) as u32).max(1);
    super::bounded(width, height, 2 << 20).then_some((width, height))
}

const VECTOR: u32 = 1;
const METADATA: u32 = 2;

pub fn read(bytes: &[u8], x: u32, y: u32, mode: u32) -> Result<Image, Refusal> {
    if bytes.len() > 1 << 20 {
        return Err(Refusal::TooLarge);
    }
    let mut sanitizer = svg_hush::Filter::new();
    sanitizer.set_data_url_filter(svg_hush::data_url_filter::allow_standard_images);
    let mut sanitized = Vec::with_capacity(bytes.len());
    let damaged = Refusal::Damaged;
    sanitizer.filter(bytes, &mut sanitized).or(Err(damaged))?;
    let mut xml = str::from_utf8(&sanitized).or(Err(damaged))?;
    let mut clean = Document::parse(xml).or(Err(damaged))?;
    // svg-hush only keeps elements from the namespace of SVG, but without
    // their prefixes. So this becomes the default one if it was not before.
    let named;
    if clean.root_element().tag_name() == "svg".into() {
        named = xml.replacen("<svg", &format!("<svg xmlns=\"{NS}\""), 1);
        xml = &named;
        clean = Document::parse(xml).or(Err(damaged))?;
    }
    let root = clean.root_element();
    if !root.has_tag_name((NS, "svg")) {
        return Err(damaged);
    }
    let original = str::from_utf8(bytes).or(Err(damaged))?;
    let safe = same_content(original, &clean);
    let text = clean.descendants().any(|n| n.has_tag_name((NS, "text")));
    let scalable = root.has_attribute("viewBox")
        && !root.has_attribute("width")
        && !root.has_attribute("height");
    let vector = compact(xml, text).ok_or(damaged)?;
    let mut image = Image::still(0, 0, Vec::new());
    image.safe_source = safe;
    image.vector = vector;
    if mode == VECTOR || (mode != METADATA && text && !can_draw_text(&clean)) {
        return Ok(image);
    }
    let options = usvg::Options {
        font_family: "Abel".into(),
        max_depth: 64,
        ..Default::default()
    };
    let font = usvg::FontdbResolver::new(fonts);
    let mut resolvers = usvg::Resolvers {
        font: &font,
        ..Default::default()
    };
    resolvers.image_href.resolve_string = Box::new(|_, _, _| None);
    let Ok(tree) = usvg::Tree::from_data(&image.vector, &options, &resolvers) else {
        return Ok(image);
    };
    let size = tree.size();
    image.original = (
        size.width().round().max(1.) as u32,
        size.height().round().max(1.) as u32,
    );
    let Some((w, h)) = fit(size.width(), size.height(), x, y, scalable) else {
        image.refusal = Refusal::TooLarge;
        return Ok(image);
    };
    image.width = w;
    image.height = h;
    if mode == METADATA {
        return Ok(image);
    }
    let mut pixmap = tiny_skia::Pixmap::new(w, h).ok_or(Refusal::TooLarge)?;
    let scale = tiny_skia::Transform::from_scale(w as f32 / size.width(), h as f32 / size.height());
    resvg::render(&tree, scale, &mut pixmap.as_mut());
    image.pixels = pixmap.take();
    // tiny-skia stores premultiplied RGBA. WebP, PNG and JPEG ingestion
    // take unassociated samples, including on transparent antialiased edges.
    for px in image.pixels.chunks_exact_mut(4) {
        let a = px[3] as u32;
        if a != 0 && a < 255 {
            for v in &mut px[..3] {
                *v = ((*v as u32 * 255 + a / 2) / a).min(255) as u8;
            }
        }
    }
    Ok(image)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn safe_vectors_keep_text_and_do_not_resolve_external_images() {
        let svg = br#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 80 32"><text y="16">A B</text></svg>"#;
        let im = read(svg, 80, 32, 0).unwrap();
        assert!(im.safe_source);
        assert!(str::from_utf8(&im.vector).unwrap().contains("A B"));
        assert!(im.pixels.chunks_exact(4).any(|p| p[3] > 0));
        let unsafe_svg = br#"<svg xmlns="http://www.w3.org/2000/svg" onload="noop()"><script>noop()</script><image href="https://example.invalid/remote"/></svg>"#;
        let im = read(unsafe_svg, 0, 0, VECTOR).unwrap();
        assert!(!im.safe_source);
        let clean = str::from_utf8(&im.vector).unwrap();
        assert!(!clean.contains("noop") && !clean.contains("remote"));
        let relative =
            br#"<svg xmlns="http://www.w3.org/2000/svg"><image href="/relative"/></svg>"#;
        let im = read(relative, 0, 0, VECTOR).unwrap();
        assert!(!im.safe_source);
        assert!(!str::from_utf8(&im.vector).unwrap().contains("relative"));
    }

    #[test]
    fn a_prefix_can_stand_for_the_namespace() {
        let plain = r##"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 30 20"><g fill="#f00"><path d="M1 2 L9 9 V2 Z"/></g></svg>"##;
        let other = plain.replace("<g", "<s:g").replace("</g", "</s:g").replace("<path", "<s:path")
            .replace("<svg xmlns", "<s:svg xmlns:s").replace("</svg", "</s:svg");
        let entity = format!("<!DOCTYPE svg [ <!ENTITY red \"#f00\"> ]>{}", plain.replace("#f00", "&red;"));
        let expected = read(plain.as_bytes(), 60, 60, 0).ok().unwrap();
        // A file with a document type is never returned as it is.
        for (source, safe) in [(other, true), (entity, false)] {
            let image = read(source.as_bytes(), 60, 60, 0).ok().unwrap();
            assert!(image.safe_source == safe && image.pixels == expected.pixels);
            assert_eq!(image.vector, expected.vector);
        }
    }

    #[test]
    fn large_pictures_and_damage_are_different() {
        let large = br#"<svg xmlns="http://www.w3.org/2000/svg" width="3000" height="2000"/>"#;
        let im = read(large, 0, 0, 0).unwrap();
        assert_eq!((im.width, im.refusal), (0, Refusal::TooLarge));
        assert!(!im.vector.is_empty());
        assert_eq!(read(b"<svg", 0, 0, 0).err(), Some(Refusal::Damaged));
        assert_eq!(read(&vec![b' '; (1 << 20) + 1], 0, 0, 0).err(), Some(Refusal::TooLarge));
    }

    #[test]
    fn missing_glyphs_keep_the_scalable_picture() {
        let svg = r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 80 32"><text y="16">A 日本語</text></svg>"#;
        let im = read(svg.as_bytes(), 80, 32, 0).unwrap();
        assert!(im.safe_source);
        assert!(str::from_utf8(&im.vector).unwrap().contains("日本語"));
        assert!(im.pixels.is_empty());
        let info = read(svg.as_bytes(), 40, 32, METADATA).unwrap();
        assert_eq!((info.width, info.height), (40, 16));
        assert_eq!(info.original, (80, 32));
        assert!(info.pixels.is_empty());
    }

    #[test]
    fn preserve_spaces_between_text_spans() {
        let svg = br##"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 80 32"><text y="16"><tspan>A</tspan> <tspan>B</tspan></text></svg>"##;
        let im = read(svg, 80, 32, VECTOR).unwrap();
        let xml = str::from_utf8(&im.vector).unwrap();
        let doc = Document::parse(xml).unwrap();
        let words: String = doc
            .descendants()
            .filter(|n| n.is_text())
            .filter_map(|n| n.text())
            .collect();
        assert_eq!(words.trim(), "A B");
    }
}
