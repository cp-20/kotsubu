//! Bounded readers for the image types absent from the main codec.

mod apng;
mod svg;

use std::{io::Cursor, ptr};

struct Image {
    width: u32,
    height: u32,
    frames: u32,
    loops: u32,
    pixels: Vec<u8>,
    vector: Vec<u8>,
    safe_source: bool,
    original: (u32, u32),
    decoder: Option<Box<apng::Animation>>,
}

impl Image {
    fn still(width: u32, height: u32, pixels: Vec<u8>) -> Self {
        Self {
            width,
            height,
            frames: 1,
            loops: 0,
            pixels,
            vector: Vec::new(),
            safe_source: true,
            original: (width, height),
            decoder: None,
        }
    }
}

fn bounded(w: u32, h: u32, pixels: u32) -> bool {
    (1..=8192).contains(&w) && (1..=8192).contains(&h) && w * h <= pixels
}

fn raster(bytes: &[u8], format: image::ImageFormat) -> Option<Image> {
    use image::{ImageReader, Limits};
    let mut src = ImageReader::with_format(Cursor::new(bytes), format);
    let mut limits = Limits::default();
    limits.max_image_width = Some(8192);
    limits.max_image_height = Some(8192);
    limits.max_alloc = Some(20 << 20);
    src.limits(limits);
    let mut decoder = src.into_decoder().ok()?;
    use image::ImageDecoder;
    let (w, h) = decoder.dimensions();
    if !bounded(w, h, 4 << 20) || decoder.total_bytes() > 20 << 20 {
        return None;
    }
    let orientation = decoder.orientation().ok()?;
    let mut image = image::DynamicImage::from_decoder(decoder).ok()?;
    image.apply_orientation(orientation);
    Some(Image::still(
        image.width(),
        image.height(),
        image.into_rgba8().into_raw(),
    ))
}

#[repr(C)]
pub struct Header {
    width: u32,
    height: u32,
    frames: u32,
    loops: u32,
    rgba: *const u8,
    ms: u32,
    vector: *const u8,
    length: u32,
    safe_source: u32,
    original_width: u32,
    original_height: u32,
}

// Only the fixed-width header is shared with JavaScript. All buffer
// ownership stays here, including an APNG decoder between next() calls.
#[repr(C)]
pub struct Reader {
    header: Header,
    image: Image,
}

#[no_mangle]
pub extern "C" fn alloc(len: usize) -> *mut u8 {
    if len == 0 || len > 8 << 20 {
        return ptr::null_mut();
    }
    // Keep the element type explicit. open_image takes ownership as
    // Box<[u8]> and must deallocate the identical layout.
    Box::into_raw(vec![0u8; len].into_boxed_slice()).cast()
}

/// # Safety
/// Input is the unique allocation returned by alloc(len). Ownership
/// transfers even if the reader rejects the file.
#[no_mangle]
pub unsafe extern "C" fn open_image(
    ptr: *mut u8,
    len: usize,
    kind: u32,
    x: u32,
    y: u32,
    mode: u32,
) -> *mut Reader {
    let bytes = Box::from_raw(ptr::slice_from_raw_parts_mut(ptr, len));
    let decoded = match kind {
        0 => svg::read(&bytes, x, y, mode),
        1 => raster(&bytes, image::ImageFormat::Bmp),
        2 => apng::open(bytes),
        _ => None,
    };
    let Some(image) = decoded else {
        return ptr::null_mut();
    };
    let header = Header {
        width: image.width,
        height: image.height,
        frames: image.frames,
        loops: image.loops,
        rgba: image.pixels.as_ptr(),
        ms: 0,
        vector: image.vector.as_ptr(),
        length: image.vector.len() as u32,
        safe_source: u32::from(image.safe_source),
        original_width: image.original.0,
        original_height: image.original.1,
    };
    Box::into_raw(Box::new(Reader { header, image }))
}

/// # Safety
/// A live, exclusively borrowed object returned by open_image.
#[no_mangle]
pub unsafe extern "C" fn next_image(reader: *mut Reader) -> bool {
    let r = &mut *reader;
    let img = &mut r.image;
    if let Some(ref mut apng) = img.decoder {
        let Some(ms) = apng.next(&mut img.pixels, img.width, img.height) else {
            return false;
        };
        r.header.ms = ms;
    }
    true
}

/// # Safety
/// Exactly one close for each successful open, after consuming all views.
#[no_mangle]
pub unsafe extern "C" fn close_image(reader: *mut Reader) {
    drop(Box::from_raw(reader));
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn allocations_round_trip_even_when_decoding_fails() {
        for n in [1, 9, 257, 1650, 65537] {
            let input = alloc(n);
            assert!(!input.is_null());
            unsafe {
                assert!(open_image(input, n, 99, 0, 0, 0).is_null());
            }
        }
    }
}
