//! Bounded readers for the image types absent from the main codec.

mod apng;
mod svg;

use std::{
    alloc::{GlobalAlloc, Layout, System},
    io::Cursor,
    ptr,
    sync::atomic::{AtomicBool, Ordering::Relaxed},
};

/// Why there is no picture, as an HTTP status
#[derive(Clone, Copy, Debug, PartialEq)]
enum Refusal {
    TooLarge = 413,
    Unsupported = 415,
    Damaged = 422,
}

impl From<image::ImageError> for Refusal {
    fn from(error: image::ImageError) -> Self {
        match error {
            image::ImageError::Limits(_) => Self::TooLarge,
            image::ImageError::Unsupported(_) => Self::Unsupported,
            _ => Self::Damaged,
        }
    }
}

impl From<png::DecodingError> for Refusal {
    fn from(error: png::DecodingError) -> Self {
        match error {
            png::DecodingError::LimitsExceeded => Self::TooLarge,
            _ => Self::Damaged,
        }
    }
}

/// Remembers if there was not enough memory. Rust code traps then.
struct Memory;

static REFUSED: AtomicBool = AtomicBool::new(false);

unsafe impl GlobalAlloc for Memory {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        noted(System.alloc(layout))
    }
    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        noted(System.alloc_zeroed(layout))
    }
    unsafe fn realloc(&self, old: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        noted(System.realloc(old, layout, size))
    }
    unsafe fn dealloc(&self, old: *mut u8, layout: Layout) {
        System.dealloc(old, layout)
    }
}

fn noted(new: *mut u8) -> *mut u8 {
    if new.is_null() {
        REFUSED.store(true, Relaxed);
    }
    new
}

#[global_allocator]
static MEMORY: Memory = Memory;

/// See memory.c for the other modules.
#[no_mangle]
pub extern "C" fn exhausted() -> bool {
    REFUSED.load(Relaxed)
}

struct Image {
    width: u32,
    height: u32,
    frames: u32,
    loops: u32,
    pixels: Vec<u8>,
    vector: Vec<u8>,
    safe_source: bool,
    original: (u32, u32),
    /// Why there are no pixels, if a file still has other results
    refusal: Refusal,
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
            refusal: Refusal::Unsupported,
            decoder: None,
        }
    }
}

fn bounded(w: u32, h: u32, pixels: u32) -> bool {
    (1..=8192).contains(&w) && (1..=8192).contains(&h) && w * h <= pixels
}

fn raster(bytes: &[u8], format: image::ImageFormat) -> Result<Image, Refusal> {
    use image::{ImageReader, Limits};
    let mut src = ImageReader::with_format(Cursor::new(bytes), format);
    let mut limits = Limits::default();
    limits.max_image_width = Some(8192);
    limits.max_image_height = Some(8192);
    limits.max_alloc = Some(20 << 20);
    src.limits(limits);
    let mut decoder = src.into_decoder()?;
    use image::ImageDecoder;
    let (w, h) = decoder.dimensions();
    if !bounded(w, h, 4 << 20) || decoder.total_bytes() > 20 << 20 {
        return Err(Refusal::TooLarge);
    }
    let orientation = decoder.orientation()?;
    let mut image = image::DynamicImage::from_decoder(decoder)?;
    image.apply_orientation(orientation);
    Ok(Image::still(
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
    /// If the width is zero
    status: u32,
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
/// transfers even if the reader rejects the file. The result is a status
/// then, which is smaller than any address of a Reader.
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
        _ => Err(Refusal::Unsupported),
    };
    let image = match decoded {
        Ok(image) => image,
        Err(refusal) => return ptr::without_provenance_mut(refusal as usize),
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
        status: image.refusal as u32,
    };
    Box::into_raw(Box::new(Reader { header, image }))
}

/// # Safety
/// A live, exclusively borrowed object returned by open_image. Returns a
/// status, or zero.
#[no_mangle]
pub unsafe extern "C" fn next_image(reader: *mut Reader) -> u32 {
    let r = &mut *reader;
    let img = &mut r.image;
    if let Some(ref mut apng) = img.decoder {
        match apng.next(&mut img.pixels, img.width, img.height) {
            Ok(ms) => r.header.ms = ms,
            Err(refusal) => return refusal as u32,
        }
    }
    0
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
                assert_eq!(open_image(input, n, 99, 0, 0, 0).addr(), 415);
            }
        }
    }
    fn bitmap(w: i32, h: i32) -> Vec<u8> {
        let mut b = b"BM\0\0\0\0\0\0\0\0\x36\0\0\0\x28\0\0\0".to_vec();
        b.extend(w.to_le_bytes());
        b.extend(h.to_le_bytes());
        b.extend(b"\x01\0\x18\0");
        b.resize(54, 0);
        b
    }

    #[test]
    fn refusals_tell_limits_from_damage() {
        let read = |b: &[u8]| raster(b, image::ImageFormat::Bmp).map(|_| ()).unwrap_err();
        assert_eq!(read(&bitmap(4096, 1025)), Refusal::TooLarge);
        assert_eq!(read(&bitmap(8193, 1)), Refusal::TooLarge);
        assert_eq!(read(&bitmap(4, 4)), Refusal::Damaged);
        assert_eq!(read(b"BM"), Refusal::Damaged);
    }
}
