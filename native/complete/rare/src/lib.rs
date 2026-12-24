//! A bounded reader for SVG files which are too complex for the main codec.

mod svg;

use std::{
    alloc::{GlobalAlloc, Layout, System},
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
    pixels: Vec<u8>,
    vector: Vec<u8>,
    safe_source: bool,
    original: (u32, u32),
    /// Why there are no pixels, if a file still has other results
    refusal: Refusal,
}

impl Image {
    fn still(width: u32, height: u32, pixels: Vec<u8>) -> Self {
        Self {
            width,
            height,
            pixels,
            vector: Vec::new(),
            safe_source: true,
            original: (width, height),
            refusal: Refusal::Unsupported,
        }
    }
}

fn bounded(w: u32, h: u32, pixels: u32) -> bool {
    (1..=8192).contains(&w) && (1..=8192).contains(&h) && w * h <= pixels
}

#[repr(C)]
pub struct Header {
    width: u32,
    height: u32,
    rgba: *const u8,
    vector: *const u8,
    length: u32,
    safe_source: u32,
    original_width: u32,
    original_height: u32,
    /// If the width is zero
    status: u32,
}

// Only the fixed-width header is shared with JavaScript. All buffers
// belong to this.
#[repr(C)]
pub struct Reader {
    header: Header,
    _image: Image,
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
    x: u32,
    y: u32,
    mode: u32,
) -> *mut Reader {
    let bytes = Box::from_raw(ptr::slice_from_raw_parts_mut(ptr, len));
    let image = match svg::read(&bytes, x, y, mode) {
        Ok(image) => image,
        Err(refusal) => return ptr::without_provenance_mut(refusal as usize),
    };
    let header = Header {
        width: image.width,
        height: image.height,
        rgba: image.pixels.as_ptr(),
        vector: image.vector.as_ptr(),
        length: image.vector.len() as u32,
        safe_source: u32::from(image.safe_source),
        original_width: image.original.0,
        original_height: image.original.1,
        status: image.refusal as u32,
    };
    Box::into_raw(Box::new(Reader { header, _image: image }))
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
                assert_eq!(open_image(input, n, 0, 0, 0).addr(), 422);
            }
        }
    }
}
