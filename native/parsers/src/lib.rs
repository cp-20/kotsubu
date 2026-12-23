//! Small parsers for the codec module: SVG icons and the EXIF orientation.
use std::slice;

mod emoji;

#[cfg(test)]
mod tests;

// Read only the first TIFF IFD's inline SHORT orientation tag.
fn orientation(bytes: &[u8]) -> Option<u8> {
    let data = bytes.strip_prefix(b"Exif\0\0").unwrap_or(bytes);
    let le = match data.get(..4)? {
        b"II*\0" => true,
        b"MM\0*" => false,
        _ => return None,
    };
    let short = |b: &[u8]| {
        let a = b.get(..2)?.try_into().ok()?;
        Some(if le {
            u16::from_le_bytes(a)
        } else {
            u16::from_be_bytes(a)
        })
    };
    let long = |b: &[u8]| {
        let a = b.get(..4)?.try_into().ok()?;
        Some(if le {
            u32::from_le_bytes(a)
        } else {
            u32::from_be_bytes(a)
        })
    };
    let ifd = data.get(long(&data[4..])? as usize..)?;
    let count = short(ifd)?;
    for tag in ifd[2..].chunks_exact(12).take(count.into()) {
        if short(tag)? == 274 && short(&tag[2..])? == 3 && long(&tag[4..])? == 1 {
            let value = short(&tag[8..])?;
            return (1..=8).contains(&value).then_some(value as u8);
        }
    }
    None
}

#[no_mangle]
unsafe extern "C" fn exif_orientation(data: *const u8, length: usize) -> i32 {
    orientation(slice::from_raw_parts(data, length))
        .unwrap_or(1)
        .into()
}
