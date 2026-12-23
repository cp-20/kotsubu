use super::{Image, Refusal};
use png::{BlendOp, ColorType, DisposeOp, FrameControl};
use std::io::Cursor;

// The decoder emits uncomposited subframes. Keep just one canvas, one
// decoded rectangle and an optional snapshot for PREVIOUS disposal.
pub struct Animation {
    stream: png::Reader<Cursor<Box<[u8]>>>,
    local: Vec<u8>,
    previous: Vec<u8>,
    dispose: Option<FrameControl>,
    elapsed: f64,
    timestamp: u64,
    remaining: u32,
}

pub fn open(bytes: Box<[u8]>) -> Result<Image, Refusal> {
    let mut decoder =
        png::Decoder::new_with_limits(Cursor::new(bytes), png::Limits { bytes: 16 << 20 });
    decoder.set_transformations(png::Transformations::normalize_to_color8());
    decoder.set_ignore_text_chunk(true);
    decoder.set_ignore_iccp_chunk(true);
    let mut stream = decoder.read_info()?;
    let (width, height) = stream.info().size();
    let ac = stream.info().animation_control.ok_or(Refusal::Damaged)?;
    let n = ac.num_frames;
    if n == 0 {
        return Err(Refusal::Damaged);
    }
    if !super::bounded(width, height, 2 << 20)
        || n > 1000
        || n as u64 * width as u64 * height as u64 > 64 << 20
    {
        return Err(Refusal::TooLarge);
    }
    let mut local = vec![0; stream.output_buffer_size().ok_or(Refusal::TooLarge)?];
    if stream.info().frame_control.is_none() {
        // The default image can be a separate poster outside the timeline.
        stream.next_frame(&mut local)?;
    }
    let decoder = Animation {
        stream,
        local,
        previous: Vec::new(),
        dispose: None,
        elapsed: 0.0,
        timestamp: 0,
        remaining: n,
    };
    let mut image = Image::still(width, height, vec![0; (width * height * 4) as usize]);
    image.frames = n;
    // No other format can play it more often.
    image.loops = ac.num_plays.min(1 << 16);
    image.decoder = Some(Box::new(decoder));
    Ok(image)
}

fn over(dst: &mut [u8], src: [u8; 4]) {
    let a = src[3] as u32;
    if a == 0 {
        return;
    }
    if a == 255 || dst[3] == 0 {
        dst.copy_from_slice(&src);
        return;
    }
    let back = dst[3] as u32 * (255 - a);
    let alpha = a * 255 + back;
    for i in 0..3 {
        dst[i] = ((src[i] as u32 * a * 255 + dst[i] as u32 * back + alpha / 2) / alpha) as u8;
    }
    dst[3] = ((alpha + 127) / 255) as u8;
}

impl Animation {
    /// Draw the next frame. Returns how long it is visible.
    pub fn next(&mut self, canvas: &mut [u8], width: u32, height: u32) -> Result<u32, Refusal> {
        if self.remaining == 0 {
            return Err(Refusal::Damaged);
        }
        if let Some(prev) = self.dispose.take() {
            match prev.dispose_op {
                DisposeOp::None => {}
                DisposeOp::Previous => canvas.copy_from_slice(&self.previous),
                DisposeOp::Background => {
                    for y in prev.y_offset..prev.y_offset + prev.height {
                        let i = 4 * (y * width + prev.x_offset) as usize;
                        canvas[i..i + 4 * prev.width as usize].fill(0);
                    }
                }
            }
        }
        let info = self.stream.next_frame(&mut self.local)?;
        let f = self.stream.info().frame_control.ok_or(Refusal::Damaged)?;
        let inside = |start: u32, side: u32, all: u32| start.checked_add(side).is_some_and(|end| end <= all);
        if f.width != info.width
            || f.height != info.height
            || !inside(f.x_offset, f.width, width)
            || !inside(f.y_offset, f.height, height)
            || info.bit_depth != png::BitDepth::Eight
        {
            return Err(Refusal::Damaged);
        }
        if f.dispose_op == DisposeOp::Previous {
            self.previous.clear();
            self.previous.extend_from_slice(canvas);
        }
        for y in 0..f.height as usize {
            let start = ((y + f.y_offset as usize) * width as usize + f.x_offset as usize) * 4;
            let row = &mut canvas[start..start + f.width as usize * 4];
            let src = &self.local[y * info.line_size..(y + 1) * info.line_size];
            let samples = info.color_type.samples();
            for (pixel, dst) in src.chunks_exact(samples).zip(row.chunks_exact_mut(4)) {
                let rgba = match info.color_type {
                    ColorType::Grayscale => [pixel[0], pixel[0], pixel[0], 255],
                    ColorType::GrayscaleAlpha => [pixel[0], pixel[0], pixel[0], pixel[1]],
                    ColorType::Rgb => [pixel[0], pixel[1], pixel[2], 255],
                    ColorType::Rgba => [pixel[0], pixel[1], pixel[2], pixel[3]],
                    ColorType::Indexed => return Err(Refusal::Damaged),
                };
                if f.blend_op == BlendOp::Source {
                    dst.copy_from_slice(&rgba);
                } else {
                    over(dst, rgba);
                }
            }
        }
        self.dispose = Some(f);
        self.remaining -= 1;
        if self.remaining == 0 {
            self.stream.finish()?;
        }
        let den = if f.delay_den == 0 { 100 } else { f.delay_den };
        self.elapsed += f.delay_num as f64 * 1000.0 / den as f64;
        let current = self.elapsed.round() as u64;
        let ms = current - self.timestamp;
        self.timestamp = current;
        // WebP cannot show a frame for more than four hours.
        Ok(ms.min(0xffffff) as u32)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn source_over_rounds_only_at_the_end() {
        let mut p = [0, 0, 255, 128];
        over(&mut p, [255, 0, 0, 128]);
        assert_eq!(p, [170, 0, 85, 192]);
        over(&mut p, [8, 8, 8, 0]);
        assert_eq!(p, [170, 0, 85, 192]);
        over(&mut p, [123, 67, 14, 255]);
        assert_eq!(p, [123, 67, 14, 255]);
    }
}
