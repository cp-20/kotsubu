//! Streaming separable Lanczos3 reduction for RGBA or BGRA scanlines.
//! A decoder supplies rows in increasing y. Only the vertical footprint
//! survives the next call, plus the final buffer consumed by the encoder.
use std::{f64::consts::PI, slice};

#[cfg(feature = "emoji")]
mod emoji;

#[cfg(test)]
mod tests;

struct Span {
    start: usize,
    end: usize,
    offset: usize,
}

#[derive(Default)]
struct Axis {
    spans: Vec<Span>,
    weights: Vec<i16>,
}

fn lanczos(x: f64) -> f64 {
    if x.abs() < 1e-10 {
        return 1.0;
    }
    let t = x * PI;
    t.sin() * (t / 3.0).sin() * 3.0 / (t * t)
}

impl Axis {
    // Integrate source pixels over the exact output footprint. Positive
    // weights avoid creating rings of extra colors around palette art.
    fn area(src: usize, dst: usize, grid: bool) -> Self {
        let mut spans = Vec::with_capacity(dst);
        let mut weights = Vec::with_capacity(src + dst);
        // For animated line art reduced by >2, use four stratified samples
        // across the footprint. This limits the number of distinct edge
        // colors that each frame must encode. For smaller reductions we
        // integrate the whole pixel so small movements stay smooth.
        // A sample on a boundary contributes equally to the two neighbors.
        let samples = if grid && src > 2 * dst { 2 } else { 0 };
        for i in 0..dst {
            let left = i * src;
            let right = left + src;
            let start = left / dst;
            let end = right.div_ceil(dst);
            let offset = weights.len();
            let mut previous = 0;
            for j in start..end {
                let covered = right.min((j + 1) * dst) - left;
                let cumulative = if samples == 0 {
                    (covered * 16384 + src / 2) / src
                } else {
                    let t = covered * samples;
                    let half_samples = 2 * (t / src)
                        + match (t % src * 2).cmp(&src) {
                            std::cmp::Ordering::Less => 0,
                            std::cmp::Ordering::Equal => 1,
                            std::cmp::Ordering::Greater => 2,
                        };
                    (half_samples * 8192 + samples / 2) / samples
                };
                weights.push((cumulative - previous) as i16);
                previous = cumulative;
            }
            spans.push(Span { start, end, offset });
        }
        Self { spans, weights }
    }

    fn new(src: usize, dst: usize, pad_eighths: usize) -> Self {
        let mut spans: Vec<Span> = Vec::with_capacity(dst);
        // A scaled JPEG decoder rounds scanline dimensions up to whole
        // pixels. Map centers using the true (possibly fractional) extent.
        let step = (src * 8 - pad_eighths) as f64 / (8 * dst) as f64;
        let scale = step.max(1.0);
        let integer = pad_eighths == 0 && src % dst == 0;
        let capacity = if integer {
            (6 * src + dst).min(7 * (6 * (src / dst) + 1))
        } else {
            6 * src + dst
        };
        let mut weights = Vec::with_capacity(capacity);
        let mut scratch = Vec::new();
        for i in 0..dst {
            let center = (i as f64 + 0.5) * step - 0.5;
            let start = (center - 3.0 * scale).ceil().max(0.0) as usize;
            let end = ((center + 3.0 * scale).floor() as usize + 1).min(src);
            // At integral scales every interior center has the same
            // fractional part. Edges truncate the support and require
            // separate normalization on each side.
            if integer && i > 0 {
                let prev = &spans[i - 1];
                if prev.start + src / dst == start && prev.end + src / dst == end {
                    spans.push(Span {
                        start,
                        end,
                        offset: prev.offset,
                    });
                    continue;
                }
            }
            let offset = weights.len();
            scratch.clear();
            let mut total = 0.0;
            for j in start..end {
                total += lanczos((j as f64 - center) / scale);
                scratch.push(total);
            }
            // Quantise the cumulative kernel. The resulting Q14 weights
            // sum to exactly 1 even for thousands of taps or at a border.
            let mut prev = 0;
            for &v in &scratch {
                let next = (v * 16384.0 / total).round() as i32;
                weights.push((next - prev) as i16);
                prev = next;
            }
            spans.push(Span { start, end, offset });
        }
        Self { spans, weights }
    }

    fn taps(&self, i: usize) -> &[i16] {
        let s = &self.spans[i];
        &self.weights[s.offset..s.offset + (s.end - s.start)]
    }
}

// A vector holds the four component sums for one pixel. Pair adjacent
// inputs so each i32x4.dot_i16x8_s adds two filter taps in a single op.
#[cfg(all(
    target_arch = "wasm32",
    target_feature = "simd128",
    not(feature = "scalar")
))]
fn rgb_dot(pixels: &[u8], taps: &[i16]) -> [i32; 4] {
    use std::arch::wasm32::*;
    assert!(pixels.len() >= taps.len() * 4);
    let mut sum = i32x4_splat(0);
    let mut i = 0;
    while i + 1 < taps.len() {
        // Both four-byte pixels are inside the slice, even at the right edge.
        let p = unsafe { v128_load64_zero(pixels.as_ptr().add(4 * i).cast()) };
        let pair = i8x16_shuffle::<0, 16, 4, 16, 1, 16, 5, 16, 2, 16, 6, 16, 3, 16, 7, 16>(
            p,
            i32x4_splat(0),
        );
        let k = (taps[i] as u16 as i32) | ((taps[i + 1] as i32) << 16);
        sum = i32x4_add(sum, i32x4_dot_i16x8(pair, i32x4_splat(k)));
        i += 2;
    }
    if i < taps.len() {
        let p = unsafe { v128_load32_zero(pixels.as_ptr().add(4 * i).cast()) };
        let channels = i32x4_extend_low_i16x8(u16x8_extend_low_u8x16(p));
        sum = i32x4_add(sum, i32x4_mul(channels, i32x4_splat(taps[i] as i32)));
    }
    [
        i32x4_extract_lane::<0>(sum),
        i32x4_extract_lane::<1>(sum),
        i32x4_extract_lane::<2>(sum),
        i32x4_extract_lane::<3>(sum),
    ]
}

#[cfg(not(all(
    target_arch = "wasm32",
    target_feature = "simd128",
    not(feature = "scalar")
)))]
fn rgb_dot(pixels: &[u8], taps: &[i16]) -> [i32; 4] {
    let mut sum = [0; 4];
    for (pixel, &k) in pixels.chunks_exact(4).zip(taps) {
        for c in 0..4 {
            sum[c] += i32::from(pixel[c]) * i32::from(k);
        }
    }
    sum
}

#[cfg(all(
    target_arch = "wasm32",
    target_feature = "simd128",
    not(feature = "scalar")
))]
#[inline]
fn premultiply_pair(p: std::arch::wasm32::v128) -> std::arch::wasm32::v128 {
    use std::arch::wasm32::*;
    let zero = i32x4_splat(0);
    let colors = i8x16_shuffle::<0, 16, 4, 16, 1, 16, 5, 16, 2, 16, 6, 16, 16, 16, 16, 16>(p, zero);
    let colors = v128_or(colors, i32x4(0, 0, 0, 0x01000100));
    let alpha = i8x16_shuffle::<3, 16, 7, 16, 3, 16, 7, 16, 3, 16, 7, 16, 3, 16, 7, 16>(p, zero);
    v128_xor(i16x8_mul(colors, alpha), i16x8_splat(i16::MIN))
}

#[cfg(all(
    target_arch = "wasm32",
    target_feature = "simd128",
    not(feature = "scalar")
))]
fn rgba_dot(pixels: &[u8], taps: &[i16]) -> [i32; 4] {
    use std::arch::wasm32::*;
    assert!(pixels.len() >= taps.len() * 4);
    // Each color times alpha is in [0, 65025]. Center it around zero
    // for a signed dot product. The Q14 taps sum to exactly 16384, so
    // the bias for a whole output pixel is independent of the filter.
    let mut sum = i32x4_splat(32768 * 16384);
    let mut i = 0;
    while i < taps.len() {
        let (p, k) = if i + 1 < taps.len() {
            let pair = unsafe { v128_load64_zero(pixels.as_ptr().add(4 * i).cast()) };
            (pair, (taps[i] as u16 as i32) | ((taps[i + 1] as i32) << 16))
        } else {
            let last = unsafe { v128_load32_zero(pixels.as_ptr().add(4 * i).cast()) };
            (last, taps[i] as u16 as i32)
        };
        sum = i32x4_add(sum, i32x4_dot_i16x8(premultiply_pair(p), i32x4_splat(k)));
        i += 2;
    }
    [
        i32x4_extract_lane::<0>(sum),
        i32x4_extract_lane::<1>(sum),
        i32x4_extract_lane::<2>(sum),
        i32x4_extract_lane::<3>(sum),
    ]
}

#[cfg(not(all(
    target_arch = "wasm32",
    target_feature = "simd128",
    not(feature = "scalar")
)))]
fn rgba_dot(pixels: &[u8], taps: &[i16]) -> [i32; 4] {
    let mut sum = [0i32; 4];
    for (p, &k) in pixels.chunks_exact(4).zip(taps) {
        let w = i32::from(k) * i32::from(p[3]);
        for c in 0..3 {
            sum[c] += w * i32::from(p[c]);
        }
        sum[3] += w * 256;
    }
    sum
}

// At exactly half size two adjacent outputs share ten of their twelve
// source pixels. Reuse expanded pairs in registers, and store the rounded
// sums as two Q6 BGRA pixels. Borders still use the regular truncated taps.
#[cfg(all(
    target_arch = "wasm32",
    target_feature = "simd128",
    not(feature = "scalar")
))]
fn half_row<const ALPHA: bool>(input: &[u8], taps: &[i16], row: &mut [i16]) {
    use std::arch::wasm32::*;
    assert_eq!(taps.len(), 12);
    assert_eq!(row.len() % 8, 0);
    assert!(input.len() >= 2 * row.len() + 40);
    let coeff = |i: usize| i32x4_splat((taps[i] as u16 as i32) | ((taps[i + 1] as i32) << 16));
    let bias = i32x4_splat(if ALPHA { 32768 * 16384 + 32768 } else { 128 });
    let (k0, k1, k2, k3, k4, k5) = (coeff(0), coeff(2), coeff(4), coeff(6), coeff(8), coeff(10));
    let dot = |a, b, c, d, e, f| {
        let ab = i32x4_add(i32x4_dot_i16x8(a, k0), i32x4_dot_i16x8(b, k1));
        let cd = i32x4_add(i32x4_dot_i16x8(c, k2), i32x4_dot_i16x8(d, k3));
        let ef = i32x4_add(i32x4_dot_i16x8(e, k4), i32x4_dot_i16x8(f, k5));
        i32x4_shr(
            i32x4_add(i32x4_add(ab, cd), i32x4_add(ef, bias)),
            if ALPHA { 16 } else { 8 },
        )
    };
    // Maximum read is 8 * (row.len() / 4 + 5) bytes, checked above.
    let load = |i: usize| {
        let p = unsafe { v128_load64_zero(input.as_ptr().add(i * 8).cast()) };
        // A pair contributes to six successive output pixels. Compute
        // its premultiplied colors only once, before shifting the window.
        if ALPHA {
            premultiply_pair(p)
        } else {
            i8x16_shuffle::<0, 16, 4, 16, 1, 16, 5, 16, 2, 16, 6, 16, 3, 16, 7, 16>(
                p,
                i32x4_splat(0),
            )
        }
    };
    let (mut a, mut b, mut c, mut d, mut e) = (load(0), load(1), load(2), load(3), load(4));
    for (i, dst) in row.chunks_exact_mut(8).enumerate() {
        let f = load(2 * i + 5);
        let g = load(2 * i + 6);
        let pair = i16x8_narrow_i32x4(dot(a, b, c, d, e, f), dot(b, c, d, e, f, g));
        unsafe { v128_store(dst.as_mut_ptr().cast(), pair) };
        (a, b, c, d, e) = (c, d, e, f, g);
    }
}

fn horizontal(input: &[u8], axis: &Axis, alpha: bool, row: &mut [i16]) {
    #[cfg(all(
        target_arch = "wasm32",
        target_feature = "simd128",
        not(feature = "scalar")
    ))]
    {
        let width = axis.spans.len();
        // Only integer Lanczos plans share coefficient offsets. Comparing
        // the endpoints rules out padding, area filters and partial phases.
        if width >= 10
            && input.len() == width * 8
            && axis.spans[3].offset == axis.spans[width - 4].offset
            && axis.taps(3).len() == 12
        {
            let end = 3 + (width - 6) / 2 * 2;
            horizontal_range(input, axis, alpha, &mut row[..12], 0);
            let src = &input[4 * axis.spans[3].start..];
            let middle = &mut row[12..4 * end];
            if alpha {
                half_row::<true>(src, axis.taps(3), middle);
            } else {
                half_row::<false>(src, axis.taps(3), middle);
            }
            horizontal_range(input, axis, alpha, &mut row[4 * end..], end);
            return;
        }
    }
    horizontal_range(input, axis, alpha, row, 0);
}

fn horizontal_range(input: &[u8], axis: &Axis, alpha: bool, row: &mut [i16], start: usize) {
    for (j, pixel) in row.chunks_exact_mut(4).enumerate() {
        let i = start + j;
        let span = &axis.spans[i];
        let src = &input[4 * span.start..4 * span.end];
        let taps = axis.taps(i);
        if alpha {
            // Keep extra precision through both passes. Premultiplying
            // prevents invisible RGB values from tinting the result.
            let sum = rgba_dot(src, taps);
            for c in 0..4 {
                pixel[c] = ((sum[c] + 32768) >> 16) as i16;
            }
        } else {
            let sum = rgb_dot(src, taps);
            for c in 0..4 {
                pixel[c] = ((sum[c] + 128) >> 8) as i16;
            }
        }
    }
}

// Fuse both passes for the common 128 -> 64 and 256 -> 128 reductions.
// A Q14 pair has weights [8192, 8192]. Keep the horizontal rounding
// before averaging vertically, even for fully opaque RGBA sources.
fn half_area_scalar(top: &[u8], bottom: &[u8], dest: &mut [u8]) {
    for ((p, q), pixel) in top
        .chunks_exact(8)
        .zip(bottom.chunks_exact(8))
        .zip(dest.chunks_exact_mut(4))
    {
        let (a, b, c, d) = (p[3] as u32, p[7] as u32, q[3] as u32, q[7] as u32);
        let alpha = a + b + c + d;
        if alpha == 0 {
            pixel.fill(0);
            continue;
        }
        if alpha == 1020 {
            for i in 0..3 {
                let u = (255 * (p[i] as u32 + p[4 + i] as u32) + 4) >> 3;
                let v = (255 * (q[i] as u32 + q[4 + i] as u32) + 4) >> 3;
                pixel[i] = ((4 * ((u + v + 1) >> 1) + 127) / 255) as u8;
            }
        } else {
            for i in 0..3 {
                let u = (a * p[i] as u32 + b * p[4 + i] as u32 + 4) >> 3;
                let v = (c * q[i] as u32 + d * q[4 + i] as u32 + 4) >> 3;
                pixel[i] = ((16 * ((u + v + 1) >> 1) + alpha / 2) / alpha).min(255) as u8;
            }
        }
        pixel[3] = ((alpha + 2) >> 2) as u8;
    }
}

#[cfg(all(
    feature = "half-simd",
    target_arch = "wasm32",
    target_feature = "simd128"
))]
fn half_area_row(top: &[u8], bottom: &[u8], dest: &mut [u8]) {
    use std::arch::wasm32::*;
    #[inline(always)]
    fn pair(x: v128) -> v128 {
        let x = i8x16_shuffle::<0, 4, 1, 5, 2, 6, 3, 7, 8, 12, 9, 13, 10, 14, 11, 15>(x, x);
        let s = u16x8_extadd_pairwise_u8x16(x);
        // 255*s can exceed 16 bits. Split 255 into 256 - 1
        // and round the subtraction before combining the terms.
        u16x8_sub(u16x8_shl(s, 5), u16x8_shr(u16x8_add(s, u16x8_splat(3)), 3))
    }
    debug_assert!(top.len() == bottom.len() && top.len() == 2 * dest.len());
    let rows = top.chunks(16).zip(bottom.chunks(16));
    for ((p, q), out) in rows.zip(dest.chunks_mut(8)) {
        if p.len() == 16 && q.len() == 16 && out.len() == 8 {
            // All accesses fit in these chunks, including an unaligned tail.
            let a = unsafe { v128_load(p.as_ptr().cast()) };
            let b = unsafe { v128_load(q.as_ptr().cast()) };
            let alpha = u32x4_splat(0xff000000);
            if i32x4_all_true(i32x4_eq(v128_and(v128_and(a, b), alpha), alpha)) {
                let avg = u16x8_avgr(pair(a), pair(b));
                // floor(n/255) = (n + 1 + ((n+1) >> 8)) >> 8 for n <= 65151.
                let n = u16x8_add(u16x8_shl(avg, 2), u16x8_splat(128));
                let v = u16x8_shr(u16x8_add(n, u16x8_shr(n, 8)), 8);
                let bytes = u8x16_narrow_i16x8(v, v);
                unsafe { v128_store64_lane::<0>(bytes, out.as_mut_ptr().cast()) };
                continue;
            }
            if !v128_any_true(v128_and(v128_or(a, b), alpha)) {
                out.fill(0);
                continue;
            }
        }
        half_area_scalar(p, q, out);
    }
}

#[cfg(not(all(
    feature = "half-simd",
    target_arch = "wasm32",
    target_feature = "simd128"
)))]
use half_area_scalar as half_area_row;

enum Kernel {
    Lanczos([usize; 2]),
    Area,
    Grid,
}

struct Filter {
    x: Axis,
    y: Axis,
    width: usize,
    height: usize,
    out_w: usize,
    out_h: usize,
    orientation: u8,
    alpha: bool,
    same_size: bool,
    half_area: bool,
    window: Vec<i16>,
    rows: usize,
    sums: Vec<i32>,
    received: usize,
    emitted: usize,
}

impl Filter {
    fn new(
        width: usize,
        height: usize,
        out_w: usize,
        out_h: usize,
        orientation: u8,
        alpha: bool,
        kernel: Kernel,
    ) -> Option<Self> {
        let padding = match kernel {
            Kernel::Lanczos(pad) => pad,
            Kernel::Area | Kernel::Grid => [0, 0],
        };
        // The proxy can process a 4096-square PNG a row at a time.
        // The 64 MiB build also admits the client's larger size buckets.
        // Keep the narrow limits for the 16 MiB adapter.
        let max_edge = if cfg!(feature = "wide") { 1024 } else { 256 };
        let streaming_area = matches!(kernel, Kernel::Area)
            && orientation == 1
            && width <= 4096
            && height <= 4096
            && out_w <= max_edge
            && out_h <= max_edge;
        if width > 8192
            || height > 8192
            || (width * height > 12_000_000 && !streaming_area)
            || out_w == 0
            || out_h == 0
            || out_w > width
            || out_h > height
            || !(1..=8).contains(&orientation)
            || padding[0] > 7
            || padding[1] > 7
        {
            return None;
        }
        let same_size = width == out_w && height == out_h && padding == [0, 0];
        let (x, y) = if same_size {
            (Axis::default(), Axis::default())
        } else if matches!(kernel, Kernel::Area | Kernel::Grid) {
            let grid = matches!(kernel, Kernel::Grid);
            (
                Axis::area(width, out_w, grid),
                Axis::area(height, out_h, grid),
            )
        } else {
            (
                Axis::new(width, out_w, padding[0]),
                Axis::new(height, out_h, padding[1]),
            )
        };
        let rows = y.spans.iter().map(|s| s.end - s.start).max().unwrap_or(0);
        Some(Self {
            x,
            y,
            width,
            height,
            out_w,
            out_h,
            orientation,
            alpha,
            same_size,
            half_area: !cfg!(feature = "scalar")
                && alpha
                && orientation == 1
                && matches!(kernel, Kernel::Area | Kernel::Grid)
                && width == 2 * out_w
                && height == 2 * out_h,
            rows,
            window: vec![0; rows * out_w * 4],
            sums: vec![0; if same_size { 0 } else { out_w * 4 }],
            received: 0,
            emitted: 0,
        })
    }

    // GIF blending/disposal can change only part of a canvas. Start with
    // the first affected output footprint, including source rows outside
    // the dirty strip that still contribute to its filtered edge.
    fn frame(&mut self, input: &[u8], output: &mut [u8], top: usize, bottom: usize) {
        let first = self.y.spans.partition_point(|s| s.end <= top);
        let end = self.y.spans.partition_point(|s| s.start < bottom);
        if first >= end {
            return;
        }
        self.received = self.y.spans[first].start;
        self.emitted = first;
        let rows = self.y.spans[end - 1].end;
        let stride = self.width * 4;
        if self.half_area {
            let pairs = input[stride * self.received..stride * rows].chunks_exact(2 * stride);
            let out = output[4 * self.out_w * first..4 * self.out_w * end]
                .chunks_exact_mut(4 * self.out_w);
            for (src, dst) in pairs.zip(out) {
                let (top, bottom) = src.split_at(stride);
                half_area_row(top, bottom, dst);
            }
            self.received = rows;
            self.emitted = end;
            return;
        }
        for row in input[stride * self.received..stride * rows].chunks_exact(stride) {
            self.push(row, output);
        }
    }

    fn push(&mut self, row: &[u8], output: &mut [u8]) {
        let n = self.out_w * 4;
        if self.same_size {
            if self.orientation == 1 {
                output[self.emitted * n..(self.emitted + 1) * n].copy_from_slice(row);
            } else {
                for (x, pixel) in row.chunks_exact(4).enumerate() {
                    let offset = self.destination(x);
                    output[offset..offset + 4].copy_from_slice(pixel);
                }
            }
            self.received += 1;
            self.emitted += 1;
            return;
        }
        let first = (self.received % self.rows) * n;
        horizontal(row, &self.x, self.alpha, &mut self.window[first..first + n]);
        self.received += 1;
        while self.emitted < self.out_h && self.y.spans[self.emitted].end <= self.received {
            self.emit(output);
            self.emitted += 1;
        }
    }

    fn destination(&self, x: usize) -> usize {
        let y = self.emitted;
        let (w, h) = (self.out_w, self.out_h);
        let index = match self.orientation {
            2 => y * w + (w - 1 - x),
            3 => (h - 1 - y) * w + (w - 1 - x),
            4 => (h - 1 - y) * w + x,
            5 => x * h + y,
            6 => x * h + (h - 1 - y),
            7 => (w - 1 - x) * h + (h - 1 - y),
            8 => (w - 1 - x) * h + y,
            _ => y * w + x,
        };
        index * 4
    }

    fn emit(&mut self, output: &mut [u8]) {
        let span = &self.y.spans[self.emitted];
        self.sums.fill(0);
        for (j, &k) in self.y.taps(self.emitted).iter().enumerate() {
            let first = ((span.start + j) % self.rows) * self.sums.len();
            let row = &self.window[first..first + self.sums.len()];
            for (total, &v) in self.sums.iter_mut().zip(row) {
                *total += i32::from(k) * i32::from(v);
            }
        }
        #[cfg(all(
            target_arch = "wasm32",
            target_feature = "simd128",
            not(feature = "scalar")
        ))]
        if !self.alpha && self.orientation == 1 && self.out_w % 4 == 0 {
            use std::arch::wasm32::*;
            let start = self.emitted * self.sums.len();
            let dst = &mut output[start..start + self.sums.len()];
            for (sums, dest) in self.sums.chunks_exact(16).zip(dst.chunks_exact_mut(16)) {
                // Four complete pixels. Signed narrowing keeps negative
                // lobes negative until the final unsigned saturation.
                let load = |offset| {
                    let x = unsafe { v128_load(sums.as_ptr().add(offset).cast()) };
                    i32x4_shr(i32x4_add(x, i32x4_splat(1 << 19)), 20)
                };
                let lo = i16x8_narrow_i32x4(load(0), load(4));
                let hi = i16x8_narrow_i32x4(load(8), load(12));
                let pixels = v128_or(u8x16_narrow_i16x8(lo, hi), i32x4_splat(-16777216));
                unsafe { v128_store(dest.as_mut_ptr().cast(), pixels) };
            }
            return;
        }
        for (i, sums) in self.sums.chunks_exact(4).enumerate() {
            let offset = self.destination(i);
            let dest = &mut output[offset..offset + 4];
            if self.alpha {
                let a = (sums[3] + 8192) >> 14;
                if a <= 0 {
                    dest.fill(0);
                    continue;
                }
                // Avoid three variable divisions on fully opaque pixels.
                if a == 255 * 64 {
                    for c in 0..3 {
                        let v = (sums[c] + 8192) >> 14;
                        dest[c] = ((4 * v + 127) / 255).clamp(0, 255) as u8;
                    }
                    dest[3] = 255;
                    continue;
                }
                for c in 0..3 {
                    let v = (sums[c] + 8192) >> 14;
                    dest[c] = ((256 * v + a / 2) / a).clamp(0, 255) as u8;
                }
                dest[3] = ((a + 32) >> 6).min(255) as u8;
            } else {
                for c in 0..3 {
                    dest[c] = ((sums[c] + (1 << 19)) >> 20).clamp(0, 255) as u8;
                }
                dest[3] = 255;
            }
        }
    }
}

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

#[no_mangle]
extern "C" fn resize_new(
    w: usize,
    h: usize,
    tw: usize,
    th: usize,
    orientation: i32,
    alpha: i32,
    pad_x: usize,
    pad_y: usize,
    kernel: i32,
) -> *mut Filter {
    let kernel = match kernel {
        1 => Kernel::Area,
        2 => Kernel::Grid,
        _ => Kernel::Lanczos([pad_x, pad_y]),
    };
    match Filter::new(w, h, tw, th, orientation as u8, alpha != 0, kernel) {
        Some(filter) => Box::into_raw(Box::new(filter)),
        None => std::ptr::null_mut(),
    }
}

// The codec owns one input scanline and a separate, final-sized output.
// resize_new validates their dimensions before we construct slices.
#[no_mangle]
unsafe extern "C" fn resize_row(handle: *mut Filter, row: *const u8, output: *mut u8) -> i32 {
    let f = &mut *handle;
    if f.received >= f.height {
        return 0;
    }
    f.push(
        slice::from_raw_parts(row, f.width * 4),
        slice::from_raw_parts_mut(output, f.out_w * f.out_h * 4),
    );
    1
}

#[no_mangle]
unsafe extern "C" fn resize_frame(
    handle: *mut Filter,
    pixels: *const u8,
    output: *mut u8,
    top: usize,
    bottom: usize,
) -> i32 {
    let f = &mut *handle;
    if top >= bottom || bottom > f.height {
        return 0;
    }
    if f.orientation != 1 || f.same_size {
        // Disposal and blending use coded coordinates. Only a complete
        // composited canvas can take this display-oriented path.
        if top != 0 || bottom != f.height {
            return 0;
        }
        f.received = 0;
        f.emitted = 0;
        let stride = f.width * 4;
        let src = slice::from_raw_parts(pixels, stride * f.height);
        let dst = slice::from_raw_parts_mut(output, 4 * f.out_w * f.out_h);
        for row in src.chunks_exact(stride) {
            f.push(row, dst);
        }
        return 1;
    }
    f.frame(
        slice::from_raw_parts(pixels, f.width * f.height * 4),
        slice::from_raw_parts_mut(output, f.out_w * f.out_h * 4),
        top,
        bottom,
    );
    1
}

#[no_mangle]
unsafe extern "C" fn resize_free(handle: *mut Filter) {
    if !handle.is_null() {
        drop(Box::from_raw(handle));
    }
}
