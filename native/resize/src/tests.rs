use super::*;

fn resize(
    w: usize,
    h: usize,
    tw: usize,
    th: usize,
    orientation: u8,
    alpha: bool,
    input: &[u8],
) -> Vec<u8> {
    let mut filter =
        Filter::new(w, h, tw, th, orientation, alpha, Kernel::Lanczos([0, 0])).unwrap();
    let mut output = vec![0; tw * th * 4];
    for row in input.chunks_exact(w * 4) {
        filter.push(row, &mut output);
    }
    assert_eq!(filter.emitted, th);
    output
}

#[test]
fn large_rasters_require_small_streaming_area_outputs() {
    assert!(Filter::new(4096, 4096, 64, 64, 1, true, Kernel::Area).is_some());
    assert!(Filter::new(3969, 3969, 256, 256, 1, true, Kernel::Area).is_some());
    assert!(Filter::new(4097, 4096, 64, 64, 1, true, Kernel::Area).is_none());
    let side = if cfg!(feature = "wide") { 1024 } else { 256 };
    assert!(Filter::new(3969, 3969, side, side, 1, true, Kernel::Area).is_some());
    assert!(Filter::new(4096, 4096, side + 1, side, 1, true, Kernel::Area).is_none());
    assert!(Filter::new(4096, 4096, 64, 64, 1, true, Kernel::Lanczos([0, 0])).is_none());
}

#[test]
fn premultiplied_pairs_match_scalar_multiplication() {
    let mut data = [0; 4 * 256];
    for (i, p) in data.chunks_exact_mut(4).enumerate() {
        p.copy_from_slice(&[(i * 251) as u8, 255 - i as u8, 255, i as u8]);
    }
    for w in [1, 2, 3, 7, 13, 32, 127, 128, 129, 255] {
        for axis in [
            Axis::area(256, w, false),
            Axis::area(256, w, true),
            Axis::new(256, w, 0),
        ] {
            let mut actual = vec![0; w * 4];
            horizontal(&data, &axis, true, &mut actual);
            for i in 0..w {
                let mut sums = [32768i64; 4];
                for (j, &k) in axis.taps(i).iter().enumerate() {
                    let p = &data[(axis.spans[i].start + j) * 4..];
                    for c in 0..4 {
                        let value = if c == 3 { 256 } else { i64::from(p[c]) };
                        sums[c] += i64::from(p[3]) * i64::from(k) * value;
                    }
                }
                assert_eq!(actual[4 * i..4 * i + 4], sums.map(|s| (s >> 16) as i16));
            }
        }
    }
}

#[test]
fn palette_samples_preserve_flat_colors_and_reflection_symmetry() {
    let a = Axis::area(8, 3, true);
    assert_eq!(a.taps(0), [8192, 4096, 4096]);
    assert_eq!(a.taps(1), [0, 8192, 8192, 0]);
    for (src, dst) in [(128, 48), (73, 13), (256, 127), (256, 64), (7, 5)] {
        let a = Axis::area(src, dst, true);
        for i in 0..dst {
            let rev = a.taps(dst - 1 - i);
            assert!(a
                .taps(i)
                .iter()
                .zip(rev.iter().rev())
                .all(|(x, y)| x.abs_diff(*y) <= 1));
            assert_eq!(a.taps(i).iter().map(|&x| i32::from(x)).sum::<i32>(), 16384);
        }
    }
}

#[test]
fn area_integrates_fractional_pixels_without_ringing() {
    let a = Axis::area(8, 3, false);
    assert_eq!(a.taps(0), [6144, 6144, 4096]);
    assert_eq!(a.taps(1), [2048, 6144, 6144, 2048]);
    assert_eq!(a.taps(2), [4096, 6144, 6144]);
    for (w, dst) in [(128, 48), (13, 12), (257, 1), (8192, 23)] {
        let a = Axis::area(w, dst, false);
        for i in 0..dst {
            assert!(a.taps(i).iter().all(|&x| x >= 0));
            assert_eq!(a.taps(i).iter().map(|&x| i32::from(x)).sum::<i32>(), 16384);
        }
    }
}

#[test]
fn animation_reuses_the_ring_without_carrying_pixels_between_frames() {
    for kernel in [Kernel::Lanczos([0, 0]), Kernel::Area, Kernel::Grid] {
        let mut filter = Filter::new(17, 23, 7, 9, 1, true, kernel).unwrap();
        let mut dest = vec![0; 7 * 9 * 4];
        for color in [[240, 70, 30, 255], [0, 0, 0, 0], [26, 21, 186, 127]] {
            filter.frame(&color.repeat(17 * 23), &mut dest, 0, 23);
            assert_eq!(dest, color.repeat(7 * 9));
        }
    }
}

#[test]
fn composited_frames_apply_orientation_after_resampling() {
    let (w, h) = (23, 17);
    for (tw, th) in [(23, 17), (13, 9), (5, 11), (1, 1)] {
        for orientation in 2..=8 {
            let mut filter = Filter::new(w, h, tw, th, orientation, true, Kernel::Area).unwrap();
            let mut out = vec![0; tw * th * 4];
            for seed in [3usize, 13, 77] {
                let input: Vec<u8> = (0..4 * w * h).map(|i| (i * seed) as u8).collect();
                let mut flat = vec![0; tw * th * 4];
                let mut reference = Filter::new(w, h, tw, th, 1, true, Kernel::Area).unwrap();
                for row in input.chunks_exact(4 * w) {
                    reference.push(row, &mut flat);
                }
                let expected = resize(tw, th, tw, th, orientation, true, &flat);
                unsafe {
                    assert_eq!(
                        resize_frame(&mut filter, input.as_ptr(), out.as_mut_ptr(), 1, h),
                        0
                    );
                    assert_eq!(
                        resize_frame(&mut filter, input.as_ptr(), out.as_mut_ptr(), 0, h),
                        1
                    );
                }
                assert_eq!(out, expected);
            }
        }
    }
}

#[test]
fn changed_strips_match_full_frame_including_filter_overlap() {
    for (w, h, tw, th) in [
        (37, 127, 16, 35),
        (23, 25, 22, 24),
        (17, 61, 5, 1),
        (34, 40, 17, 20),
    ] {
        for grid in [false, true] {
            let filter = || {
                Filter::new(
                    w,
                    h,
                    tw,
                    th,
                    1,
                    true,
                    if grid { Kernel::Grid } else { Kernel::Area },
                )
                .unwrap()
            };
            let mut partial = filter();
            let mut full = filter();
            let mut src = vec![0u8; 4 * w * h];
            let mut actual = vec![0; 4 * tw * th];
            let mut expected = actual.clone();
            for (a, b) in [(0, h), (2, 3), (0, 1), (h - 1, h), (4, h - 3), (5, 12)] {
                for (i, byte) in src[4 * w * a..4 * w * b].iter_mut().enumerate() {
                    *byte = byte.wrapping_add((37 * i + i / 11 + b) as u8);
                }
                partial.frame(&src, &mut actual, a, b);
                full.frame(&src, &mut expected, 0, h);
                assert_eq!(actual, expected);
            }
        }
    }
}

#[test]
fn half_area_preserves_both_rounding_steps_with_alpha() {
    for w in [2, 4, 6, 16, 34, 256] {
        let h = 128;
        let mut src = vec![0; 4 * w * h];
        let mut seed = 9149u32;
        for alpha in [Some(255), Some(0), Some(1), None] {
            for px in src.chunks_exact_mut(4) {
                seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                px.copy_from_slice(&seed.to_le_bytes());
                if let Some(a) = alpha {
                    px[3] = a;
                }
            }
            let filter = || Filter::new(w, h, w / 2, h / 2, 1, true, Kernel::Area).unwrap();
            let mut reference = filter();
            let mut expected = vec![0; w * h];
            for row in src.chunks_exact(4 * w) {
                reference.push(row, &mut expected);
            }
            let mut actual = vec![0; w * h];
            filter().frame(&src, &mut actual, 0, h);
            assert_eq!(actual, expected);
        }
    }
}

#[test]
fn scaled_jpeg_uses_fractional_source_extent() {
    // 231 samples decoded at half scale produce 116 samples. The final
    // sample covers half a pixel of padding. An interior linear ramp must
    // still map to the position given by the original, unpadded extent.
    let axis = Axis::new(116, 96, 4);
    for x in 4..92 {
        let center = (x as f64 + 0.5) * 115.5 / 96.0 - 0.5;
        let span = &axis.spans[x];
        let value = axis
            .taps(x)
            .iter()
            .enumerate()
            .map(|(i, k)| (i + span.start) as f64 * f64::from(*k) / 16384.0)
            .sum::<f64>();
        assert!((center - value).abs() < 0.03);
    }
}

#[test]
fn integer_scale_shares_only_identical_lanczos_phases() {
    for step in [2, 3, 4, 8, 16] {
        let plan = Axis::new(128 * step, 128, 0);
        assert!(plan.weights.len() <= 7 * (6 * step + 1));
        assert_eq!(plan.spans[4].offset, plan.spans[124].offset);
        assert_ne!(plan.spans[0].offset, plan.spans[1].offset);
        assert_ne!(plan.spans[125].offset, plan.spans[127].offset);
    }
}

#[test]
fn coefficients_have_unit_gain_and_cover_last_pixel() {
    for width in [1, 2, 3, 8, 17, 97, 1025, 8192] {
        for target in [1, 2, 7, 8, 73, 1024, width] {
            if target > width {
                continue;
            }
            let plan = Axis::new(width, target, 0);
            assert_eq!(plan.spans.len(), target);
            assert_eq!(plan.spans[0].start, 0);
            assert_eq!(plan.spans.last().unwrap().end, width);
            for (i, s) in plan.spans.iter().enumerate() {
                assert!(s.start < s.end && s.end <= width);
                assert_eq!(
                    plan.taps(i).iter().map(|&v| i32::from(v)).sum::<i32>(),
                    1 << 14
                );
            }
        }
    }
}

#[test]
fn flat_fields_and_odd_edges() {
    for (w, h, tw, th) in [
        (1, 1, 1, 1),
        (3, 9, 1, 4),
        (511, 1, 5, 1),
        (7, 65, 4, 32),
        (67, 57, 64, 55),
        (1, 677, 1, 2),
    ] {
        for color in [[0, 1, 2, 255], [255, 255, 255, 255], [92, 116, 234, 127]] {
            let output = resize(w, h, tw, th, 1, color[3] != 255, &color.repeat(w * h));
            assert_eq!(output, color.repeat(tw * th));
        }
    }
}

#[test]
fn hidden_colors_do_not_bleed_into_a_thumbnail() {
    let data = [255, 0, 0, 0, 0, 0, 255, 255];
    assert_eq!(resize(2, 1, 1, 1, 1, true, &data), [0, 0, 255, 128]);
}

#[test]
fn all_orientations() {
    let src = [1, 2, 3, 4, 5, 6].map(|x| [x, 0, 0, 255]).concat();
    for (i, expected) in [
        [1, 2, 3, 4, 5, 6],
        [3, 2, 1, 6, 5, 4],
        [6, 5, 4, 3, 2, 1],
        [4, 5, 6, 1, 2, 3],
        [1, 4, 2, 5, 3, 6],
        [4, 1, 5, 2, 6, 3],
        [6, 3, 5, 2, 4, 1],
        [3, 6, 2, 5, 1, 4],
    ]
    .iter()
    .enumerate()
    {
        let output = resize(3, 2, 3, 2, i as u8 + 1, false, &src);
        assert_eq!(
            output.iter().step_by(4).copied().collect::<Vec<_>>(),
            expected
        );
    }
}

#[test]
fn exif_byte_order_and_partial_headers() {
    let little = b"Exif\0\0II*\0\x08\0\0\0\x01\0\x12\x01\x03\0\x01\0\0\0\x06\0\0\0";
    let big = b"MM\0*\0\0\0\x08\0\x01\x01\x12\0\x03\0\0\0\x01\0\x08\0\0";
    assert_eq!(orientation(little), Some(6));
    assert_eq!(orientation(big), Some(8));
    for len in 0..little.len() {
        assert_eq!(orientation(&little[..len]), None);
    }
    assert_eq!(orientation(b"MM\0*\xff\xff\xff\xff"), None);
}
