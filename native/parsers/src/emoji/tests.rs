use super::*;

fn example(body: &str) -> Option<Vec<u8>> {
    let svg =
        format!("<svg xmlns=\"http://www.w3.org/2000/svg\" viewBox=\"0 0 36 36\">{body}</svg>");
    let mut data = vec![0; 64 * 64 * 4];
    render(&svg, &mut data, 64)?;
    Some(data)
}

#[test]
fn compositing_and_coordinate_system() {
    let pixels = example(
        r##"
      <path fill="#F00" d="M0 0L18 0V36H0Z"/>
      <circle cx="18" cy="18" r="10" fill="#0000ff"/>
      <ellipse cx="18" cy="18" rx="5" ry="2" fill="#008844"/>
    "##,
    )
    .unwrap();
    let at = |x: usize, y: usize| &pixels[4 * (x + 64 * y)..][..4];
    assert_eq!(at(0, 0), [0, 0, 255, 255]);
    assert_eq!(at(32, 38), [255, 0, 0, 255]);
    assert_eq!(at(32, 32), [68, 136, 0, 255]);
    assert_eq!(at(63, 63), [0, 0, 0, 0]);
    assert!(pixels.chunks_exact(4).any(|p| (1..255).contains(&p[3])));
}

#[test]
fn smooth_controls_reset_after_lines_and_reflect_on_repeated_arguments() {
    let smooth = example(r#"<path d="M1 1L4 5s4 8 8 4 4 2 8 1L15 32Z"/>"#).unwrap();
    let direct = example(r#"<path d="M1 1L4 5C4 5 8 13 12 9C16 5 16 11 20 10L15 32Z"/>"#).unwrap();
    assert_eq!(
        smooth.iter().zip(direct).filter(|(x, y)| **x != *y).count(),
        0
    );
}

#[test]
fn supported_paths_and_winding() {
    let data = example(
        r##"<g fill="#abcdef"><path fill-rule="evenodd"
        d="M0,0H36V36H0Z M12,12H24V24H12Z"/></g>"##,
    )
    .unwrap();
    assert_eq!(data[..4], [239, 205, 171, 255]);
    assert_eq!(data[4 * (32 * 64 + 32) + 3], 0);
    assert!(example(r#"<path d="M0,0 Q1,3 5,5 C6,3 4,0 2,1 Z"/>"#).is_some());
}

#[test]
fn transforms_nest_and_keep_their_order() {
    for (moved, plain) in [
        (
            r#"<ellipse transform="rotate(90 18 18)" cx="18" cy="14" rx="12" ry="5"/>"#,
            r#"<ellipse cx="22" cy="18" rx="5" ry="12"/>"#,
        ),
        (
            r#"<g transform="translate(4 6)"><path transform="scale(2 3)" d="M1 1H5V6H1Z"/></g>"#,
            r#"<path d="M6 9H14V24H6Z"/>"#,
        ),
        (
            r#"<rect transform="matrix(1 0 0 -1 0 36)" x="2" y="3" width="9" height="4"/>"#,
            r#"<rect x="2" y="29" width="9" height="4"/>"#,
        ),
    ] {
        let (a, b) = (example(moved).unwrap(), example(plain).unwrap());
        let worst = a.iter().zip(&b).map(|(x, y)| x.abs_diff(*y)).max();
        assert!(worst <= Some(32), "{moved}: {worst:?}");
        let sum = |v: &[u8]| v.iter().map(|x| *x as i64).sum::<i64>();
        assert!((sum(&a) - sum(&b)).abs() * 200 < sum(&b), "{moved}");
    }
}

#[test]
fn opacities_of_shapes_and_fills() {
    let at = |body: &str| example(body).unwrap()[..4].to_vec();
    let whole = r#"d="M0 0H36V36H0Z""#;
    assert_eq!(
        at(&format!(r##"<path fill="#0ff" opacity=".5" {whole}/>"##)),
        [255, 255, 0, 128]
    );
    // The opacity of a fill is inherited, the one of an element is not.
    assert_eq!(
        at(&format!(
            r#"<g fill-opacity=".5"><path fill="red" opacity="0.4" {whole}/></g>"#
        )),
        [0, 0, 255, 51]
    );
    assert_eq!(
        at(&format!(
            r#"<path fill="white" {whole}/><path fill="navy" fill-opacity="50e-2" {whole}/>"#
        )),
        [191, 127, 127, 255]
    );
    assert_eq!(
        at(&format!(r#"<path {whole}/><path fill="none" {whole}/>"#)),
        [0, 0, 0, 255]
    );
}

#[test]
fn decline_unsupported_geometry_and_styles() {
    for input in [
        r#"<path d="M 0,0!" />"#,
        r#"<circle r="-1"/>"#,
        r#"<path d="M1e20,5L12,20"/>"#,
        r#"<path d="M0 0H10V10Z" fill="url(#a)"/>"#,
        r#"<text>abc</text>"#,
        r#"<image href="foo"/>"#,
        r#"<path style="stroke: red" d="M2,2H8"/>"#,
        r#"<path d="M0 0L18 18Z" stroke="red"/>"#,
        r#"<path d="M0 0H10V10Z" fill="currentColor"/>"#,
        r##"<path d="M0 0H10V10Z" fill="#00ff0080"/>"##,
        r#"<path d="M0 0H10V10Z" opacity="NaN"/>"#,
        r#"<path d="M0 0H10V10Z" opacity="50%"/>"#,
        r#"<path d="M0 0H10V10Z" transform="rotate(4"/>"#,
        r#"<path d="M0 0H10V10Z" transform="scale(90)"/>"#,
        r#"<path d="M0 0H10V10Z" clip-path="url(#a)"/>"#,
        r#"<path d="M5 5L9 9"></g>"#,
        r#"<g opacity="0.2"><path d="M0 0H12V12Z"/></g>"#,
    ] {
        assert!(example(input).is_none(), "accepted {input}");
    }
    let mut data = vec![0; 64 * 64 * 4];
    for svg in [
        r#"<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 36 72"></svg>"#,
        r#"<svg viewBox="0 0 36 36"><circle r="5"/></svg>"#,
        r#"<svg viewBox="0 0 36 36" width="60" height="60"></svg>"#,
    ] {
        assert!(render(svg, &mut data, 64).is_none());
    }
}
