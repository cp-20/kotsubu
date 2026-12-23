use super::*;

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
