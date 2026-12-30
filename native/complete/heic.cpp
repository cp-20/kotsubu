// The input is borrowed until heic_release. Read the post-transform
// interleaved plane, not the encoded grid dimensions.
#include <emscripten.h>
#include <libheif/heif.h>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <memory>

struct Decoded {
    heif_image* image;
    const uint8_t* pixels;  // RGBA, without gaps between the rows
    uint32_t width, height;
    // What the colors mean: an ICC profile, or the numbers of the primary colors and the curve in ITU-T H.273
    uint8_t* colors;
    uint32_t colors_size;
};
constexpr unsigned max_pixels = 4u << 20;
static bool fits(unsigned w, unsigned h) {
    return w && w <= 8192 && h && h <= 8192 && w * h <= max_pixels;
}

// A 'prem' reference means that the color samples already include alpha.
// The resizer and encoders take straight RGBA. Lossy samples can exceed alpha.
static void straighten(uint8_t* rgba, uint32_t pixels) {
    for (uint32_t i = 0; i < pixels; i++, rgba += 4) {
        const unsigned a = rgba[3];
        if (a && a < 255)
            for (int c = 0; c < 3; c++)
                rgba[c] = rgba[c] >= a ? 255 : (rgba[c] * 255 + a / 2) / a;
    }
}

static int status_of(const heif_error& error) {
    switch (error.code) {
    case heif_error_Ok:
        return 0;
    case heif_error_Memory_allocation_error:
        return 413;
    case heif_error_Unsupported_feature:
    case heif_error_Unsupported_filetype:
        return 415;
    default:
        return error.subcode == heif_suberror_Security_limit_exceeded ? 413 : 422;
    }
}

static int read_colors(const heif_image_handle* handle, Decoded* out) {
    const size_t size = heif_image_handle_get_raw_color_profile_size(handle);
    heif_color_profile_nclx* numbers = nullptr;
    if (!size && heif_image_handle_get_nclx_color_profile(handle, &numbers).code != heif_error_Ok) return 0;
    out->colors_size = size ? size : 2;
    out->colors = static_cast<uint8_t*>(std::malloc(out->colors_size));
    if (out->colors && size) {
        if (heif_image_handle_get_raw_color_profile(handle, out->colors).code != heif_error_Ok) out->colors_size = 0;
    } else if (out->colors) {
        out->colors[0] = numbers->color_primaries;
        out->colors[1] = numbers->transfer_characteristics;
    }
    if (numbers) heif_nclx_color_profile_free(numbers);
    return out->colors ? 0 : 413;
}

extern "C" EMSCRIPTEN_KEEPALIVE
int heic_read(const uint8_t* data, size_t size, Decoded* out) try {
    std::unique_ptr<heif_context, decltype(&heif_context_free)> ctxt(
        heif_context_alloc(), heif_context_free);
    if (!ctxt) return 413;
    auto* limits = heif_context_get_security_limits(ctxt.get());
    limits->max_image_size_pixels = max_pixels;
    limits->max_total_memory = 40u << 20;
    limits->max_memory_block_size = 20u << 20;
    if (int status = status_of(heif_context_read_from_memory_without_copy(ctxt.get(), data, size, nullptr)))
        return status;
    heif_image_handle* handle = nullptr;
    if (int status = status_of(heif_context_get_primary_image_handle(ctxt.get(), &handle))) return status;
    std::unique_ptr<heif_image_handle, decltype(&heif_image_handle_release)> primary(
        handle, heif_image_handle_release);
    if (!fits(heif_image_handle_get_width(handle), heif_image_handle_get_height(handle)))
        return 413;
    if (int status = status_of(heif_decode_image(handle, &out->image, heif_colorspace_RGB,
            heif_chroma_interleaved_RGBA, nullptr))) return status;
    auto* img = out->image;
    out->width = heif_image_get_width(img, heif_channel_interleaved);
    out->height = heif_image_get_height(img, heif_channel_interleaved);
    if (!fits(out->width, out->height)) return 413;
    size_t stride;
    uint8_t* plane = heif_image_get_plane2(img, heif_channel_interleaved, &stride);
    const size_t row = 4 * out->width;
    if (!plane || stride < row) return 422;
    for (uint32_t y = 1; y < out->height; y++)
        std::memmove(plane + y * row, plane + y * stride, row);
    if (heif_image_handle_is_premultiplied_alpha(handle))
        straighten(plane, out->width * out->height);
    out->pixels = plane;
    return read_colors(handle, out);
} catch (std::bad_alloc&) {
    return 413;
} catch (...) {
    return 422;
}

extern "C" EMSCRIPTEN_KEEPALIVE
void heic_release(Decoded* out) {
    if (out->image) heif_image_release(out->image);
    std::free(out->colors);
}
