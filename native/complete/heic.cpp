// The input is borrowed until heic_release. Read the post-transform
// interleaved plane and its own stride, not the encoded grid dimensions.
#include <emscripten.h>
#include <libheif/heif.h>
#include <cstdint>
#include <memory>

struct Decoded {
    heif_image* image;
    const uint8_t* plane;
    size_t stride;
    uint32_t width, height;
};
constexpr unsigned max_pixels = 4u << 20;
static bool fits(unsigned w, unsigned h) {
    return w && w <= 8192 && h && h <= 8192 && w * h <= max_pixels;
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
    if (heif_context_read_from_memory_without_copy(ctxt.get(), data, size, nullptr).code)
        return 422;
    heif_image_handle* handle = nullptr;
    if (heif_context_get_primary_image_handle(ctxt.get(), &handle).code) return 422;
    std::unique_ptr<heif_image_handle, decltype(&heif_image_handle_release)> primary(
        handle, heif_image_handle_release);
    if (!fits(heif_image_handle_get_width(handle), heif_image_handle_get_height(handle)))
        return 413;
    if (heif_decode_image(handle, &out->image, heif_colorspace_RGB,
            heif_chroma_interleaved_RGBA, nullptr).code) return 422;
    auto* img = out->image;
    out->width = heif_image_get_width(img, heif_channel_interleaved);
    out->height = heif_image_get_height(img, heif_channel_interleaved);
    if (!fits(out->width, out->height)) return 413;
    out->plane = heif_image_get_plane_readonly2(img, heif_channel_interleaved, &out->stride);
    return out->plane && out->stride >= out->width * 4 ? 0 : 422;
} catch (std::bad_alloc&) {
    return 413;
} catch (...) {
    return 422;
}

extern "C" EMSCRIPTEN_KEEPALIVE
void heic_release(Decoded* out) {
    if (out->image) heif_image_release(out->image);
}
