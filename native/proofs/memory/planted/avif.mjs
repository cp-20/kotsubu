// Changes to the AVIF wrapper for ../planted.mjs
import { calls, value } from "./reasons.mjs";

export default [
    ["a decoder out of memory reports a bad file", "complete/avif.c", "status_of", "case AVIF_RESULT_OUT_OF_MEMORY:\n\t\treturn 413;", "case AVIF_RESULT_OUT_OF_MEMORY:\n\t\treturn 422;", value],
    ["close leaves the reader allocated", "complete/avif.c", "av_close", "free(r);", "", value],
    ["a partial read keeps the rotation buffer", "complete/avif.c", "av_close", "free(r->scratch);", "", value],
    ["the decoder gets one byte past the file", "complete/avif.c", "open_reader", "avifDecoderSetIOMemory(d, data, size)", "avifDecoderSetIOMemory(d, data, size + 1)", "the file is in memory"],
    ["the rotated frame is one pixel short", "complete/avif.c", "open_reader", "malloc(r->width * r->height * 4);", "malloc((r->width * r->height - 1) * 4);", value],
    ["the rotation buffer has only the space of the crop", "complete/avif.c", "open_reader", "r->scratch = malloc(im->width * im->height * 4);", "r->scratch = malloc(r->width * r->height * 4);", value],
    ["the frame has no status when the reader fails", "complete/avif.c", "av_open", "frame->width = status;", "frame->width = 0;", value],
    ["the crop borrows a row past its lower edge", "complete/avif.c", "av_offset", "line_start(y + top, h, w)", "line_start(y + top + 1, h, w)", calls("line_start")],
    ["the crop reaches one column too far", "complete/avif.c", "orient", "a + r->crop.x), 4);", "a + r->crop.x + 1), 4);", "memcpy source region readable"],
    ["a failed decoder can announce a frame with no image", "complete/avif.c", "av_next", "int status = status_of(avifDecoderNextImage(d));\n\tif (status)\n\t\treturn status;", "int status = status_of(avifDecoderNextImage(d));\n\tif (status)\n\t\treturn 0;", value],
    ["a new image may have more rows than the first", "complete/avif.c", "av_next", " || d->image->height != r->coded_h", "", "all RGBA rows fit in the buffer"],
    ["a frame uses the output width as its input stride", "complete/avif.c", "av_next", "rgb.rowBytes = 4 * r->coded_w;", "rgb.rowBytes = 4 * r->width;", "the RGBA rows have the requested size"],
    ["close keeps the writer", "complete/avif.c", "av_writer_close", "free(s);", "", value],
    ["the finished output lives past close", "complete/avif.c", "av_writer_close", "avifRWDataFree(&s->data);", "", value],
    ["one column does not need a new block", "complete/avif.c", "padded", "(side + 63) & ~63", "(side + 62) & ~63", value],
    ["the writer forgets the alpha plane", "complete/avif.c", "av_writer", "s->pixels = malloc(w * h * 4);", "s->pixels = malloc(w * h * 3);", value],
    ["the caller gets the second pixel", "complete/avif.c", "av_pixels", "return s->pixels;", "return s->pixels ? s->pixels + 4 : NULL;", value],
    ["the last frame leaves its address available", "complete/avif.c", "av_push", "s->pixels = NULL;", "", value],
    ["rows in the writer are one byte short", "complete/avif.c", "av_push", "rgb.rowBytes = s->image->width * 4;", "rgb.rowBytes = s->image->width * 4 - 1;", "the RGBA rows have the requested size"],
    ["an oversized file can leave the writer", "complete/avif.c", "av_finish", "s->data.size > (12u << 20)", "s->data.size > (13u << 20)", value],
];
