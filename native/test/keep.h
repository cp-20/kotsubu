/* With KEEP=FOLDER, half of the random files stay there for passes.mjs. */
#pragma once
#include <emscripten.h>
#include <stddef.h>
#include <stdint.h>

EM_JS(void, keep_file, (const uint8_t *data, size_t size), {
	if (!process.env.KEEP)
		return;
	const bytes = HEAPU8.slice(data, data + size), name = require("node:crypto").createHash("sha256").update(bytes).digest("hex").slice(0, 16);
	if (name < "8")
		require("node:fs").writeFileSync(process.env.KEEP + "/" + name, bytes);
})
