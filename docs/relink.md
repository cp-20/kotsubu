# Rebuild the HEIC decoder

The npm package includes the source archives, patches, wrapper and linker
command for the separately loaded HEIC module in `dist/relink/`.
It uses libheif 1.23.7 and libde265 1.1.3 under the GNU LGPL.
The build removes libheif's optional JavaScript binding and keeps the HEVC
deblocking and SAO filters. Read `dist/THIRD_PARTY.txt` for the notices.

From `dist/relink/` on Linux with Emscripten 7.0.5, Bash, CMake, Ninja,
GNU coreutils, patch and tar available, unpack the sources and build once.

```sh
export HEIC_BUILD_DIR="$PWD/build" OUT_DIR="$PWD/new"
mkdir -p "$HEIC_BUILD_DIR"
cp archives/*.tar.gz "$HEIC_BUILD_DIR/"
bash native/complete/heic-deps.sh
```

Edit either source tree in `build/` or the wrapper in
`native/complete/heic.cpp`. Run the following to rebuild and install the
module in a writable copy of the package. Save a backup first if needed.

```sh
bash native/complete/heic-deps.sh
bash native/complete/heic-link.sh
cp new/heic.wasm new/heic.mjs ../wasm/
```

The extraction stamps keep edited trees in place. If changing the build
patches themselves, start with a new build directory and copy the original
archives there. Restart Node.js or rebuild the Worker after replacing the
module. No other codec needs to be relinked. The
[project sources](https://github.com/cp-20/kotsubu) also include the
wrapper and build scripts under `native/complete/`.
