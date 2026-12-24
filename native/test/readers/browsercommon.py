"""What Chromium shows, as another decoder that knows all features.

Give the path of its program in CHROMIUM, for example the one that Playwright installs.
Without it, tests leave out this comparison."""
import base64
import json
import os
import subprocess
import tempfile
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

import numpy as np

CHROMIUM = os.environ.get("CHROMIUM")
# The page decodes each file, and sends back the frames.
PAGE = """<!doctype html><script type="module">
const [type, files] = %s, results = [];
const text = bytes => btoa(Array.from(bytes, b => String.fromCharCode(b)).join(""));
for (const file of files) {
    const data = Uint8Array.from(atob(file), c => c.charCodeAt(0));
    const decoder = new ImageDecoder({ data, type, colorSpaceConversion: "none" });
    try {
        await Promise.all([decoder.tracks.ready, decoder.completed]);
        const { frameCount, repetitionCount } = decoder.tracks.selectedTrack, frames = [];
        for (let frameIndex = 0; frameIndex < frameCount; frameIndex++) {
            const { image } = await decoder.decode({ frameIndex });
            const pixels = new Uint8Array(image.allocationSize({ format: "RGBA" }));
            await image.copyTo(pixels, { format: "RGBA" });
            frames.push([image.codedHeight, image.codedWidth, text(pixels), image.duration / 1000]);
            image.close();
        }
        results.push({ frames, plays: repetitionCount === Infinity ? 0 : repetitionCount + 1 });
    } catch (error) {
        results.push({ error: String(error) });
    }
    decoder.close();
}
await fetch("/", { method: "POST", body: JSON.stringify(results) });
</script>"""


def chromium(files, type="image/png"):
    """For each file `frames`, `times` in milliseconds and `plays`, or `error`. The colors of the frames are straight,
    but they were multiplied with alpha and rounded before."""
    page = (PAGE % json.dumps([type, [base64.b64encode(f).decode() for f in files]])).encode()
    answer, done = [], threading.Event()

    class Handler(BaseHTTPRequestHandler):
        def do_GET(self):
            self.send_response(200)
            self.send_header("Content-Type", "text/html")
            self.end_headers()
            self.wfile.write(page)

        def do_POST(self):
            answer.append(self.rfile.read(int(self.headers["Content-Length"])))
            self.send_response(204)
            self.end_headers()
            done.set()

        def log_message(self, *_):
            pass

    with tempfile.TemporaryDirectory() as folder, ThreadingHTTPServer(("127.0.0.1", 0), Handler) as server:
        threading.Thread(target=server.serve_forever, daemon=True).start()
        address = f"http://127.0.0.1:{server.server_port}/"
        command = [CHROMIUM, "--headless", "--no-sandbox", "--disable-gpu", f"--user-data-dir={folder}", address]
        browser = subprocess.Popen(command, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        there = done.wait(100)
        browser.terminate()
        browser.wait()
        server.shutdown()
    assert there, "Chromium doesn't answer"
    results = json.loads(answer[0])
    for r in results:
        frames = r.get("frames", [])
        r["frames"] = [np.frombuffer(base64.b64decode(pixels), np.uint8).reshape(h, w, 4) for h, w, pixels, _ in frames]
        r["times"] = [time for *_, time in frames]
    return results
