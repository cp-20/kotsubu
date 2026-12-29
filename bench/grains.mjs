// The grains at the top of both pages: one for each picture, which falls into its place at its moment. It comes before the script of the page in the same file.

/** From 0 to 1, and always the same for the same number */
const chance = i => { const v = Math.sin(i * 12.9898 + 4.1) * 43758.5453; return v - Math.floor(v); };
/** The places in one row, in the order in which they get their grains */
const order = (row, across) => Array.from({ length: across }, (_, i) => i).sort((a, b) => chance(row * across + a) - chance(row * across + b));

/**
 * Each part has a canvas, the moments of its grains in order (from 0 to 1), how many grains there is room for, and how many are in a row.
 * It takes this many seconds until 1. `clock` gets every moment, and `button` starts it again.
 */
export function pour(parts, seconds, clock, button) {
    const ROW = .84, FALL = .28, calm = matchMedia("(prefers-reduced-motion: reduce)"); let began = null, now = Infinity;
    for (const p of parts) p.rows = Math.ceil(p.room / p.across), p.places = Array.from({ length: p.rows }, (_, row) => order(row, p.across)).flat(), p.canvas.style.aspectRatio = `${p.across + .5} / ${p.rows * ROW + .2}`;
    function draw() {
        for (const { canvas, at, room, across, rows, places } of parts) {
            const scale = globalThis.devicePixelRatio || 1, width = Math.round(canvas.clientWidth * scale), step = width / (across + .5), height = Math.round(step * (rows * ROW + .2)), c = canvas.getContext("2d");
            if (!c || !width) continue;
            if (canvas.width !== width || canvas.height !== height) canvas.width = width, canvas.height = height;
            c.clearRect(0, 0, width, height);
            const put = (i, fallen) => {
                const row = Math.floor(i / across), x = (places[i] + .5 + (row & 1) / 2) * step, y = height - (row * ROW + .52) * step, a = (chance(i) - .5) * 2.2, dy = y * (1 - fallen * fallen);
                c.moveTo(x + Math.cos(a) * step * .43, y - dy + Math.sin(a) * step * .43), c.ellipse(x, y - dy, step * .43, step * .31, a, 0, 7);
            };
            const style = getComputedStyle(canvas), lit = at.findLastIndex(t => t * seconds <= now) + 1;
            c.fillStyle = style.getPropertyValue("--hole"), c.beginPath();
            for (let i = 0; i < room; i++) put(i, 1);
            c.fill(), c.fillStyle = style.color, c.beginPath();
            for (let i = 0; i < lit; i++) put(i, Math.min(1, (now - at[i] * seconds) / FALL));
            c.fill();
        }
        clock(Math.min(1, now / seconds));
    }
    function run(time) {
        now = (time - (began ??= time)) / 1000;
        if (now >= seconds + FALL) now = Infinity;
        draw();
        if (now < Infinity) requestAnimationFrame(run);
    }
    const start = () => { if (now === Infinity) began = null, now = 0, requestAnimationFrame(run); };
    new ResizeObserver(draw).observe(parts[0].canvas);
    draw(), button.addEventListener("click", start);
    if (!calm.matches) start();
}
