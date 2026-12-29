// The script of both pages: one real second with a grain for each picture. grains.mjs comes before it in the same file.
import { pour } from "./grains.mjs";

const second = document.getElementById("clock"), again = document.getElementById("again"), jars = [...document.querySelectorAll(".jar canvas")], most = Math.max(...jars.map(c => c.dataset.count));
again.hidden = false;
// Two trays are wider than three, so they get wider rows.
const across = Math.max(8, Math.round(Math.sqrt(most / (jars.length < 3 ? 1.3 : 2.2))));
pour(jars.map(canvas => ({ canvas, room: Number(canvas.dataset.count), across, at: Array.from({ length: canvas.dataset.count }, (_, i) => (i + 1) / canvas.dataset.count) })), 1, done => { second.textContent = `${done.toFixed(2)} s`; }, again);
