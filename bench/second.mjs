// The script of the second page: one real second with a grain for each picture. grains.mjs comes before it in the same file.
import { pour } from "./grains.mjs";

const second = document.getElementById("clock"), again = document.getElementById("again"), jars = [...document.querySelectorAll(".jar canvas")], most = Math.max(...jars.map(c => c.dataset.count));
again.hidden = false;
pour(jars.map(canvas => ({ canvas, room: Number(canvas.dataset.count), across: Math.max(8, Math.round(Math.sqrt(most / 2.2))), at: Array.from({ length: canvas.dataset.count }, (_, i) => (i + 1) / canvas.dataset.count) })), 1, done => { second.textContent = `${done.toFixed(2)} s`; }, again);
