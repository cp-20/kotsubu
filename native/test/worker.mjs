// One thread of pool.mjs
import { parentPort, workerData } from "node:worker_threads";

const { file, shared } = workerData, { work } = await import(file);
parentPort.on("message", async ([number, job]) => parentPort.postMessage({ number, answer: await work(job, shared) }));
