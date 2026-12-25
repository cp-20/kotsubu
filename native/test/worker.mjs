// One thread of pool.mjs
import { parentPort, workerData } from "node:worker_threads";

const { file, shared } = workerData, { work } = await import(file);
parentPort.on("message", ([number, job]) => parentPort.postMessage({ number, answer: work(job, shared) }));
