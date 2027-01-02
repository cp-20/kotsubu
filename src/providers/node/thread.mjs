// One of the threads of provider.mjs
import { parentPort } from "node:worker_threads";
import all from "../../parts/node/all.mjs";
import { create } from "../../engine/node.mjs";
import { works } from "../threads/works.mjs";

parentPort.on("message", works((answer, moved) => parentPort.postMessage(answer, moved), create, all));
