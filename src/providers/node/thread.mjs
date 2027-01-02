// One of the threads of provider.mjs
import { parentPort } from "node:worker_threads";
import all from "../../parts/node/all.mjs";
import { create } from "../../engine/node.mjs";
import { works } from "../threads/works.mjs";
import { packed, unpacked } from "./bytes.mjs";

const work = works((answer, moved) => parentPort.postMessage(packed(answer, moved), moved), create, all);
parentPort.on("message", message => work(unpacked(message)));
