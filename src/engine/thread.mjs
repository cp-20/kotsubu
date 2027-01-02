// One of the threads of ../nodejs.mjs
import { parentPort } from "node:worker_threads";
import all from "../parts/node/all.mjs";
import { codec, create } from "./node.mjs";
import { opening, stepsOf } from "./steps.mjs";
import { works } from "./works.mjs";

parentPort.on("message", works((answer, moved) => parentPort.postMessage(answer, moved), codec("heic"), share => create(all, share), opening(stepsOf(all))));
