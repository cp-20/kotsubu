// One of the threads of ../nodejs.mjs
import { parentPort } from "node:worker_threads";
import all from "../parts/node/all.mjs";
import { create } from "./node.mjs";
import { opening, stepsOf } from "./steps.mjs";
import { works } from "./works.mjs";

parentPort.on("message", works((answer, moved) => parentPort.postMessage(answer, moved), create(all), opening(stepsOf(all))));
