// One of the threads of ../nodejs.mjs
import { parentPort } from "node:worker_threads";
import all from "../../parts/node/all.mjs";
import { create } from "../../engine/node.mjs";
import { opening, stepsOf } from "../../engine/steps.mjs";
import { works } from "../threads/works.mjs";

parentPort.on("message", works((answer, moved) => parentPort.postMessage(answer, moved), create(all), opening(stepsOf(all))));
