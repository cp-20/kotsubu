// One of the threads of ../browser.mjs
import { take } from "./web.mjs";

onmessage = ({ data }) => work(data);
const work = take((answer, moved) => postMessage(answer, moved));
postMessage({ ready: true });
