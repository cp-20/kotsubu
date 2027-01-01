import { env } from "cloudflare:workers";
import { convert } from "./dist/worker.mjs";
import { cloudflare } from "./dist/cloudflare.mjs";
import { app } from "./app.mjs";

export { Images } from "./dist/cloudflare.mjs";
export default { fetch: app({ ORIGIN: env.ORIGIN, convert, ...cloudflare() }) };
