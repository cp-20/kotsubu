// The main module for a website of vinext: its own one with pictures of Kotsubu, and the Durable Object for them
import site from "vinext/server/fetch-handler";
import { withImages } from "../../vinext.mjs";

export * from "vinext/server/fetch-handler";
export { Images, Pictures } from "../../cloudflare.mjs";
export default withImages(site);
