// The service for Astro. It writes the addresses of pictures, and makes those that are ready before somebody asks. Vite makes it a part of the website.
import { baseService } from "astro/assets";
import { convert } from "kotsubu/astro/convert";
import { different, ending, options, stays, warn } from "./shared.mjs";
import { untouched } from "./untouched.mjs";

export default {
    ...baseService,
    // Files of an earlier build only count if the settings and the version were the same.
    propertiesToHash: [...baseService.propertiesToHash, "kotsubu"],
    async validateOptions(asked, config, logger) {
        const name = asked.src?.src ?? asked.src;
        for (const text of different(asked)) warn(logger, `${name}: ${text}`);
        return { ...await baseService.validateOptions(asked, config, logger), kotsubu: JSON.stringify(config.service?.config) };
    },
    getHTMLAttributes({ kotsubu, ...asked }, config) { return baseService.getHTMLAttributes(asked, config); },
    parseURL(url, config) {
        const asked = baseService.parseURL(url, config);
        return asked && { ...asked, untouched: url.searchParams.get("untouched") === untouched.word };
    },
    async transform(bytes, asked, config, logger) {
        const same = { data: bytes, format: ending(asked.src) };
        if (asked.untouched || stays(asked.format, asked.src)) return same;
        try {
            const { data, contentType } = await convert(bytes, options(asked, config.service?.config));
            return { data, format: contentType.slice(6) };
        } catch (error) {
            if (error.code === "INVALID_OPTIONS") throw error;
            warn(logger, `${asked.src} stays as it is: ${error.message}`);
            return same;
        }
    },
};
