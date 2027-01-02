// How long a visitor waits for a smaller picture. The original is there already, and most new pictures take less than half a second, but an object that has to start can take many.

/**
 * As many milliseconds as the original would take at 10 Mbit/s, because then nobody waits more than twice as long as for the better one of both. Of 54 requests that we have
 * timed on Cloudflare, one took longer than this, and with 0.3 to 3 s, 17. Nobody knows the size of some files. They count as 2.5 MB.
 */
export const usual = bytes => Math.min(8000, Math.max(1000, (bytes || 2.5e6) * 8 / 1e4));

/** If this browser shows the file as it is. All of them show the first ones, and say so about others. */
export function shows(contentType, { accept, format }, accepted) {
    const type = /^image\/(\w+)/.exec(contentType ?? "")?.[1].toLowerCase();
    return ["gif", "svg", "bmp"].includes(type) || (accept ? accepted(accept).includes(type) : ["jpeg", "png"].includes(type) || type !== undefined && type === format);
}
