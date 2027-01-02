// What the header Cache-Control says to a cache for everybody

/** How many seconds it may keep something */
export const life = says => Number((/s-maxage\s*=\s*(\d+)/.exec(says) ?? /max-age\s*=\s*(\d+)/.exec(says))?.[1] ?? 0);

/** The same words with other times */
export const changed = (says, how) => says.replace(/((?:s-maxage|max-age)\s*=\s*)(\d+)/g, (_, name, n) => name + how(Number(n)));

/** If more than one visitor may get it */
export const shared = says => !/no-store|no-cache|private/.test(says);

const WEEK = 7 * 86400;
/** How many seconds after its time somebody may still get it while somebody asks for a newer one */
export const grace = says => Number(/stale-while-revalidate\s*=\s*(\d+)/.exec(says)?.[1] ?? (/must-revalidate|proxy-revalidate/.test(says) ? 0 : WEEK));
