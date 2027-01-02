// What a result says to this library on its way through a cache. No visitor gets these headers, except for the first one.
/** Why a visitor got a picture as it was */
export const FAILED = "X-Kotsubu-Error";
/** There was no time to look for a smaller file than this one. From this time on, in milliseconds, somebody may try it again. Behind it are the bytes that it has. */
export const AGAIN = "X-Kotsubu-Again";
/** For a file that stays: when its time has begun, in seconds, and what the source has said about itself. Only files that everybody may have get this. */
export const MADE = "X-Kotsubu-Made", SOURCE = "X-Kotsubu-Source";
export const inner = [AGAIN, MADE, SOURCE];
