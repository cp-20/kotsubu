// How precise the transform of the JPEG writer is. formulas.mjs proves these numbers for all samples, and readers/jpeg-limits.mjs
// calculates with them how much of the limits of a square is left.

/** The strengths of the writer are larger than those of T.81, A.3.3, by these factors: across, and down */
export const ACROSS = [32, 33.6683264, 24.4917396714, 33.6683264, 32, 33.6683264, 24.4917396714, 33.6683264];
export const DOWN = [1, 1.0195911582, 0.7653668647, 1.0814397330, 1, 1.0814397330, 0.7653668647, 1.0195911582];

/** By how much the strength of a wave can be off, as T.81 has it: u across, v down */
export const strengthError = (u, v) => (u % 4 === 2 ? [0.081, 0.193, 0.144, 0.163] : [0.065, 0.187, 0.126, 0.156])[v < 5 ? v % 4 : 8 - v];
