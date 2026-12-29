// Which obligations on the linked pieces would notice a mistake in Claims.lean?
const file = "proofs/Claims.lean", proof = "Pieces";

export default [
    ["a piece has an extra byte in its header", file, proof, "20 + (if p.separate.isSome then p.room else 0) ≤", "21 + (if p.separate.isSome then p.room else 0) ≤"],
    ["a separate block is missing from the heap", file, proof, "p.header :: p.separate.toList", "[p.header]"],
    ["the bytes that fit are measured from the start of the piece", file, proof, "used + n ≤ p.room →", "used ≤ p.room ∧ n ≤ 2 ^ 32 - 1 →"],
    ["a copy budgets one piece per page", file, proof, "(2 ^ 32 - 1) / 20 - past.length", "(2 ^ 32 - 1) / 4096 - past.length"],
    ["the source starts one byte earlier in the piece", file, proof, "(2 ^ 32 + source - from_) % 2 ^ 32", "(2 ^ 32 + source + 1 - from_) % 2 ^ 32"],
    ["copying an empty piece does not follow its link", file, proof, "(past ++ [p]).length = past.length + 1", "(past ++ [p]).length = past.length + (if p.data.isEmpty then 0 else 1)"],
];
