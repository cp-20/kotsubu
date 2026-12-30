// Which obligations on the linked pieces would notice a mistake in Claims.lean?
const file = "proofs/Claims.lean", proof = "Pieces";

export default [
    ["the consumer takes the last piece for its first", "proofs/Spec/OutputRead.lean", "Spec.PieceList", "let first := h.word (i + 7)", "let first := h.word (i + 8)"],
    ["the destination length is the previous word", "proofs/Spec/OutputRead.lean", "Spec.PieceList", "let size := h.word (i + 9)", "let size := h.word (i + 8)"],
    ["the first destination byte is skipped", "proofs/Spec/OutputRead.lean", "Spec.PieceList", "⟨first / 4, 0, List.replicate size 0⟩", "⟨first / 4, 1, List.replicate size 0⟩"],
    ["an aligned link is shifted one bit too far", "proofs/Spec/OutputRead.lean", "Spec.PieceList", "h.word s.piece / 4", "h.word s.piece / 8"],
    ["the next header starts at the data itself", "proofs/Spec/OutputRead.lean", "Spec.PieceList", "h.word s.piece / 4", "start / 4"],
    ["a piece gets its length from the data address", "proofs/Spec/OutputRead.lean", "Spec.PieceList", "let length := h.word (s.piece + 2)", "let length := h.word (s.piece + 1)"],
    ["source bytes begin one place after the piece", "proofs/Spec/OutputRead.lean", "Spec.PieceList", "h.bytes.drop start", "h.bytes.drop (start + 1)"],
    ["the next piece overwrites a byte of the previous one", "proofs/Spec/OutputRead.lean", "Spec.PieceList", "s.offset + length,\n      s.data.take", "s.offset + length - 1,\n      s.data.take"],
    ["a short source slice loses the last byte", "proofs/Spec/OutputRead.lean", "Spec.PieceList", "(h.bytes.drop start).take length", "(h.bytes.drop start).take (length - 1)"],
    ["a full destination is refused when its last byte fits", "proofs/Spec/OutputRead.lean", "Spec.PieceList", "s.offset + length ≤ s.data.length", "s.offset + length < s.data.length"],
    ["the first link is used after a conversion error", "proofs/Spec/OutputRead.lean", "Spec.PieceList", "if h.word (address / 4) = 0 then", "if h.word (address / 4) = 1 then"],
    ["an empty piece ends the list before the next link", "proofs/Spec/OutputRead.lean", "Spec.PieceList", "if s.piece = 0 then some s", "if s.piece = 0 ∨ h.word (s.piece + 2) = 0 then some s"],
    ["an appended piece precedes the old tail", "proofs/Spec/PieceList.lean", "Spec.PieceList", "file (ps ++ [p]) ++ new.data", "new.data ++ file (ps ++ [p])"],
    ["adding bytes replaces the last piece", "proofs/Spec/PieceList.lean", "Spec.PieceList", "file (ps ++ [p]) ++ extra", "file ps ++ extra"],
    ["a truncation keeps a byte behind the saved cursor", "proofs/Spec/PieceList.lean", "Spec.PieceList", "let size := (file ps).length + saved", "let size := (file ps).length + saved + 1"],
    ["the suffix behind a new prefix starts too late", "proofs/Spec/PieceList.lean", "Spec.PieceList", "new.data ++ (file (p :: ps)).drop n", "new.data ++ (file (p :: ps)).drop (n + 1)"],
    ["the result walker reserves one step per page instead of per header", "proofs/Pieces.lean", "Pieces", "def outputSteps : Nat := 67108864 / 20 + 1", "def outputSteps : Nat := 67108864 / 4096 + 1"],
    ["a piece has an extra byte in its header", file, proof, "20 + (if p.separate.isSome then p.room else 0) ≤", "21 + (if p.separate.isSome then p.room else 0) ≤"],
    ["a separate block is missing from the heap", file, proof, "p.header :: p.separate.toList", "[p.header]"],
    ["the bytes that fit are measured from the start of the piece", file, proof, "used + n ≤ p.room →", "used ≤ p.room ∧ n ≤ 2 ^ 32 - 1 →"],
    ["a copy budgets one piece per page", file, proof, "(2 ^ 32 - 1) / 20 - past.length", "(2 ^ 32 - 1) / 4096 - past.length"],
    ["the source starts one byte earlier in the piece", file, proof, "(2 ^ 32 + source - from_) % 2 ^ 32", "(2 ^ 32 + source + 1 - from_) % 2 ^ 32"],
    ["copying an empty piece does not follow its link", file, proof, "(past ++ [p]).length = past.length + 1", "(past ++ [p]).length = past.length + (if p.data.isEmpty then 0 else 1)"],
];
