import Allocation
import Spec.PieceList

/- The space of a list of pieces, and the places in it. -/
namespace Kotsubu.Proofs
open Allocator Rules Claims

private theorem block_sum (rs : List Region)
    (room : ∀ r ∈ rs, ∀ b, r.block = some b → b.bytes + 8 ≤ r.size) :
    ((rs.filterMap Region.block).map Block.bytes).sum ≤ total rs := by
  induction rs with
  | nil => simp [total]
  | cons r rest ih =>
    have tail := ih fun a ha => room a (List.mem_cons_of_mem _ ha)
    simp only [total, List.filterMap_cons]
    cases h : r.block with
    | none => exact Nat.le_trans tail (Nat.le_add_left _ _)
    | some b =>
      have := room r List.mem_cons_self b h
      simp only [List.map_cons, List.sum_cons]
      omega

private theorem piece_sum {ps : List Piece} (fit : ∀ p ∈ ps, p.fits) :
    (fileBytes ps).length ≤ (ps.map Piece.room).sum ∧
    20 * ps.length + (ps.map Piece.room).sum ≤ ((ps.flatMap Piece.blocks).map Block.bytes).sum := by
  induction ps with
  | nil => simp [fileBytes]
  | cons p rest ih =>
    have ⟨data, blocks⟩ := ih fun q h => fit q (List.mem_cons_of_mem _ h)
    have ⟨fits, size⟩ := fit p List.mem_cons_self
    have head : 20 + p.room ≤ (p.blocks.map Block.bytes).sum := by
      cases h : p.separate <;> simp [Piece.blocks, h] at size ⊢ <;> omega
    simp only [fileBytes, List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.length_append, List.length_cons] at *
    omega

private theorem sum_perm {xs ys : List Nat} (same : xs.Perm ys) : xs.sum = ys.sum := by
  induction same with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

private theorem rooms {ps : List Piece} {m : Moment} (live : Live ps m) :
    20 * ps.length + (ps.map Piece.room).sum ≤ (m.heap.blocks.map Block.bytes).sum := by
  obtain ⟨fit, other, same⟩ := live
  rw [← sum_perm (same.map Block.bytes), List.map_append, List.sum_append]
  exact Nat.le_trans (piece_sum fit).2 (Nat.le_add_right _ _)

private theorem in_memory {start : Moment} {calls : List Call} {ps : List Piece}
    (new : New start) (live : Live ps (start.after calls)) :
    20 * ps.length + (ps.map Piece.room).sum ≤ 67108864 := by
  have inHeap := Nat.le_trans (rooms live) (block_sum _ (allocation.room start calls new))
  have inside := allocation.inside start calls new
  simp only [Heap.finish, memory] at inside
  omega

theorem pieces : Pieces where
  pieceAt := by
    intro ps m live p member
    obtain ⟨left, right, eq⟩ := List.append_of_mem member
    subst ps
    have all := rooms live
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, List.length_append,
      List.length_cons] at all
    split <;> omega
  fitsMemory := by
    intro start calls past p rest new live used n fits
    have total := in_memory new live
    have old := (piece_sum (ps := past) (fun q h => live.1 q (by simp [h]))).1
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at total
    unfold position
    rw [Nat.mod_eq_of_lt (by omega : (fileBytes past).length + used + n < 2 ^ 32)]
    omega
  piecesLeft := by
    intro start calls past rest new live
    have total := in_memory new live
    rw [List.length_append] at total
    omega
  sourceAt := by
    intro start calls past p rest new live offset source off bytes d inFile inPiece
    have total := in_memory new live
    have size := (piece_sum live.1).1
    have length : bytes.length ≤ 67108864 := by unfold bytes; omega
    have layout : bytes = fileBytes past ++ (p.data ++ fileBytes rest) := by
      simp only [bytes, fileBytes, List.flatMap_append, List.flatMap_cons]
    rw [layout, List.length_append, List.length_append] at length inFile
    have place : source = position past (offset + d) := by
      have inside := inPiece
      simp only [d, distance32, position] at inside ⊢
      omega
    rw [layout]
    unfold position at place
    refine ⟨place, ?_⟩
    rw [List.getElem?_append_right (by omega), show source - (fileBytes past).length = offset + d by omega]
    rw [List.getElem?_append_left (by omega)]
  advance := by
    intro past p offset off
    simp [position, fileBytes]
    omega

/-- One step per 20-byte header, and one to see the null link. -/
def outputSteps : Nat := 67108864 / 20 + 1

/-- There are enough links even if the entire heap is used for empty
    headers. The caller takes its bytes in file order, without padding.
    The addresses of the live blocks are in words in this statement. -/
theorem assembled {start : Moment} {calls : List Call} {ps : List Piece}
    (new : New start) (live : Live ps (start.after calls))
    (h : Spec.Output.Heap) (i : Nat) (address : Piece → Nat)
    (ready : Spec.Output.Ready h i (ps.map fun p => ⟨address p, p.data⟩)) :
    Spec.Output.result h (4 * i) outputSteps =
      some ⟨0, (fileBytes ps).length, fileBytes ps⟩ := by
  have space := in_memory new live
  have fuel : (ps.map fun p => Spec.Output.Piece.mk (address p) p.data).length < outputSteps := by
    rw [List.length_map]
    unfold outputSteps
    omega
  simpa [Spec.Output.file, fileBytes, List.flatMap_map, Function.comp_def] using
    Spec.Output.delivered ready fuel

end Kotsubu.Proofs
