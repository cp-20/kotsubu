import Allocator

/- Random calls of malloc(), memalign(), realloc() and free(), and what the model of the
   allocator returns. test/memory.test.mjs makes the same calls in raster.wasm. -/
namespace Kotsubu.Trial
open Allocator

/-- A random number below n -/
def below (n : Nat) : StateM Nat Nat := modifyGet fun seed =>
  let seed := (1664525 * seed + 1013904223) % 2 ^ 32
  (seed * n / 2 ^ 32, seed)

/-- Up to a megabyte. One of four sizes is next to a power of two, because there are
    different lists for the free regions on both sides. -/
def size : StateM Nat Nat := do
  let near := 2 ^ (← below 21)
  if (← below 4) = 0 then return near + (← below 25) - 12 else below near

/-- One call: its result, the heap afterwards, and the blocks in use -/
def call (h : Heap) (blocks : Array Nat) : StateM Nat (Option Nat × Heap × Array Nat) := do
  let kind ← below 10
  if blocks.size = 80 ∨ (blocks.size > 0 ∧ kind < 4) then
    let i ← below blocks.size
    return (none, h.free blocks[i]!, (blocks.set! i blocks.back!).pop)
  else if blocks.size > 0 ∧ kind = 4 then
    let i ← below blocks.size
    let (at_, h) := h.reallocate blocks[i]! ((← size) + 1)
    return (at_, h, match at_ with | some to => blocks.set! i to | none => blocks)
  else
    let (at_, h) := h.request (if kind = 5 then 16 else 8) (← size)
    return (at_, h, match at_ with | some to => blocks.push to | none => blocks)

/-- The first block makes that the place where the heap starts doesn't matter. All
    addresses count from its end. -/
def filler := 1024
def base := 24 + filler + 4

/-- The room behind the first block -/
def room := 2 ^ 21 + 4

/-- A number for each 100 calls, which depends on all results up to there -/
def results (hundreds : Nat) : List Nat := Id.run do
  let mut heap := (fresh 0 (base + room)).request 8 filler |>.2
  let mut blocks := #[]
  let mut seed := 1
  let mut sum := 0
  let mut all := []
  for _ in [0:hundreds] do
    for _ in [0:100] do
      let ((result, after, left), next) := (call heap blocks).run seed
      heap := after
      blocks := left
      seed := next
      sum := (31 * sum + match result with | some to => to - base | none => 1) % 2 ^ 32
    all := sum :: all
  return all.reverse

end Kotsubu.Trial
