import Std

/- What malloc() does.

   The module has the allocator emmalloc of Emscripten, with the changes in
   native/emmalloc-grow.patch. This is the same algorithm as a program that Lean
   can run. Claims.lean says what is proven about it. Write.lean makes random
   requests, and test/memory.test.mjs compares the addresses here with those of
   raster.wasm. -/
namespace Kotsubu.Allocator

/- ---- The heap ---- -/

/-- What the code has got: the number of the request, and how many bytes it asked
    for -/
structure Block where
  number : Nat
  bytes : Nat

/-- Who has a part of the heap -/
inductive Owner
  /-- emmalloc itself -/
  | system
  /-- Nobody. There are 64 lists of free regions. In each of them, the search starts
      with the highest turn. -/
  | free (turn : Int)
  | used (block : Block)

/-- A part of the heap. Its size is a number of 4 bytes, which stands at both of its
    ends. A block is between them. -/
structure Region where
  size : Nat
  owner : Owner

def Region.block (r : Region) : Option Block := match r.owner with
  | .used block => some block
  | _ => none

structure Heap where
  /-- The address where the heap starts, behind the data and the stack of the module -/
  first : Nat
  /-- Where the memory ends if it can't grow any more -/
  limit : Nat
  /-- They follow each other without a gap. Behind the last one, 16 bytes mark the end
      of the heap. -/
  regions : List Region
  /-- The number of the next request -/
  next : Nat
  /-- The next turn for a free region -/
  clock : Nat

/-- The heap of a new instance -/
def fresh (first limit : Nat) : Heap :=
  { first, limit, regions := [⟨16, .system⟩, ⟨16, .free 0⟩], next := 0, clock := 1 }

/-- All blocks that aren't free again -/
def Heap.blocks (h : Heap) : List Block := h.regions.filterMap Region.block

def total : List Region → Nat
  | [] => 0
  | r :: rest => r.size + total rest

/-- The address behind the heap -/
def Heap.finish (h : Heap) : Nat := h.first + total h.regions + 16

/- ---- Sizes ---- -/

def roundUp (n multiple : Nat) : Nat := (n + multiple - 1) / multiple * multiple

/-- The room for a block between the two sizes of its region -/
def payload (bytes : Nat) : Nat := if bytes ≤ 8 then 8 else roundUp bytes 4

/-- The address of a block in the region at `address` -/
def start (align address : Nat) : Nat := roundUp (address + 4) align

def fits (align room address size : Nat) : Bool := start align address + room + 4 ≤ address + size

/-- The least room of a free region in each of the lists -/
def leasts : List Nat :=
  (List.range 15).map (fun i => 8 * (i + 1)) ++ [160, 192, 224] ++
  [256, 512, 1024, 2048].flatMap (fun n => [n, n / 4 * 5, n / 4 * 6, n / 4 * 7]) ++ [6144] ++
  (List.range 14).flatMap (fun i => [2 ^ (i + 13), 3 * 2 ^ (i + 12)]) ++ [2 ^ 27]

/-- The number of the list for a free region with this room -/
def listOf (room : Nat) : Nat := leasts.countP (· ≤ room) - 1

/- ---- The search ---- -/

/-- A free region, and whether the block fits in there -/
structure Gap where
  address : Nat
  list : Nat
  turn : Int
  fits : Bool

/-- All free regions, where the first one of `regions` is at this address -/
def gaps (align room : Nat) : Nat → List Region → List Gap
  | _, [] => []
  | address, r :: rest =>
    let others := gaps align room (address + r.size) rest
    match r.owner with
    | .free turn => ⟨address, listOf (r.size - 8), turn, fits align room address r.size⟩ :: others
    | _ => others

/-- The free regions, list by list, and each list from its first one -/
def Heap.lists (h : Heap) (align room : Nat) : List Gap :=
  (gaps align room h.first h.regions).mergeSort
    fun a b => a.list < b.list || (a.list == b.list && b.turn ≤ a.turn)

/-- The first one of each list -/
def heads : List Gap → List Gap
  | a :: b :: rest => if a.list = b.list then heads (a :: rest) else a :: heads (b :: rest)
  | one => one
termination_by all => all.length

/-- The last list with a region in it -/
def lastList (all : List Gap) : List Gap :=
  match all.getLast? with
  | some last => all.filter (·.list = last.list)
  | none => []

/-- Move the free regions at these addresses to the end of their lists. -/
def moveBack (moved : List Nat) (turn : Int) : Nat → List Region → List Region
  | _, [] => []
  | address, r :: rest =>
    (match r.owner with
      | .free _ => if address ∈ moved then { r with owner := .free turn } else r
      | _ => r) :: moveBack moved turn (address + r.size) rest

/-- Find a free region for a block. The search looks at the first region of each list
    whose regions can have enough room, from the smallest ones on. If the block
    doesn't fit in there, the region goes to the end of its list. If no such region is
    left, the search looks at the first 99 regions of the last list, unless they are
    small. -/
def Heap.search (h : Heap) (align room : Nat) : Option Nat × Heap :=
  let tried := heads ((h.lists align room).filter (listOf room ≤ ·.list))
  let missed := (tried.takeWhile (!·.fits)).map (·.address)
  let h := { h with regions := moveBack missed (-h.clock) h.first h.regions, clock := h.clock + 1 }
  match tried.find? (·.fits) with
  | some gap => (some gap.address, h)
  | none =>
    let last := lastList (h.lists align room)
    let found := if last.any (30 ≤ ·.list) then (last.take 99).find? (·.fits) else none
    (found.map (·.address), h)

/- ---- Requests ---- -/

/-- Get this many more bytes from the system. They go to the last region if that one is
    free. -/
def Heap.claim (h : Heap) (bytes : Nat) : Option Heap :=
  let more := roundUp bytes 8
  if h.limit < h.finish + more then none
  else some { h with
    regions := match h.regions.getLast? with
      | some ⟨size, .free _⟩ => h.regions.dropLast ++ [⟨size + more, .free h.clock⟩]
      | _ => h.regions ++ [⟨more, .free h.clock⟩]
    clock := h.clock + 1 }

/-- The address of the last region, if a block fits in there. The search can miss it. -/
def Heap.atEnd (h : Heap) (align room : Nat) : Option Nat :=
  match h.regions.getLast? with
  | some ⟨size, .free _⟩ =>
    let address := h.first + total h.regions - size
    if fits align room address size then some address else none
  | _ => none

/-- Grow for a block that doesn't fit into the last region. -/
def Heap.grow (h : Heap) (align room : Nat) : Option Heap :=
  let bytes := room + 48 + if 8 < align then align else 0
  h.claim (match h.regions.getLast? with
    | some ⟨size, .free _⟩ => bytes - size
    | _ => bytes)

/-- Put a block into the free region at `target`. The bytes before it, which the
    alignment leaves out, go to the region in front. The rest behind it stays free if
    it's large enough for a region. -/
def put (align room : Nat) (block : Block) (turn : Int) (target : Nat) : Nat → List Region → List Region
  | address, before :: found :: rest =>
    if address + before.size = target then
      let skipped := start align target - 4 - target
      let size := found.size - skipped
      { before with size := before.size + skipped } ::
        if room + 24 ≤ size then ⟨room + 8, .used block⟩ :: ⟨size - (room + 8), .free turn⟩ :: rest
        else ⟨size, .used block⟩ :: rest
    else before :: put align room block turn target (address + before.size) (found :: rest)
  | _, regions => regions

/-- Look at all regions of the last list. If there is no memory to grow, no other one
    could still have enough room. -/
def Heap.searchLast (h : Heap) (align room : Nat) : Option Nat :=
  let last := lastList (h.lists align room)
  (last.find? (·.fits)).map (·.address)

/-- Find a free region for a block, and grow if that's necessary. -/
def Heap.find (h : Heap) (align room : Nat) : Option Nat × Heap :=
  match h.search align room with
  | (some target, h) => (some target, h)
  | (none, h) => match h.atEnd align room, h.grow align room with
    | some target, _ => (some target, h)
    | none, some larger => larger.search align room
    | none, none => (h.searchLast align room, h)

/-- malloc(), and memalign() if the alignment is a higher power of two than 8. The
    result has the address of the block, or none, and the heap afterwards. -/
def Heap.request (h : Heap) (align bytes : Nat) : Option Nat × Heap :=
  let align := max align 8
  match h.find align (payload bytes) with
  | (some target, h) => (some (start align target), { h with
      regions := put align (payload bytes) ⟨h.next, bytes⟩ h.clock target h.first h.regions
      next := h.next + 1
      clock := h.clock + 1 })
  | (none, h) => (none, h)

/-- Join free regions that follow each other. -/
def join : List Region → List Region
  | ⟨a, .free s⟩ :: ⟨b, .free t⟩ :: rest => join (⟨a + b, .free (max s t)⟩ :: rest)
  | r :: rest => r :: join rest
  | [] => []
termination_by all => all.length

/-- Whether this region at `address` has the block which the code knows by its own
    address `target` -/
def Region.has (r : Region) (address target : Nat) : Bool := address + 4 = target && r.block.isSome

def release (target : Nat) (turn : Int) : Nat → List Region → List Region
  | _, [] => []
  | address, r :: rest =>
    if r.has address target then ⟨r.size, .free turn⟩ :: rest
    else r :: release target turn (address + r.size) rest

/-- free() -/
def Heap.free (h : Heap) (target : Nat) : Heap :=
  { h with regions := join (release target h.clock h.first h.regions), clock := h.clock + 1 }

/-- Give a region another size without moving its block. This fails if what follows
    isn't free, or too small. -/
def resize (target size : Nat) (block : Block) (turn : Int) : Nat → List Region → Option (List Region)
  | _, [] => none
  | address, r :: rest =>
    if r.has address target then
      match rest with
      | ⟨more, .free _⟩ :: others =>
        if size + 16 ≤ r.size + more then some (⟨size, .used block⟩ :: ⟨r.size + more - size, .free turn⟩ :: others)
        else if size ≤ r.size + more then some (⟨r.size + more, .used block⟩ :: others)
        else none
      | _ =>
        if size + 16 ≤ r.size then some (⟨size, .used block⟩ :: ⟨r.size - size, .free turn⟩ :: rest)
        else if size ≤ r.size then some (⟨r.size, .used block⟩ :: rest)
        else none
    else (resize target size block turn (address + r.size) rest).map (r :: ·)

def Heap.resize (h : Heap) (target bytes : Nat) : Option Heap :=
  (Allocator.resize target (payload bytes + 8) ⟨h.next, bytes⟩ h.clock h.first h.regions).map
    fun regions => { h with regions, next := h.next + 1, clock := h.clock + 1 }

/-- How many bytes a region needs for this size, if there is nothing or only free space
    behind it -/
def missing (target size : Nat) : Nat → List Region → Option Nat
  | _, [] => none
  | address, r :: rest =>
    if r.has address target then
      match rest with
      | [] => some (size - r.size)
      | [⟨more, .free _⟩] => some (size - (r.size + more))
      | _ => none
    else missing target size (address + r.size) rest

/-- Grow for a block at the end of the heap that gets another size. -/
def Heap.grown (h : Heap) (target bytes : Nat) : Option Heap :=
  match missing target (payload bytes + 8) h.first h.regions with
  | some more => if 0 < more then h.claim (max more 32) else none
  | none => none

/-- Whether there is a block with this address -/
def holds (target : Nat) : Nat → List Region → Bool
  | _, [] => false
  | address, r :: rest => r.has address target || holds target (address + r.size) rest

def Heap.has (h : Heap) (target : Nat) : Bool := holds target h.first h.regions

/-- realloc() for a block and at least one byte. If there is no memory, the block stays
    as it is. Like free(), this does nothing here if there is no block with this address,
    which would be a fault of the code. -/
def Heap.reallocate (h : Heap) (target bytes : Nat) : Option Nat × Heap :=
  if !h.has target then (none, h) else
  match h.resize target bytes, (h.grown target bytes).bind (·.resize target bytes) with
  | some same, _ => (some target, same)
  | none, some same => (some target, same)
  | none, none => match h.request 8 bytes with
    | (some new, h) => (some new, h.free target)
    | (none, h) => (none, h)

end Kotsubu.Allocator
