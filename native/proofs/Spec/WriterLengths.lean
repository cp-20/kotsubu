import Spec.Basic

/-! # Lengths of the codes that the writers choose

The input gives each symbol a weight. It can be a count, or an estimate as
in deflate, where sampling gives even unseen literals a weight of one.
Whether every symbol actually written has a code is a separate claim.
The result lists only symbols that have a code. For JPEG they stand in
HUFFVAL order, for the other formats in order of symbol number.
The length is the one in the header. In WebP a single symbol has length 1
there, but takes no bits later.

The small programs below use natural numbers. The claim at the end is about
these programs. That the C functions do the same, including that their
integers are wide enough, is a separate question. -/

namespace Kotsubu.Spec.Writer

inductive Kind where
  | deflate | deflateLengths
  | webp | webpLengths
  | mask | maskLengths
  | jpeg
  deriving DecidableEq, Repr

def Kind.limit : Kind → Nat
  | .deflateLengths | .webpLengths | .maskLengths => 7
  | .mask => 10
  | .jpeg => 16
  | _ => 15

/-- (symbol, length), one pair for each codeword -/
abbrev Table := List (Nat × Nat)

/-- Numbers of symbols with positive weight -/
def used (weights : List Nat) : List Nat :=
  weights.zipIdx.filterMap fun (count, s) => if count = 0 then none else some s

/-- The sizes of the alphabets, including smaller ones. A mask has at least
    one pixel. Its letters are 0, 15, 240, 255 and the copy lengths. So
    put_lengths has a nonzero length and a run of zeros from 16 to 239. -/
def Kind.accepts (k : Kind) (weights : List Nat) : Bool :=
  let n := weights.length
  match k with
  | .deflate => 2 ≤ n && n ≤ 286
  | .deflateLengths => 2 ≤ n && n ≤ 19
  | .webp => 1 ≤ n && n ≤ 280 + 2 ^ 10
  | .webpLengths => n ≤ 19 && 0 < weights.sum
  | .maskLengths => n ≤ 19 && 2 ≤ (used weights).length
  | .mask => n ≤ 280 && 0 < weights.sum
  | .jpeg => n ≤ 256

/- ---- What the lengths must say ---- -/

/-- How many strings of the largest length these codewords begin. Kraft's
    equation says that this is exactly the number of all such strings. -/
def space (limit : Nat) (table : Table) : Nat :=
  (table.map fun (_, n) => 2 ^ (limit - n)).sum

/-- A complete code of at least two symbols, or the one symbol of a WebP code -/
def full (k : Kind) (table : Table) : Bool :=
  match table with
  | [(_, n)] => n = 1 && (k = .webp || k = .webpLengths || k = .mask)
  | _ => space k.limit table = 2 ^ k.limit

/-- JPEG reserves a last code made of ones. With that one back, the tree
    has to be complete. An unused table doesn't go into the DHT segment. -/
def reserved (table : Table) : Bool :=
  match table.getLast? with
  | none => true
  | some (_, last) =>
    let lengths := table.map Prod.snd
    lengths = lengths.mergeSort && (List.range' 1 16).all (fun n => lengths.count n < 256) &&
      space 16 table + 2 ^ (16 - last) = 2 ^ 16

/-- Rules for numbering a table, independent of the input weights.
    These also cover the fixed tables of deflate, including unused codes. -/
def valid (k : Kind) (size : Nat) (table : Table) : Bool :=
  let names := table.map Prod.fst
  table.all (fun (s, n) => s < size && 1 ≤ n && n ≤ k.limit) && names.Nodup &&
    if k = .jpeg then size ≤ 256 && reserved table
    else names = names.mergeSort && full k table

/-- Every symbol with positive weight has one code. Deflate adds symbols to have at least
    two. A simple WebP code can only name bytes, so a lone larger symbol
    gets a companion. An empty WebP alphabet is written as a single zero. -/
def rightLengths (k : Kind) (weights : List Nat) (table : Table) : Bool :=
  let names := table.map Prod.fst
  let present := used weights
  valid k weights.length table && match k, present with
    | .jpeg, _ => names.isPerm present
    | .deflate, [] | .deflateLengths, [] => names = [0, 1]
    | .deflate, [s] | .deflateLengths, [s] => names = [0, max 1 s]
    | .webp, [] => names = [0]
    | .webp, [s] => names = if s < 256 then [s] else [0, s]
    | _, _ => names = present

/- ---- The tree, before the limit on lengths ---- -/

/-- Weight and depths of the leaves below a node. Only the numbers at each
    depth matter, since the writers assign the lengths to symbols later. -/
abbrev Node := Nat × List Nat

private def lightest (leaves nodes : List Node) : Node × List Node × List Node :=
  match leaves, nodes with
  | a :: l, b :: r => if a.1 ≤ b.1 then (a, l, nodes) else (b, leaves, r)
  | a :: l, [] => (a, l, [])
  | [], b :: r => (b, [], r)
  | [], [] => ((0, []), [], [])

/-- Join the two lightest nodes at the heads of the two queues, once for
    each internal node. Every leaf below them becomes one level deeper. -/
def depths (leaves nodes : List Node) : Nat → List Nat
  | 0 => (lightest leaves nodes).1.2
  | more + 1 =>
    let (a, l, r) := lightest leaves nodes
    let (b, l, r) := lightest l r
    depths l (r ++ [(a.1 + b.1, (a.2 ++ b.2).map (· + 1))]) more

/-- The sort in vp8l-writer.c keeps only the first five significant bits
    when there are more than 24 symbols. -/
private def group (weight : Nat) : Nat :=
  let top := weight.log2
  16 * top + weight * 16 / 2 ^ top % 16

private def earlier (a b : Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 = b.1 && a.2 ≤ b.2)

/-- Leaves in order of increasing weight. The one extra leaf for JPEG
    has weight zero and is removed again after shortening. -/
private def order (k : Kind) (weights : List Nat) : List (Nat × Nat) :=
  let leaves := weights.zipIdx.filter fun (n, _) => n ≠ 0
  match k, leaves with
  | .deflate, [] | .deflateLengths, [] => [(1, 0), (1, 1)]
  | .deflate, [a] | .deflateLengths, [a] => [a, (1, if a.2 = 0 then 1 else 0)].mergeSort earlier
  | .webp, [] => [(0, 0)]
  | .webp, [(w, s)] => if s < 256 then [(w, s)] else [(0, 0), (w, s)]
  | .webp, many => if many.length ≤ 24 then many.mergeSort earlier else many.mergeSort fun a b => group a.1 ≤ group b.1
  | .jpeg, many => (0, 0) :: many.mergeSort earlier
  | _, many => many.mergeSort earlier

/- ---- The numbers of codes of each length ---- -/

def histogram (limit : Nat) (lengths : List Nat) : Array Nat :=
  lengths.foldl (init := Array.replicate (limit + 1) 0) fun counts n => counts.modify n (· + 1)

private def lastBefore (counts : Array Nat) (n : Nat) : Nat :=
  ((List.range n).reverse.find? fun i => counts[i]?.getD 0 ≠ 0).getD 0

/-- Split the longest shorter code into two and discard one code of the
    largest length. This gives back one place, with the same number of codes. -/
def giveBack (counts : Array Nat) (limit : Nat) : Array Nat :=
  let i := lastBefore counts limit
  ((counts.modify limit (· - 1)).modify i (· - 1)).modify (i + 1) (· + 2)

/-- code_lengths in deflate-blocks.c and count_lengths in vp8l-writer.c.
    The latter counts internal nodes instead of leaves above the limit. -/
def limited (limit : Nat) (ds : List Nat) : Array Nat :=
  let clipped := ds.map (min limit)
  let taken := (clipped.map fun n => 2 ^ (limit - n)).sum
  (List.range (taken - 2 ^ limit)).foldl (fun c _ => giveBack c limit) (histogram limit clipped)

/-- T.81, Figure K.3. Join two of the deepest leaves, then split one
    strictly above their parent. Finally remove the reserved leaf. -/
def jpegCounts (ds : List Nat) : Array Nat := Id.run do
  let most := max 16 (ds.foldl max 0)
  let mut c := histogram most ds
  for i in (List.range' 17 (most - 16)).reverse do
    for _ in [:c[i]! / 2] do
      let j := lastBefore c (i - 1)
      c := (c.modify i (· - 2)).modify (i - 1) (· + 1)
      c := (c.modify j (· - 1)).modify (j + 1) (· + 2)
  return c.modify (lastBefore c 17) (· - 1)

/-- Symbols later in the order get the shorter codes. In WebP the
    order groups similar weights together. In JPEG the symbols go
    in the header in order of increasing length. -/
def huffman (k : Kind) (weights : List Nat) : Table :=
  let all := order k weights
  let names := (all.reverse.map Prod.snd).take (all.length - if k = .jpeg then 1 else 0)
  if all.length ≤ 1 then names.map (·, 1) else
    let ds := depths (all.map fun (w, _) => (w, [0])) [] (all.length - 1)
    let c := if k = .jpeg then jpegCounts ds else limited k.limit ds
    let sizes := (List.range' 1 k.limit).flatMap fun n => List.replicate c[n]! n
    let table := names.zip sizes
    if k = .jpeg then table else table.mergeSort earlier

/- ---- The other way of choosing lengths, in alpha-mask.c ---- -/

/-- Shorten each code once if it fits, from left to right. -/
def shorten (limit : Nat) (table : Table) (left : Nat) : Table × Nat := Id.run do
  let mut free := left
  let mut out := #[]
  for (s, n) in table do
    let cost := 2 ^ (limit - n)
    if n > 1 && cost ≤ free then
      free := free - cost
      out := out.push (s, n - 1)
    else out := out.push (s, n)
  return (out.toList, free)

/-- choose_lengths. Count rare symbols more often, take the shortest
    lengths that don't exceed their shares, then use up the space left. -/
def choose (limit : Nat) (weights : List Nat) : Table := Id.run do
  let least := weights.sum / 2 ^ (limit - 1) + 1
  let adjusted := (weights.zipIdx.filter fun (n, _) => n ≠ 0).map fun (n, s) => (max least n, s)
  let sum := (adjusted.map Prod.fst).sum
  let mut table := adjusted.map fun (w, s) =>
    (s, ((List.range' 1 limit).find? fun n => sum ≤ w * 2 ^ n).getD limit)
  let mut left := 2 ^ limit - space limit table
  for _ in [:280] do
    if left = 0 || table.length ≤ 1 then break
    let (next, free) := shorten limit table left
    table := next
    left := free
  return table

def make (k : Kind) (weights : List Nat) : Table :=
  match k with
  | .mask | .maskLengths => choose k.limit weights
  | _ => huffman k weights

/-- The claim for every vector of weights, without an upper bound on a
    weight. C needs separate bounds on the weights the callers give it. -/
def Lengths : Prop :=
  ∀ k weights, Kind.accepts k weights → rightLengths k weights (make k weights)

end Kotsubu.Spec.Writer
