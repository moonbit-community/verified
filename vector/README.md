# Persistent vector

Run `moon prove vector` and `moon test vector` from the module root.

The model flattens the tree and appends the tail. Each path must lead to
a well-formed subtree whenever its child indices are in range. At a node,
each child occupies a contiguous interval in the flattened sequence.
Cumulative sizes describe the ends of those intervals. In a regular node,
all children before the last fill their radix intervals.

## Checked operations

- Lookup and replacement share a proof that the chosen child contains
  the requested index and that the index within the child is in range.
- Appending a leaf checks the descent along the right edge, merging small
  leaves, propagating overflow and deciding when to grow a new root.
- Popping checks the last leaf, removal along the right edge and promotion
  through one-child roots.
- Array slicing, replacement, push and concatenation use a checked element
  selector. The proof relates its result at each index to Why3 sequences.

## Trusted primitives

Three executable bodies have `proof_axiomatized: true`. The prover checks
their callers against their contracts and assumes the implementations meet
those contracts.

| Primitive | Assumed behavior |
| --- | --- |
| `copy_array` | `ReadOnlyArray::makei` tabulates the supplied element selector for every in-range position. |
| `Tree::replace_child` | Rebuilding one node splices in the new child's sequence, updates its sizes and preserves the tree invariant. |
| `Tree::add_branch` | Attaching a new branch in a free slot or growing a root preserves the invariant and appends the leaf's sequence at the requested level. |

The two node operations include their internal array and size-table
construction helpers in the trusted code. The proof also relies on the
toolchain's read-only array model and Why3's sequence and integer theories.
As elsewhere in this module, sizes and offsets must fit in `Int32` at
runtime. The proofs concern sequence contents and shape. The tests also
exercise persistence, partial leaves, cumulative offsets and radix
boundaries up to the largest nonnegative `Int32` index.
