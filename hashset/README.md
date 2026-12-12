# Persistent hash set

This package verifies a subset of `moonbitlang/core/immut/hashset` for
`Int32` keys. A key supplies its own hash. Six five-bit digits select up
to 32 children at each level, starting with the least significant digit.
Keys such as `0` and `1073741824` follow exactly the same path. A bucket
at depth six compares whole keys to distinguish collisions.

## Proofs

The model is a finite set of integers. The invariant requires each branch
to have a nonempty child and an index in range. Every key in the child
selects that index and every sibling key selects another index. Buckets
contain distinct keys and appear only at depth six.

- `empty` establishes the invariant with the empty model.
- `contains` agrees with membership in the model.
- `insert` and `remove` preserve the invariant and agree with finite set
  addition and removal, including duplicate inserts and absent removals.
- `path` normalizes the signed remainder modulo 2³⁰ into [0, 2³⁰).
  `path_index` returns the corresponding base-32 digit in [0, 32).

Run `moon prove hashset` and `moon test hashset` from the module root.

## Differences from core

Core uses a generic hash, a tagged bit path, compressed singleton nodes
and bitmap-indexed sparse arrays. Here an explicit depth tracks path
exhaustion. A linked list of occupied slots at each level makes the child
and the sibling list structural subtrees for induction. Scanning a level
can visit all 32 slots. Every key has a full six-digit path.

The proofs cover the arithmetic routing model. Tests compare its digits
with bit shifts and masks on signed boundary cases. Equivalence to core's
hash function or machine-level bit operations, allocation and sharing,
and further APIs such as iteration and set algebra are outside this scope.
