# Persistent hash map

This package verifies a subset of `moonbitlang/core/immut/hashmap` with
`Int32` keys and arbitrary values. Each key supplies its own hash. Six
five-bit digits select up to 32 children at each level, starting with the
least significant digit. The bucket reached after all six digits compares
the full keys, so colliding keys such as `0` and `1073741824` can map
to different values.

## Proofs

For each key, the model collects **every** matching value in the whole
trie without using the routing algorithm. A missing key produces the empty
sequence and a present key produces a singleton. This specification works
even for function values, which have no equality implementation.

The invariant requires nonempty children and indices in range. All keys in
a child select the corresponding digit and every sibling key selects another
digit. Buckets contain distinct keys and appear only at depth six.

- `empty` and `singleton` establish the invariant and initial bindings.
- `get` returns the unique value when present and `None` for an absent key.
  `contains` agrees with presence in the model.
- `insert` leaves exactly one binding for its key, including on overwrite.
  `remove` leaves none. Both preserve the invariant and every other key's
  complete sequence of values, including keys in the same bucket.
- `path` normalizes the signed remainder modulo 2³⁰ into [0, 2³⁰).
  `path_index` returns the corresponding base-32 digit in [0, 32).

Run `moon prove hashmap` and `moon test hashmap` from the module root.

## Differences from core

Core uses a generic hash, a tagged bit path, compressed singleton nodes
and bitmap-indexed sparse arrays. Here an explicit depth tracks path
exhaustion. A linked list of occupied slots at each level makes the child
and the sibling list structural subtrees for induction. Scanning a level
can visit all 32 slots. Every key has a full six-digit path.

The proofs cover the arithmetic routing model. Tests compare its digits
with bit shifts and masks on signed boundary cases. Equivalence to core's
hash function or machine-level bit operations, allocation and sharing,
and further APIs such as iteration and merging are outside this scope.
