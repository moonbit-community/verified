# VectorMap

This package models the insertion order and tombstone policy of
`moonbitlang/core/immut/vector_map` for integer keys and values. It stores
the newest slot at the head of a persistent linked list and computes the
key-to-slot index by scanning that list. Core uses a persistent vector and a
hash map. The model has linear lookup and update costs and does not verify
those two underlying data structures.

## What the proof covers

- `empty`, `length`, `get`, `insert` and `remove` preserve unique keys,
  exact cached counts and a live last slot whenever the spine is nonempty.
- Lookup returns the pair's value at its insertion-order rank. Each indexed
  slot holds its key and value, and every live slot has the matching index.
- Overwriting preserves positions. A new key, including one previously
  removed, goes last. Removal leaves interior holes and trims trailing holes.
- Insertions and removals compact when at least 32 slots remain and holes
  strictly outnumber live entries. The rebuilt spine has no holes, keeps the
  ordered sequence of pairs and assigns each key its former live rank.

`to_array` is a testable view of the spine outside the formal proof. Tests
compare it with the built-in ordered map and exercise both sides of the
31-to-32-slot boundary. The package introduces no axiomatized operations.

Run `moon prove vector_map` and `moon test vector_map` from the module root.
