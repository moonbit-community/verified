///|
using @fset {type Fset}

///|
/// A persistent integer trie. A branch stores one occupied slot, its child
/// and the rest of the sparse slots at the same depth. At depth six the
/// occupied path is exhausted and a bucket distinguishes colliding keys.
pub enum HashSet {
  Empty
  Branch(Int32, HashSet, HashSet)
  Bucket(Int32, HashSet)
}

///|
pub fn HashSet::empty() -> HashSet where {
  proof_ensure: result => {
    valid(result, 0) && model(result) == @fset.fset_empty()
  },
} {
  Empty
}

///|
fn lookup(
  t : HashSet,
  key : Int32,
  depth : Int32,
) -> Bool where {
  proof_decrease: t,
  proof_require: valid(t, depth),
  proof_ensure: result => result == model(t).mem(key),
} {
  match t {
    Empty => false
    Bucket(k, rest) => if k == key { true } else { lookup(rest, key, depth) }
    Branch(idx, child, rest) => {
      let digit = path_index(key, depth)
      if digit == idx {
        proof_assert !model(rest).mem(key)
        lookup(child, key, depth + 1)
      } else {
        proof_assert !model(child).mem(key)
        lookup(rest, key, depth)
      }
    }
  }
}

///|
pub fn HashSet::contains(
  self : HashSet,
  key : Int32,
) -> Bool where {
  proof_require: valid(self, 0),
  proof_ensure: result => result == model(self).mem(key),
} {
  lookup(self, key, 0)
}

///|
/// Build only the suffix of a missing key's path.
fn single_path(
  key : Int32,
  depth : Int32,
) -> HashSet where {
  proof_decrease: remaining(depth),
  proof_require: 0 <= depth && depth <= 6,
  proof_ensure: result => inserted(Empty, key, depth, result),
} {
  if depth == 6 {
    Bucket(key, Empty)
  } else {
    let digit = path_index(key, depth)
    let child = single_path(key, depth + 1)
    proof_assert routed(child, depth, digit)
    Branch(digit, child, Empty)
  }
}

///|
fn add(
  t : HashSet,
  key : Int32,
  depth : Int32,
) -> HashSet where {
  proof_decrease: t,
  proof_require: valid(t, depth),
  proof_ensure: result => inserted(t, key, depth, result),
} {
  match t {
    Empty => single_path(key, depth)
    Bucket(k, rest) =>
      if k == key {
        t
      } else {
        let updated = add(rest, key, depth)
        proof_assert !model(updated).mem(k)
        Bucket(k, updated)
      }
    Branch(idx, child, rest) =>
      if path_index(key, depth) == idx {
        let updated = add(child, key, depth + 1)
        proof_assert routed(updated, depth, idx)
        proof_assert ∀ x : Int32,
          model(updated).union(model(rest)).mem(x) == model(t).add(key).mem(x)
        Branch(idx, updated, rest)
      } else {
        let updated = add(rest, key, depth)
        proof_assert excludes(updated, depth, idx)
        proof_assert ∀ x : Int32,
          model(child).union(model(updated)).mem(x) == model(t).add(key).mem(x)
        Branch(idx, child, updated)
      }
  }
}

///|
pub fn HashSet::insert(
  self : HashSet,
  key : Int32,
) -> HashSet where {
  proof_require: valid(self, 0),
  proof_ensure: result => inserted(self, key, 0, result),
} {
  add(self, key, 0)
}

///|
fn erase(
  t : HashSet,
  key : Int32,
  depth : Int32,
) -> HashSet where {
  proof_decrease: t,
  proof_require: valid(t, depth),
  proof_ensure: result => removed(t, key, depth, result),
} {
  match t {
    Empty => Empty
    Bucket(k, rest) =>
      if k == key {
        proof_assert ∀ x : Int32,
          model(rest).mem(x) == model(t).remove(key).mem(x)
        rest
      } else {
        let updated = erase(rest, key, depth)
        proof_assert !model(updated).mem(k)
        proof_assert ∀ x : Int32,
          model(updated).add(k).mem(x) == model(t).remove(key).mem(x)
        Bucket(k, updated)
      }
    Branch(idx, child, rest) =>
      if path_index(key, depth) == idx {
        proof_assert !model(rest).mem(key)
        let updated = erase(child, key, depth + 1)
        proof_assert routed(updated, depth, idx)
        proof_assert ∀ x : Int32,
          model(updated).union(model(rest)).mem(x) ==
            model(t).remove(key).mem(x)
        match updated {
          Empty => rest
          _ => Branch(idx, updated, rest)
        }
      } else {
        proof_assert !model(child).mem(key)
        let updated = erase(rest, key, depth)
        proof_assert excludes(updated, depth, idx)
        proof_assert ∀ x : Int32,
          model(child).union(model(updated)).mem(x) ==
            model(t).remove(key).mem(x)
        Branch(idx, child, updated)
      }
  }
}

///|
/// Remove one key and prune any branches left without children.
pub fn HashSet::remove(
  self : HashSet,
  key : Int32,
) -> HashSet where {
  proof_require: valid(self, 0),
  proof_ensure: result => removed(self, key, 0, result),
} {
  erase(self, key, 0)
}
