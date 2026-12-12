///|
using @seq {type Seq}

///|
/// A persistent integer-keyed map. Branch stores one digit, its child and
/// the rest of the occupied digits at the same depth. Bucket distinguishes
/// full keys after the six digits of their paths have been exhausted.
pub enum HashMap[V] {
  Empty
  Branch(Int32, HashMap[V], HashMap[V])
  Bucket(Int32, V, HashMap[V])
}

///|
pub fn[V] HashMap::empty() -> HashMap[V] where {
  proof_ensure: result => {
    valid(result, 0) && (∀ k : Int32, !has_key(result, k))
  },
} {
  Empty
}

///|
fn[V] lookup(
  t : HashMap[V],
  key : Int32,
  depth : Int32,
) -> V? where {
  proof_decrease: t,
  proof_require: valid(t, depth),
  proof_ensure: result => get_post(t, key, result),
} {
  match t {
    Empty => None
    Bucket(k, value, rest) =>
      if k == key {
        Some(value)
      } else {
        lookup(rest, key, depth)
      }
    Branch(idx, child, rest) => {
      let digit = path_index(key, depth)
      if digit == idx {
        proof_assert !has_key(rest, key)
        lookup(child, key, depth + 1)
      } else {
        proof_assert !has_key(child, key)
        lookup(rest, key, depth)
      }
    }
  }
}

///|
pub fn[V] HashMap::get(
  self : HashMap[V],
  key : Int32,
) -> V? where {
  proof_require: valid(self, 0),
  proof_ensure: result => get_post(self, key, result),
} {
  lookup(self, key, 0)
}

///|
pub fn[V] HashMap::contains(
  self : HashMap[V],
  key : Int32,
) -> Bool where {
  proof_require: valid(self, 0),
  proof_ensure: result => result == has_key(self, key),
} {
  match self.get(key) {
    Some(_) => true
    None => false
  }
}

///|
/// Build only the suffix of a missing key's path.
fn[V] single_path(
  key : Int32,
  value : V,
  depth : Int32,
) -> HashMap[V] where {
  proof_decrease: remaining(depth),
  proof_require: 0 <= depth && depth <= 6,
  proof_ensure: result => inserted(Empty, key, value, depth, result),
} {
  if depth == 6 {
    Bucket(key, value, Empty)
  } else {
    let digit = path_index(key, depth)
    let child = single_path(key, value, depth + 1)
    proof_assert routed(child, depth, digit)
    Branch(digit, child, Empty)
  }
}

///|
pub fn[V] HashMap::singleton(
  key : Int32,
  value : V,
) -> HashMap[V] where {
  proof_ensure: result => inserted(Empty, key, value, 0, result),
} {
  single_path(key, value, 0)
}

///|
fn[V] put(
  t : HashMap[V],
  key : Int32,
  value : V,
  depth : Int32,
) -> HashMap[V] where {
  proof_decrease: t,
  proof_require: valid(t, depth),
  proof_ensure: result => inserted(t, key, value, depth, result),
} {
  match t {
    Empty => single_path(key, value, depth)
    Bucket(k, stored, rest) =>
      if k == key {
        Bucket(k, value, rest)
      } else {
        let updated = put(rest, key, value, depth)
        proof_assert !has_key(updated, k)
        Bucket(k, stored, updated)
      }
    Branch(idx, child, rest) =>
      if path_index(key, depth) == idx {
        proof_assert !has_key(rest, key)
        let updated = put(child, key, value, depth + 1)
        proof_assert routed(updated, depth, idx)
        let result = Branch(idx, updated, rest)
        proof_assert keeps_others(t, key, result)
        result
      } else {
        proof_assert !has_key(child, key)
        let updated = put(rest, key, value, depth)
        proof_assert excludes(updated, depth, idx)
        let result = Branch(idx, child, updated)
        proof_assert keeps_others(t, key, result)
        result
      }
  }
}

///|
/// Bind a key, replacing only its value if already present.
pub fn[V] HashMap::insert(
  self : HashMap[V],
  key : Int32,
  value : V,
) -> HashMap[V] where {
  proof_require: valid(self, 0),
  proof_ensure: result => inserted(self, key, value, 0, result),
} {
  put(self, key, value, 0)
}

///|
fn[V] erase(
  t : HashMap[V],
  key : Int32,
  depth : Int32,
) -> HashMap[V] where {
  proof_decrease: t,
  proof_require: valid(t, depth),
  proof_ensure: result => removed(t, key, depth, result),
} {
  match t {
    Empty => Empty
    Bucket(k, value, rest) =>
      if k == key {
        rest
      } else {
        let updated = erase(rest, key, depth)
        proof_assert !has_key(updated, k)
        Bucket(k, value, updated)
      }
    Branch(idx, child, rest) =>
      if path_index(key, depth) == idx {
        proof_assert !has_key(rest, key)
        let updated = erase(child, key, depth + 1)
        proof_assert routed(updated, depth, idx)
        match updated {
          Empty => rest
          _ => {
            let result = Branch(idx, updated, rest)
            proof_assert keeps_others(t, key, result)
            result
          }
        }
      } else {
        proof_assert !has_key(child, key)
        let updated = erase(rest, key, depth)
        proof_assert excludes(updated, depth, idx)
        let result = Branch(idx, child, updated)
        proof_assert keeps_others(t, key, result)
        result
      }
  }
}

///|
pub fn[V] HashMap::remove(
  self : HashMap[V],
  key : Int32,
) -> HashMap[V] where {
  proof_require: valid(self, 0),
  proof_ensure: result => removed(self, key, 0, result),
} {
  erase(self, key, 0)
}
