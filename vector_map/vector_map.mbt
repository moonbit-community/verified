///|
using @seq {type Seq}

///|
/// The newest slot is at the head, so appending preserves existing slots.
priv enum Spine {
  Nil
  Hole(Spine)
  Live(Int32, Int32, Spine)
}

///|
/// Persistent insertion-ordered map with integer keys and values.
struct VectorMap {
  spine : Spine
  slots : Int32
  size : Int32
}

///|
#as_free_fn
pub fn VectorMap::empty() -> VectorMap where {
  proof_ensure: r => valid(r) && r.slots == 0 && r.size == 0,
} {
  { spine: Nil, slots: 0, size: 0, }
}

///|
pub fn VectorMap::length(
  self : VectorMap,
) -> Int32 where {
  proof_require: valid(self),
  proof_ensure: n => {
    n == live(self.spine) &&
    @mathint.int_model(n) == entries(self.spine).length()
  },
} {
  self.size
}

///|
/// Evaluate the key-to-slot index directly from the spine.
fn find_slot(
  s : Spine,
  slots : Int32,
  key : Int32,
) -> Int32 where {
  proof_decrease: s,
  proof_require: slots == width(s),
  proof_ensure: i => i == position(s, key) && index_ok(s, key),
} {
  proof_assert index_ok(s, key)
  match s {
    Nil => -1
    Hole(t) => find_slot(t, slots - 1, key)
    Live(k, _, t) =>
      if k == key {
        slots - 1
      } else {
        find_slot(t, slots - 1, key)
      }
  }
}

///|
/// The index proof rules out both end-of-spine and tombstones at the slot.
fn read_slot(
  s : Spine,
  slots : Int32,
  i : Int32,
) -> Int32 where {
  proof_decrease: s,
  proof_require: slots == width(s),
  proof_require: occupied(s, i),
  proof_ensure: result => slot_value(s, i, result),
} {
  match s {
    Nil => panic()
    Hole(t) => read_slot(t, slots - 1, i)
    Live(_, v, t) => if i == slots - 1 { v } else { read_slot(t, slots - 1, i) }
  }
}

///|
pub fn VectorMap::get(
  self : VectorMap,
  key : Int32,
) -> Int32? where {
  proof_require: valid(self),
  proof_ensure: r => get_post(self.spine, key, r),
} {
  let i = find_slot(self.spine, self.slots, key)
  if i < 0 {
    None
  } else {
    proof_assert holds(self.spine, i, key, value_of(self.spine, key))
    Some(read_slot(self.spine, self.slots, i))
  }
}

///|
/// Rebuild only live slots, keeping their original order.
fn compact(
  s : Spine,
) -> Spine where {
  proof_decrease: s,
  proof_require: unique(s),
  proof_ensure: r => compact_post(s, r),
} {
  match s {
    Nil => Nil
    Hole(t) => compact(t)
    Live(k, v, t) => {
      let next = compact(t)
      proof_assert index_ok(t, k)
      proof_assert position(next, k) == -1
      Live(k, v, next)
    }
  }
}

///|
fn trim(
  s : Spine,
  slots : Int32,
) -> (Spine, Int32) where {
  proof_decrease: s,
  proof_require: unique(s) && slots == width(s),
  proof_ensure: r => trim_post(s, r),
} {
  match s {
    Hole(t) => trim(t, slots - 1)
    _ => (s, slots)
  }
}

///|
fn normalize(
  s : Spine,
  slots : Int32,
  size : Int32,
) -> VectorMap where {
  proof_require: unique(s) && trimmed(s),
  proof_require: slots == width(s) && size == live(s),
  proof_ensure: r => normalize_post(s, r),
} {
  if slots >= 32 && slots - size > size {
    let spine = compact(s)
    proof_assert 0 <= live(s)
    { spine, slots: size, size, }
  } else {
    { spine: s, slots, size, }
  }
}

///|
fn overwrite(
  s : Spine,
  key : Int32,
  value : Int32,
) -> Spine where {
  proof_decrease: s,
  proof_require: unique(s) && 0 <= position(s, key),
  proof_ensure: r => overwrite_post(s, key, value, r),
} {
  match s {
    Nil => panic()
    Hole(t) => Hole(overwrite(t, key, value))
    Live(k, v, t) =>
      if k == key {
        Live(k, value, t)
      } else {
        Live(k, v, overwrite(t, key, value))
      }
  }
}

///|
fn punch(
  s : Spine,
  key : Int32,
) -> Spine where {
  proof_decrease: s,
  proof_require: unique(s) && 0 <= position(s, key),
  proof_ensure: r => punch_post(s, key, r),
} {
  match s {
    Nil => panic()
    Hole(t) => Hole(punch(t, key))
    Live(k, v, t) => if k == key { Hole(t) } else { Live(k, v, punch(t, key)) }
  }
}

///|
pub fn VectorMap::insert(
  self : VectorMap,
  key : Int32,
  value : Int32,
) -> VectorMap where {
  proof_require: valid(self),
  proof_ensure: r => insert_post(self, key, value, r),
} {
  let i = find_slot(self.spine, self.slots, key)
  if i >= 0 {
    let spine = overwrite(self.spine, key, value)
    { spine, slots: self.slots, size: self.size, }
  } else {
    let pending = Live(key, value, self.spine)
    normalize(pending, self.slots + 1, self.size + 1)
  }
}

///|
pub fn VectorMap::remove(
  self : VectorMap,
  key : Int32,
) -> VectorMap where {
  proof_require: valid(self),
  proof_ensure: r => remove_post(self, key, r),
} {
  let i = find_slot(self.spine, self.slots, key)
  if i < 0 {
    self
  } else {
    let pending = punch(self.spine, key)
    let (spine, slots) = trim(pending, self.slots)
    let result = normalize(spine, slots, self.size - 1)
    proof_assert index_ok(spine, key)
    proof_assert index_ok(result.spine, key)
    result
  }
}

///|
/// Traverse the reverse spine and return its live entries in insertion order.
pub fn VectorMap::to_array(self : VectorMap) -> Array[(Int32, Int32)] {
  let result = []
  for s = self.spine {
    match s {
      Nil => break
      Hole(t) => continue t
      Live(k, v, t) => {
        result.push((k, v))
        continue t
      }
    }
  }
  result.rev_in_place()
  result
}
