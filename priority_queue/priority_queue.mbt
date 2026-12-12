///|
/// A persistent complete max-heap. Each node caches its size, its height, and
/// whether every level is full. Updates copy only the paths they visit.
pub enum PriorityQueue[T] {
  Empty
  Node(T, PriorityQueue[T], PriorityQueue[T], Int32, Int32, Bool)
}

///|
#proof_pure
fn[T] height(q : PriorityQueue[T]) -> Int32 {
  match q {
    Empty => 0
    Node(_, _, _, _, h, _) => h
  }
}

///|
#proof_pure
fn[T] perfect(q : PriorityQueue[T]) -> Bool {
  match q {
    Empty => true
    Node(_, _, _, _, _, full) => full
  }
}

///|
// Compare is used only by the heap-order contract.
#warnings("-unused_trait_bound")
#as_free_fn
pub fn[T : Compare] PriorityQueue::empty() -> PriorityQueue[T] where {
  proof_ensure: q => heap_inv(q) && size(q) == 0,
} {
  Empty
}

///|
// Compare is used only by the heap-order contract.
#warnings("-unused_trait_bound")
pub fn[T : Compare] PriorityQueue::length(
  self : PriorityQueue[T],
) -> Int32 where {
  proof_require: heap_inv(self),
  proof_ensure: result => result == size(self),
} {
  match self {
    Empty => 0
    Node(_, _, _, n, _, _) => n
  }
}

///|
pub fn[T] PriorityQueue::is_empty(
  self : PriorityQueue[T],
) -> Bool where {
  proof_ensure: result => result == (size(self) == 0),
} {
  match self {
    Empty => true
    Node(_, _, _, _, _, _) => false
  }
}

///|
// Compare is used only by the heap-order contract.
#warnings("-unused_trait_bound")
pub fn[T : Compare] PriorityQueue::peek(
  self : PriorityQueue[T],
) -> T? where {
  proof_require: heap_inv(self),
  proof_ensure: result => peek_post(self, result),
} {
  match self {
    Empty => None
    Node(x, _, _, _, _, _) => Some(x)
  }
}

///|
fn[T : Compare] link(
  x : T,
  l : PriorityQueue[T],
  r : PriorityQueue[T],
) -> PriorityQueue[T] where {
  proof_require: heap_inv(l) && heap_inv(r),
  proof_require: below(l, x) && below(r, x),
  proof_require: complete_pair(l, r),
  proof_ensure: result => link_post(x, l, r, result),
} {
  let full = height(l) == height(r) && perfect(l) && perfect(r)
  Node(x, l, r, 1 + l.length() + r.length(), 1 + height(l), full)
}

///|
/// Insert at the next vacant position in level order, keeping the larger
/// element at each node and passing the smaller one down.
pub fn[T : Compare] PriorityQueue::push(
  self : PriorityQueue[T],
  value : T,
) -> PriorityQueue[T] where {
  proof_decrease: self,
  proof_require: heap_inv(self),
  proof_require: size(self) < 2147483647,
  proof_ensure: result => push_post(self, value, result),
} {
  match self {
    Empty => link(value, Empty, Empty)
    Node(x, l, r, _, _, _) => {
      let (high, low) = if x >= value { (x, value) } else { (value, x) }
      // On a level shared by both children, a full right subtree means
      // the next insertion starts a new level on the left.
      let go_left = if height(l) == height(r) {
        perfect(r)
      } else {
        !perfect(l)
      }
      let res = if go_left {
        let next = l.push(low)
        link(high, next, r)
      } else {
        let next = r.push(low)
        link(high, l, next)
      }
      proof_assert height(res) == next_height(self)
      proof_assert ∀ y : T, below(res, y) == fits(self, value, y)
      proof_assert ∀ y : T, count(res, y) == count(self, y) + hit(value, y)
      res
    }
  }
}

///|
/// The last occupied position is in the taller subtree. At equal heights
/// both children reach the final level, so the last position is on the right.
fn[T : Compare] remove_last(
  q : PriorityQueue[T],
) -> (T, PriorityQueue[T]) where {
  proof_decrease: q,
  proof_require: heap_inv(q) && size(q) > 0,
  proof_ensure: result => remove_last_post(q, result),
} {
  match q {
    Empty => panic()
    Node(x, l, r, _, _, _) =>
      if height(l) == 0 {
        (x, Empty)
      } else if height(l) > height(r) {
        let (last, next) = remove_last(l)
        (last, link(x, next, r))
      } else {
        let (last, next) = remove_last(r)
        (last, link(x, l, next))
      }
  }
}

///|
/// Promote the larger child until the replacement fits at the current root.
fn[T : Compare] sift(
  q : PriorityQueue[T],
  value : T,
) -> PriorityQueue[T] where {
  proof_decrease: q,
  proof_require: heap_inv(q) && size(q) > 0,
  proof_ensure: result => sift_post(q, value, result),
} {
  match q {
    Empty => panic()
    Node(x, l, r, _, _, _) => {
      let res = match l {
        Empty => {
          proof_assert size(r) == 0
          link(value, l, r)
        }
        Node(a, _, _, _, _, _) =>
          match r {
            Empty =>
              if value >= a {
                link(value, l, r)
              } else {
                link(a, sift(l, value), r)
              }
            Node(b, _, _, _, _, _) =>
              if value >= a && value >= b {
                link(value, l, r)
              } else if a >= b {
                link(a, sift(l, value), r)
              } else {
                link(b, l, sift(r, value))
              }
          }
      }
      proof_assert ∀ y : T, fits(q, value, y) → below(res, y)
      proof_assert ∀ y : T,
        count(res, y) + hit(x, y) == count(q, y) + hit(value, y)
      res
    }
  }
}

///|
/// Remove one maximum. Move the last value to the root and sift it down.
pub fn[T : Compare] PriorityQueue::pop(
  self : PriorityQueue[T],
) -> PriorityQueue[T]? where {
  proof_require: heap_inv(self),
  proof_ensure: result => pop_post(self, result),
} {
  match self {
    Empty => None
    Node(x, _, _, _, _, _) => {
      let (last, trimmed) = remove_last(self)
      proof_assert peek_post(self, Some(x))
      match trimmed {
        Empty => Some(Empty)
        Node(_, _, _, _, _, _) => {
          proof_assert has_root(trimmed, x)
          let rest = sift(trimmed, last)
          proof_assert ∀ y : T, count(self, y) == count(rest, y) + hit(x, y)
          Some(rest)
        }
      }
    }
  }
}
