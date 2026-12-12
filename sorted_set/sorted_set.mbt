///|
using @fset {type Fset}

///|
/// A persistent ordered set with cached subtree sizes. Keys must have a
/// total order. The proofs use mathematical integers, so size arithmetic
/// (including the balance thresholds) must fit in Int32 at runtime.
pub enum SortedSet[T] {
  Empty
  Node(SortedSet[T], T, SortedSet[T], Int32)
}

///|
#proof_pure
pub fn[T] SortedSet::length(self : SortedSet[T]) -> Int32 {
  match self {
    Empty => 0
    Node(_, _, _, n) => n
  }
}

///|
#as_free_fn
#warnings("-unused_trait_bound")
pub fn[T : Compare] SortedSet::empty() -> SortedSet[T] where {
  proof_ensure: result => {
    result.length() == 0 && set_inv(result) && result.model() == Fset::empty()
  },
} {
  Empty
}

///|
pub fn[T : Compare] SortedSet::contains(
  self : SortedSet[T],
  value : T,
) -> Bool where {
  proof_decrease: self,
  proof_require: set_inv(self),
  proof_ensure: result => result == self.model().mem(value),
} {
  match self {
    Empty => false
    Node(l, x, r, _) =>
      if value < x {
        l.contains(value)
      } else if x < value {
        r.contains(value)
      } else {
        true
      }
  }
}

///|
pub fn[T : Compare] SortedSet::insert(
  self : SortedSet[T],
  value : T,
) -> SortedSet[T] where {
  proof_decrease: self,
  proof_require: set_inv(self),
  proof_ensure: result => insert_post(self, value, result),
} {
  match self {
    Empty => create(Empty, value, Empty)
    Node(l, x, r, _) =>
      if value < x {
        let next = l.insert(value)
        proof_assert all_lt(next.model(), x)
        proof_assert 0 <= r.length() &&
          l.length() <= next.length() &&
          next.length() <= l.length() + 1
        proof_assert balance_pre(next, x, r)
        balance(next, x, r)
      } else if x < value {
        let next = r.insert(value)
        proof_assert all_gt(x, next.model())
        proof_assert 0 <= l.length() &&
          r.length() <= next.length() &&
          next.length() <= r.length() + 1
        proof_assert balance_pre(l, x, next)
        balance(l, x, next)
      } else {
        proof_assert value == x
        proof_assert self.model().mem(value)
        self
      }
  }
}

///|
/// Remove the least element from a nonempty set and return it with the rest.
fn[T : Compare] take_min(
  t : SortedSet[T],
) -> (T, SortedSet[T]) where {
  proof_decrease: t,
  proof_require: set_inv(t),
  proof_require: t.length() > 0,
  proof_ensure: result => take_min_post(t, result),
} {
  match t {
    Empty => panic()
    Node(l, y, r, _) =>
      match l {
        Empty => (y, r)
        Node(_, _, _, _) => {
          let (m, next) = take_min(l)
          proof_assert l.model() == next.model().add(m)
          proof_assert balance_pre(next, y, r)
          let rest = balance(next, y, r)
          let result = (m, rest)
          proof_assert take_min_post(t, result)
          result
        }
      }
  }
}

///|
/// Replace an internal key with its successor, then rebalance the search path.
pub fn[T : Compare] SortedSet::remove(
  self : SortedSet[T],
  value : T,
) -> SortedSet[T] where {
  proof_decrease: self,
  proof_require: set_inv(self),
  proof_ensure: result => remove_post(self, value, result),
} {
  match self {
    Empty => Empty
    Node(l, x, r, _) =>
      if value < x {
        let next = l.remove(value)
        proof_assert all_lt(next.model(), x)
        proof_assert 0 <= next.length() &&
          next.length() <= l.length() &&
          l.length() <= next.length() + 1
        proof_assert balance_pre(next, x, r)
        balance(next, x, r)
      } else if x < value {
        let next = r.remove(value)
        proof_assert all_gt(x, next.model())
        proof_assert 0 <= next.length() &&
          next.length() <= r.length() &&
          r.length() <= next.length() + 1
        proof_assert balance_pre(l, x, next)
        balance(l, x, next)
      } else {
        proof_assert value == x
        match r {
          Empty => l
          Node(_, _, _, _) => {
            let (s, next) = take_min(r)
            proof_assert r.model() == next.model().add(s)
            proof_assert balance_pre(l, s, next)
            balance(l, s, next)
          }
        }
      }
  }
}
