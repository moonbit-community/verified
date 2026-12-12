///|
/// Recompute each subtree's size independently of the cache while collecting
/// its keys in order.
fn checked_keys(t : SortedSet[Int32]) -> Array[Int32] raise {
  let keys = []
  fn visit(t : SortedSet[Int32]) -> Int32 raise {
    match t {
      Empty => 0
      Node(l, x, r, n) => {
        let a = visit(l)
        keys.push(x)
        let b = visit(r)
        assert_true(n == a + b + 1)
        assert_true(a + b < 2 || (a <= 3 * b && b <= 3 * a))
        a + b + 1
      }
    }
  }
  assert_true(visit(t) == t.length())
  for i in 1..<keys.length() {
    assert_true(keys[i - 1] < keys[i])
  }
  keys
}

///|
test "core deletion regression and persistence" {
  let mut t : SortedSet[Int32] = SortedSet::empty()
  for x in [1, 0, 5, 3, 6, 2, 7] {
    t = t.insert(x)
  }
  let result = t.remove(0)
  assert_true(checked_keys(result) == [1, 2, 3, 5, 6, 7])
  assert_true(
    result
    is Node(
      Node(Empty, 1, Node(Empty, 2, Empty, _), _),
      3,
      Node(Node(Empty, 5, Empty, _), 6, Node(Empty, 7, Empty, _), _),
      _,
    ),
  )
  assert_true(!result.contains(0))
  assert_true(checked_keys(t) == [0, 1, 2, 3, 5, 6, 7])
}

///|
test "ordered, reverse and permuted updates preserve the invariants" {
  for step in [1, 126, 43] {
    let mut t : SortedSet[Int32] = SortedSet::empty()
    for i in 0..<127 {
      let x = i * step % 127
      assert_true(!t.contains(x))
      t = t.insert(x)
      assert_true(t.contains(x))
      assert_true(t.length() == i + 1)
      assert_true(checked_keys(t.insert(x)) == checked_keys(t))
    }
    for i in 0..<127 {
      let x = i * 71 % 127
      assert_true(t.contains(x))
      t = t.remove(x)
      assert_true(!t.contains(x))
      assert_true(t.length() == 126 - i)
      assert_true(checked_keys(t.remove(x)) == checked_keys(t))
    }
  }
}

///|
test "double rotation when the inner subtree is twice the outer size" {
  // The last insert makes the heavier child hold four keys. A single
  // rotation would leave subtrees of sizes 1 and 4, violating the 3:1 bound.
  for order in [[5, 2, 6, 1, 3, 4], [2, 5, 1, 6, 4, 3]] {
    let mut t : SortedSet[Int32] = SortedSet::empty()
    for x in order {
      t = t.insert(x)
    }
    assert_true(checked_keys(t) == [1, 2, 3, 4, 5, 6])
  }
}
