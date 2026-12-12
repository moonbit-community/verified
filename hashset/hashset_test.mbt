///|
test "inserting and removing preserve old versions and neighboring paths" {
  let empty = @hashset.HashSet::empty()
  let singleton = empty.insert(0)
  let mut trie = singleton
  // Each key diverges from 0 at a different depth.
  let keys = [1, 32, 1024, 32768, 1048576, 33554432]
  for key in keys {
    trie = trie.insert(key)
  }
  let removed = trie.remove(0).remove(31)
  assert_false(empty.contains(0))
  assert_true(singleton.contains(0))
  assert_true(trie.contains(0))
  assert_false(removed.contains(0))
  for key in keys {
    assert_false(singleton.contains(key))
    assert_true(removed.contains(key))
  }
}

///|
test "four distinct keys sharing all six digits, including duplicate insert" {
  let keys = [0, 1073741824, -1073741824, -2147483648]
  let mut trie = @hashset.HashSet::empty()
  for key in keys {
    trie = trie.insert(key).insert(key)
  }
  for removed in keys {
    let updated = trie.remove(removed)
    for key in keys {
      assert_true(trie.contains(key))
      assert_eq(updated.contains(key), key != removed)
    }
  }
}

///|
test "all 32 slots occupied with colliding and noncolliding keys" {
  let mut trie = @hashset.HashSet::empty()
  for i in 0..<32 {
    trie = trie.insert(i).insert(i - 1073741824).insert(i + 32)
  }
  for i in 0..<32 {
    trie = trie.remove(i)
  }
  for i in 0..<32 {
    assert_false(trie.contains(i))
    assert_true(trie.contains(i - 1073741824))
    assert_true(trie.contains(i + 32))
    assert_false(trie.contains(i + 64))
  }
}
