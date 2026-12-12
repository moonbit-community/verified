///|
test "updates preserve snapshots across shared path prefixes" {
  let empty : @hashmap.HashMap[Int32] = @hashmap.HashMap::empty()
  let original = empty.insert(0, -1)
  let mut trie = original
  // Each key diverges from 0 at a different depth.
  let keys = [1, 32, 1024, 32768, 1048576, 33554432]
  for key in keys {
    trie = trie.insert(key, key + 1)
  }
  let updated = trie.insert(0, 9)
  let removed = updated.remove(0).remove(31)
  assert_false(empty.contains(0))
  assert_true(original.get(0) is Some(-1))
  assert_true(trie.get(0) is Some(-1))
  assert_true(updated.get(0) is Some(9))
  assert_true(removed.get(0) is None)
  for key in keys {
    assert_false(original.contains(key))
    guard removed.get(key) is Some(value) else {
      fail("lost a neighboring key")
    }
    assert_eq(value, key + 1)
  }
}

///|
test "overwrite and delete each member of a four-key collision bucket" {
  let keys = [0, 1073741824, -1073741824, -2147483648]
  let mut trie = @hashmap.HashMap::empty()
  for key in keys {
    trie = trie.insert(key, key)
  }
  for changed in keys {
    let updated = trie.insert(changed, 99)
    let removed = updated.remove(changed)
    for key in keys {
      guard trie.get(key) is Some(original) else { fail("lost original") }
      assert_eq(original, key)
      guard updated.get(key) is Some(value) else { fail("lost updated key") }
      if changed == key {
        assert_eq(value, 99)
        assert_true(removed.get(key) is None)
      } else {
        assert_eq(value, key)
        guard removed.get(key) is Some(other) else {
          fail("lost collision peer")
        }
        assert_eq(other, key)
      }
    }
  }
}

///|
test "present optional value is distinct from an absent binding" {
  let single : @hashmap.HashMap[String?] = @hashmap.HashMap::singleton(-1, None)
  let two = single.insert(1073741823, Some("foo"))
  assert_true(single.contains(-1))
  assert_true(single.get(-1) is Some(None))
  assert_true(single.get(1073741823) is None)
  assert_true(two.get(1073741823) is Some(Some("foo")))
  assert_true(two.remove(-1).get(1073741823) is Some(Some("foo")))
}

///|
test "all root slots occupied with colliding and noncolliding keys" {
  let mut trie = @hashmap.HashMap::empty()
  for i in 0..<32 {
    trie = trie
      .insert(i, i)
      .insert(i - 1073741824, 100 + i)
      .insert(i + 32, 200 + i)
  }
  for i in 0..<32 {
    trie = trie.remove(i)
  }
  for i in 0..<32 {
    assert_false(trie.contains(i))
    guard trie.get(i - 1073741824) is Some(colliding) else {
      fail("lost collision")
    }
    guard trie.get(i + 32) is Some(sibling) else { fail("lost sibling") }
    assert_eq(colliding, 100 + i)
    assert_eq(sibling, 200 + i)
    assert_false(trie.contains(i + 64))
  }
}

///|
test "values need no equality implementation" {
  let one = @hashmap.HashMap::singleton(7, fn(x : Int32) { x + 1 })
  let two = one.insert(7, fn(x) { x * 2 })
  guard one.get(7) is Some(increment) else { fail("missing increment") }
  guard two.get(7) is Some(double) else { fail("missing double") }
  assert_eq(increment(4), 5)
  assert_eq(double(4), 8)
  assert_false(two.remove(7).contains(7))
}
