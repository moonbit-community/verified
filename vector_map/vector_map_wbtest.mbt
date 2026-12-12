///|
fn consecutive(n : Int32) -> VectorMap {
  let mut m = empty()
  for i in 0..<n {
    m = m.insert(i, 2 * i)
  }
  m
}

///|
test "insertion triggers compaction when a sparse 31-slot spine grows to 32" {
  let mut sparse = consecutive(31)
  for i in 0..<30 {
    sparse = sparse.remove(i)
  }
  assert_eq(sparse.slots, 31)
  assert_eq(sparse.length(), 1)
  assert_eq(find_slot(sparse.spine, sparse.slots, 30), 30)
  assert_eq(sparse.insert(30, 7).slots, 31)
  let rebuilt = sparse.insert(0, -1)
  assert_eq(rebuilt.slots, 2)
  assert_eq(find_slot(rebuilt.spine, rebuilt.slots, 30), 0)
  assert_eq(find_slot(rebuilt.spine, rebuilt.slots, 0), 1)
  assert_true(rebuilt.to_array() == [(30, 60), (0, -1)])
  assert_true(sparse.to_array() == [(30, 60)])
}

///|
test "32 slots survive an even split and compact on the next interior removal" {
  let mut m = consecutive(32)
  for i in 0..<16 {
    m = m.remove(i * 2)
  }
  assert_eq(m.length(), 16)
  assert_eq(m.slots, 32)
  let rebuilt = m.remove(1)
  assert_eq(rebuilt.slots, 15)
  assert_eq(rebuilt.length(), 15)
  for i, pair in rebuilt.to_array() {
    let k = 2 * i + 3
    assert_true(pair == (k, 2 * k))
    assert_eq(find_slot(rebuilt.spine, rebuilt.slots, k), i)
    assert_true(rebuilt.get(k) == Some(2 * k))
  }
}

///|
test "removing the last entry trims all consecutive holes before deciding to compact" {
  let m = consecutive(5).remove(3).remove(2)
  assert_eq(m.slots, 5)
  let shorter = m.remove(4)
  assert_eq(shorter.slots, 2)
  assert_eq(shorter.remove(0).remove(1).slots, 0)
  let mut half = consecutive(32)
  for i in 0..<16 {
    half = half.remove(i)
  }
  // At 31 slots the strict majority of holes is permitted again.
  assert_eq(half.remove(31).slots, 31)
}
