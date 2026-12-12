///|
test "overwrite preserves insertion order and re-insertion appends" {
  let first = @vector_map.empty().insert(4, 1).insert(-3, 0).insert(0, 8)
  let overwrite = first.insert(-3, 7)
  let removed = overwrite.remove(-3)
  let reinserted = removed.insert(-3, 9)
  @debug.assert_eq(first.to_array(), [(4, 1), (-3, 0), (0, 8)])
  @debug.assert_eq(overwrite.to_array(), [(4, 1), (-3, 7), (0, 8)])
  @debug.assert_eq(removed.get(-3), None)
  @debug.assert_eq(removed.remove(99).to_array(), [(4, 1), (0, 8)])
  @debug.assert_eq(reinserted.to_array(), [(4, 1), (0, 8), (-3, 9)])
  @debug.assert_eq(first.get(-3), Some(0))
}

///|
test "mixed edits agree with the insertion-ordered built-in map" {
  let expected : Map[Int32, Int32] = Map([])
  let mut actual = @vector_map.empty()
  for i in 0..<1200 {
    let key = (i * 37 + i / 7) % 67 - 33
    if (i / 11 + i) % 5 < 2 {
      actual = actual.remove(key)
      expected.remove(key)
    } else {
      actual = actual.insert(key, -i)
      expected[key] = -i
    }
    assert_eq(actual.length(), expected.length())
    @debug.assert_eq(actual.get(key), expected.get(key))
    @debug.assert_eq(actual.to_array(), expected.to_array())
  }
}
