///|
test "arithmetic path agrees with the six bit slices of an Int32 hash" {
  let keys = [
    -2147483648, -1073741825, -1073741824, -40003, -1, 0, 1, 32, 0x12345678, 1073741823,
    1073741824, 2147483647,
  ]
  for key in keys {
    for depth in 0..<6 {
      let expected = ((key.reinterpret_as_uint() >> (depth * 5)) & 31U).reinterpret_as_int()
      assert_eq(path_index(key, depth), expected)
    }
  }
}

///|
test "deleting the last key prunes the entire path" {
  let result = HashSet::empty()
    .insert(-1)
    .insert(1073741823)
    .remove(-1)
    .remove(1073741823)
  guard result is Empty else { fail("expected an empty trie") }
}
