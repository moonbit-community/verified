///|
test "array copies preserve every untouched slot and the original" {
  for n in 0..<=32 {
    let source = ReadOnlyArray::makei(n, i => i)
    let extended = immutable_push(source, -1)
    assert_eq(extended.length(), n + 1)
    assert_eq(extended[n], -1)
    for i in 0..<n {
      assert_eq(extended[i], i)
      let changed = immutable_set(source, i, -1)
      assert_eq(changed.length(), n)
      for j in 0..<n {
        assert_eq(changed[j], if j == i { -1 } else { j })
        assert_eq(source[j], j)
      }
    }
    for start in 0..<=n {
      for stop in start..<=n {
        let slice = immutable_slice(source, start, stop)
        assert_eq(slice.length(), stop - start)
        for j in 0..<slice.length() {
          assert_eq(slice[j], start + j)
        }
      }
    }
  }
}
