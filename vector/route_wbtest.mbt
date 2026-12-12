///|
test "radix routing at every representable branch boundary" {
  for shift in [5, 10, 15, 20, 25, 30] {
    let width = 1 << shift
    let branches = if shift == 30 { 2 } else { 32 }
    for child in 0..<branches {
      for within in [0, 1, width / 2, width - 1] {
        let index = (child << shift) + within
        let (i, sub) = regular_slot(index, shift)
        assert_eq(i, child)
        assert_eq(sub, within)
      }
    }
  }
  let (i, sub) = regular_slot(2147483647, 35)
  assert_eq(i, 0)
  assert_eq(sub, 2147483647)
}
