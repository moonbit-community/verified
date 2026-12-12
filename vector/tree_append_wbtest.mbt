///|
test "appending two leaves preserves every lookup for lengths 1 through 32" {
  for p in 1..<=32 {
    for q in 1..<=32 {
      let left : Tree[Int32] = Leaf(ReadOnlyArray::makei(p, i => i))
      let right = ReadOnlyArray::makei(q, i => p + i)
      let (tree, shift) = left.append_right_leaf(0, right)
      for i in 0..<(p + q) {
        assert_eq(tree.get(i, shift), i)
      }
    }
  }
}

///|
test "branch search selects the first cumulative size above the index" {
  for n in 1..<=32 {
    let sizes = ReadOnlyArray::makei(n, i => (i + 1) * (i + 2) / 2)
    for i in 0..<n {
      let start = if i == 0 { 0 } else { sizes[i - 1] }
      for index in start..<sizes[i] {
        assert_eq(get_branch_index(sizes, index), i)
      }
    }
  }
}
