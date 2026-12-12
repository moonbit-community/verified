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

///|
test "short right edge becomes an interior child on append" {
  // At 2 children the root has room, at 32 it must grow a level.
  for width in [2, 32] {
    let children = ReadOnlyArray::makei(width, i => {
      let len = if i + 1 == width { 1 } else { 32 }
      Tree::Leaf(ReadOnlyArray::makei(len, j => i * 32 + j))
    })
    let left = Tree::Node(children, None)
    let offset = (width - 1) * 32 + 1
    let right = ReadOnlyArray::makei(32, i => offset + i)
    let (tree, shift) = left.append_right_leaf(5, right)
    let updated = tree.set(offset, shift, -1)
    for i in 0..<(offset + 32) {
      assert_eq(tree.get(i, shift), i)
      assert_eq(updated.get(i, shift), if i == offset { -1 } else { i })
    }
  }
}

///|
test "a unary path taller than an Int32 uses the entire index" {
  // At shift 35 every valid Int32 index fits in the first child. A hardware
  // shift masks 35 to 3 and would select a nonexistent second child at 8.
  let leaf = ReadOnlyArray::makei(32, i => i)
  let tree = new_branch_left(leaf, 35)
  let edited = tree.set(8, 35, -1)
  assert_eq(edited.get(8, 35), -1)
  assert_eq(tree.get(8, 35), 8)
}

///|
test "repeated partial appends update cached ends through root growth" {
  let mut tree : Tree[Int32] = Leaf([0])
  let mut shift = 0
  let mut size = 1
  for step in 0..<128 {
    let n = 1 + (step * 17 + 31) % 32
    let block = ReadOnlyArray::makei(n, i => size + i)
    let (next, depth) = tree.append_right_leaf(shift, block)
    assert_eq(tree.size(shift), size)
    assert_eq(tree.get(size - 1, shift), size - 1)
    size += n
    assert_eq(next.size(depth), size)
    for i in 0..<size {
      assert_eq(next.get(i, depth), i)
    }
    tree = next
    shift = depth
  }
  assert_true(shift >= 10)
}
