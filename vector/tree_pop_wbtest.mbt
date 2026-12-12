///|
test "last leaf follows cached and regular nodes through root promotion" {
  let first = ReadOnlyArray::makei(4, i => i)
  let last = ReadOnlyArray::makei(6, i => i + 4)
  let two : Tree[Int32] = Node([Leaf(first), Leaf(last)], Some([4, 10]))
  let tall : Tree[Int32] = Node([Node([two], Some([10]))], None)
  let (root, shift) = tall.shrink_top(15)
  assert_eq(shift, 5)
  let tail = tall.last_leaf_elements(15)
  assert_eq(tail.length(), 6)
  for i in 0..<10 {
    assert_eq(root.get(i, shift), i)
    if i >= 4 {
      assert_eq(tail[i - 4], i)
    }
  }
  let (only, new_shift) = tall.pop_rightmost_leaf(15).shrink_top(15)
  assert_eq(new_shift, 0)
  let retained = only.last_leaf_elements(new_shift)
  assert_eq(retained.length(), 4)
  for i in 0..<4 {
    assert_eq(retained[i], i)
  }
  let empty : Tree[Int32] = Empty
  let (_, zero) = empty.shrink_top(10)
  assert_eq(zero, 0)
}
