///|
test "replacing and removing nested children preserves partial siblings" {
  let a : Tree[Int32] = Leaf([0, 1])
  let b : Tree[Int32] = Leaf([2])
  let c : Tree[Int32] = Leaf([3, 4, 5])
  let left = Tree::Node([a], None)
  let right = Tree::Node([b, c], Some([1, 4]))
  let original = Tree::Node([left, right], Some([2, 6]))
  for cut in 0..<6 {
    let updated = original.set(cut, 10, -1)
    let first = updated.pop_rightmost_leaf(10)
    let second = first.pop_rightmost_leaf(10)
    for i in 0..<6 {
      let expected = if i == cut { -1 } else { i }
      assert_eq(original.get(i, 10), i)
      assert_eq(updated.get(i, 10), expected)
      if i < 3 {
        assert_eq(first.get(i, 10), expected)
      }
      if i < 2 {
        assert_eq(second.get(i, 10), expected)
      }
    }
    assert_eq(first.size(10), 3)
    assert_eq(second.size(10), 2)
    assert_true(second.pop_rightmost_leaf(10) is Empty)
  }
}
