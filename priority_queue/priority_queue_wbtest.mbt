///|
/// In a complete tree, the occupied positions in one-based heap indexing
/// are exactly 1..n. This check is independent of the insertion path logic.
fn check_shape(q : PriorityQueue[Int32]) -> Unit raise {
  let total = q.length()
  fn visit(
    t : PriorityQueue[Int32],
    i : Int32,
    cap : Int32,
  ) -> (Int32, Int32) raise {
    match t {
      Empty => {
        assert_true(i > total)
        (0, 0)
      }
      Node(x, l, r, n, h, full) => {
        assert_true(i <= total)
        assert_true(x <= cap)
        let (ln, lh) = visit(l, i * 2, x)
        let (rn, rh) = visit(r, i * 2 + 1, x)
        let actual_size = 1 + ln + rn
        let actual_height = 1 + (if lh >= rh { lh } else { rh })
        assert_eq(n, actual_size)
        assert_eq(h, actual_height)
        assert_true(full == (actual_size == (1 << actual_height) - 1))
        (actual_size, actual_height)
      }
    }
  }
  let (n, _) = visit(q, 1, 2147483647)
  assert_eq(n, total)
}

///|
test "level order, heap order and caches survive each push and pop" {
  let mut q : PriorityQueue[Int32] = PriorityQueue::empty()
  check_shape(q)
  for i in 0..<257 {
    q = q.push(i * 53 % 41 - 20)
    check_shape(q)
  }
  for _ in 0..<257 {
    q = q.pop().unwrap()
    check_shape(q)
  }
}
