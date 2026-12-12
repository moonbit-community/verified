///|
test "persistent queue and duplicate maximum" {
  let original : @priority_queue.PriorityQueue[Int32] = @priority_queue.empty()
  let a = original.push(-9).push(2)
  let b = a.push(7).push(7)
  assert_true(original.is_empty())
  @debug.assert_eq(original.peek(), None)
  @debug.assert_eq(a.peek(), Some(2))
  @debug.assert_eq(b.peek(), Some(7))
  assert_eq(a.length(), 2)
  assert_eq(b.length(), 4)
  let c = b.pop().unwrap()
  @debug.assert_eq(c.peek(), Some(7))
  @debug.assert_eq(c.pop().unwrap().peek(), Some(2))
  @debug.assert_eq(b.peek(), Some(7))
  assert_eq(c.length(), 3)
  assert_eq(b.length(), 4)
  assert_true(original.pop() is None)
}

///|
test "push and pop through level boundaries" {
  let mut q : @priority_queue.PriorityQueue[Int32] = @priority_queue.empty()
  for i in 0..<1025 {
    q = q.push(i)
    @debug.assert_eq(q.peek(), Some(i))
    assert_eq(q.length(), i + 1)
  }
  for i in 0..<1025 {
    @debug.assert_eq(q.peek(), Some(1024 - i))
    q = q.pop().unwrap()
    assert_eq(q.length(), 1024 - i)
  }
  assert_true(q.is_empty())
}

///|
test "mixed updates agree with the sorted model and preserve old versions" {
  let mut q : @priority_queue.PriorityQueue[Int32] = @priority_queue.empty()
  let model : Array[Int32] = []
  for i in 0..<512 {
    if i % 5 < 3 {
      let x = i * 19 % 37 - 18
      q = q.push(x)
      model.push(x)
      model.sort()
    } else {
      @debug.assert_eq(q.peek(), model.pop())
      q = q.pop().unwrap()
    }
    assert_eq(q.length(), model.length())
  }
  let snapshot = q
  for i in 0..<model.length() {
    @debug.assert_eq(q.peek(), Some(model[model.length() - i - 1]))
    q = q.pop().unwrap()
  }
  assert_true(q.is_empty())
  assert_true(q.pop() is None)
  assert_eq(snapshot.length(), model.length())
  @debug.assert_eq(snapshot.peek(), model.pop())
}
