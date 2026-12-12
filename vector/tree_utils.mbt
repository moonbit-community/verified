///|
fn[T] Tree::empty() -> Tree[T] where {
  proof_ensure: result => empty_tree_post(result),
} {
  Empty
}

///|
fn[T] Tree::from_leaf(
  values : ReadOnlyArray[T],
) -> Tree[T] where {
  proof_require: @mathint.int_model(0) < @readonlyarray.model(values).length(),
  proof_require: @readonlyarray.model(values).length() <= @mathint.int_model(32),
  proof_ensure: result => leaf_tree_post(values, result),
} {
  Leaf(values)
}

///|
fn[T] new_branch_left(leaf : ReadOnlyArray[T], shift : Int32) -> Tree[T] {
  match shift {
    0 => Leaf(leaf)
    s => Node([new_branch_left(leaf, s - num_bits)], None)
  }
}

///|
fn[T] Tree::size(self : Tree[T], shift : Int32) -> Int32 {
  match self {
    Empty => 0
    Leaf(l) => l.length()
    Node(_, Some(sizes)) => sizes[sizes.length() - 1]
    Node(children, None) => {
      let len_1 = children.length() - 1
      (len_1 << shift) + children[len_1].size(shift - num_bits)
    }
  }
}

///|
fn[T] compute_sizes(
  children : ReadOnlyArray[Tree[T]],
  shift : Int32,
) -> ReadOnlyArray[Int32]? {
  let len = children.length()
  let sizes = ReadOnlyArray::makei(len, fn(i) {
    let mut sum = 0
    for j in 0..<=i {
      sum += children[j].size(shift)
    }
    sum
  })
  // At shift 30 or higher a full child would exceed Int32 capacity.
  if shift >= 30 {
    return Some(sizes)
  }
  let full_subtree_size = branching_factor << shift
  let all_full = for i = 0, ok = true; i < len; {
    continue i + 1, ok && children[i].size(shift) == full_subtree_size
  } nobreak {
    ok
  }
  if all_full {
    None
  } else {
    Some(sizes)
  }
}
