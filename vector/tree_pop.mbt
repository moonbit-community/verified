///|
fn[T] Tree::last_leaf_elements(
  self : Tree[T],
  shift : Int32,
) -> ReadOnlyArray[T] where {
  proof_decrease: root_level(shift),
  proof_require: valid_shift(shift),
  proof_require: tree_inv(self, root_level(shift)),
  proof_require: @mathint.int_model(0) <
  tree_model(self, root_level(shift)).length(),
  proof_ensure: result => last_leaf_elements_post(self, shift, result),
} {
  match self {
    Leaf(leaf) => leaf
    Node(children, _) => {
      let i = children.length() - 1
      proof_assert 0 <= i
      proof_assert valid_child(self, root_level(shift), i)
      proof_assert 5 <= shift
      proof_assert root_level(shift - 5) == root_level(shift) - 1
      let child = children[i]
      proof_assert tree_inv(child, root_level(shift - 5))
      proof_assert right_edge(self, root_level(shift), child)
      let last = child.last_leaf_elements(shift - 5)
      proof_assert suffix(
        tree_model(child, root_level(shift - 5)),
        @readonlyarray.model(last),
      )
      proof_assert suffix(
        tree_model(self, root_level(shift)),
        @readonlyarray.model(last),
      )
      last
    }
    Empty => panic()
  }
}

///|
fn[T] Tree::pop_rightmost_leaf(
  self : Tree[T],
  shift : Int32,
) -> Tree[T] where {
  proof_decrease: root_level(shift),
  proof_require: valid_shift(shift),
  proof_require: tree_inv(self, root_level(shift)),
  proof_require: @mathint.int_model(0) <
  tree_model(self, root_level(shift)).length(),
  proof_ensure: result => pop_rightmost_leaf_post(self, shift, result),
} {
  match self {
    Empty => panic()
    Leaf(_) => Empty
    Node(children, _) => {
      let i = children.length() - 1
      proof_assert 0 <= i
      proof_assert valid_child(self, root_level(shift), i)
      proof_assert 5 <= shift
      proof_assert root_level(shift - 5) == root_level(shift) - 1
      let child = children[i]
      proof_assert tree_inv(child, root_level(shift - 5))
      proof_assert right_edge(self, root_level(shift), child)
      let fresh = child.pop_rightmost_leaf(shift - 5)
      proof_assert pop_rightmost_leaf_post(child, shift - 5, fresh)
      proof_assert suffix(
        tree_model(self, root_level(shift)),
        tree_last_leaf_model(self, root_level(shift)),
      )
      proof_assert editable(self, root_level(shift), i, fresh, Trim)
      let result = self.replace_child(shift, i, fresh, Trim)
      proof_assert vector_tree_model(result, root_level(shift)) ==
        tree_without_last_leaf_model(self, root_level(shift))
      result
    }
  }
}

///|
fn[T] Tree::shrink_top(
  self : Tree[T],
  shift : Int32,
) -> (Tree[T], Int32) where {
  proof_decrease: root_level(shift),
  proof_require: valid_shift(shift),
  proof_require: vector_tree_inv(self, root_level(shift)),
  proof_ensure: result => shrink_top_post(self, shift, result),
} {
  match self {
    Empty => (Empty, 0)
    Leaf(_) => (self, shift)
    Node(children, _) =>
      if children.length() == 1 {
        proof_assert tree_inv(self, root_level(shift))
        proof_assert valid_child(self, root_level(shift), 0)
        proof_assert 5 <= shift
        proof_assert root_level(shift - 5) == root_level(shift) - 1
        let child = children[0]
        proof_assert tree_inv(child, root_level(shift - 5))
        proof_assert vector_tree_model(self, root_level(shift)) ==
          vector_tree_model(child, root_level(shift - 5))
        child.shrink_top(shift - 5)
      } else {
        (self, shift)
      }
  }
}
