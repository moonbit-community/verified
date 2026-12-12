///|
/// Attach a fresh branch at one node, either in a vacant child slot or
/// alongside the old root. The caller has already selected the level.
fn[T] Tree::add_branch(
  self : Tree[T],
  shift : Int32,
  leaf : ReadOnlyArray[T],
  grow_root : Bool,
) -> Tree[T] where {
  proof_axiomatized: true,
  proof_require: valid_shift(shift),
  proof_require: tree_inv(self, root_level(shift)),
  proof_require: 0 < leaf.length() && leaf.length() <= 32,
  proof_require: grow_root || has_room(self),
  proof_ensure: result => added_branch(self, shift, leaf, grow_root, result),
} {
  if grow_root {
    let children : ReadOnlyArray[Tree[T]] = [self, new_branch_left(leaf, shift)]
    Node(children, push_sizes_last(children, None, shift, leaf.length()))
  } else {
    match self {
      Node(nodes, sizes) => {
        let down = shift - num_bits
        let children = immutable_push(nodes, new_branch_left(leaf, down))
        Node(children, push_sizes_last(children, sizes, down, leaf.length()))
      }
      _ => panic()
    }
  }
}

///|
/// Try to extend the last child without increasing the height. If it has
/// no space, add a sibling or propagate the overflow to the parent.
fn[T] Tree::try_append(
  self : Tree[T],
  shift : Int32,
  leaf : ReadOnlyArray[T],
) -> Tree[T]? where {
  proof_decrease: root_level(shift),
  proof_require: valid_shift(shift),
  proof_require: tree_inv(self, root_level(shift)),
  proof_require: 0 < leaf.length() && leaf.length() <= 32,
  proof_ensure: result => try_append_post(self, root_level(shift), leaf, result),
} {
  match self {
    Empty => panic()
    Leaf(elems) =>
      if elems.length() + leaf.length() <= 32 {
        proof_assert root_level(shift) == 0
        let combined = immutable_concat(elems, leaf)
        proof_assert leaf_shape(combined, 0)
        let result = Tree::from_leaf(combined)
        proof_assert extended(self, 0, leaf, result)
        Some(result)
      } else {
        None
      }
    Node(children, _) => {
      let i = children.length() - 1
      proof_assert 0 <= i
      proof_assert valid_child(self, root_level(shift), i)
      proof_assert 5 <= shift
      proof_assert root_level(shift - 5) == root_level(shift) - 1
      let child = children[i]
      proof_assert tree_inv(child, root_level(shift - 5))
      proof_assert right_edge(self, root_level(shift), child)
      match child.try_append(shift - 5, leaf) {
        Some(fresh) => {
          proof_assert extended(child, root_level(shift - 5), leaf, fresh)
          let change = Grow(leaf.length())
          proof_assert editable(self, root_level(shift), i, fresh, change)
          let result = self.replace_child(shift, i, fresh, change)
          proof_assert extended(self, root_level(shift), leaf, result)
          Some(result)
        }
        None =>
          if children.length() < 32 {
            Some(self.add_branch(shift, leaf, false))
          } else {
            None
          }
      }
    }
  }
}

///|
fn[T] Tree::append_right_leaf(
  self : Tree[T],
  shift : Int32,
  leaf : ReadOnlyArray[T],
) -> (Tree[T], Int32) where {
  proof_require: valid_shift(shift),
  proof_require: tree_inv(self, root_level(shift)),
  proof_require: @mathint.int_model(0) < @readonlyarray.model(leaf).length(),
  proof_require: @readonlyarray.model(leaf).length() <= @mathint.int_model(32),
  proof_ensure: result => append_right_leaf_post(self, shift, leaf, result),
} {
  match self.try_append(shift, leaf) {
    Some(new_tree) => (new_tree, shift)
    None => (self.add_branch(shift, leaf, true), shift + 5)
  }
}
