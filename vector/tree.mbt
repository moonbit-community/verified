///|
fn[T : Eq] Tree::get(
  self : Tree[T],
  index : Int32,
  shift : Int32,
) -> T where {
  proof_require: valid_shift(shift),
  proof_require: tree_inv(self, root_level(shift)),
  proof_require: tree_valid_index_model(self, shift, index),
  proof_ensure: result => tree_get_post(self, shift, index, result),
} {
  match self {
    Leaf(leaf) => leaf[index]
    Node(_, _) => self.get_node(index, shift)
    Empty => panic()
  }
}

///|
// Only the tree_get_post contract needs Eq.
#warnings("-unused_trait_bound")
fn[T : Eq] Tree::get_node(
  self : Tree[T],
  index : Int32,
  shift : Int32,
) -> T where {
  proof_axiomatized: true,
  proof_require: internal_node(self),
  proof_require: valid_shift(shift),
  proof_require: tree_inv(self, root_level(shift)),
  proof_require: tree_valid_index_model(self, shift, index),
  proof_ensure: result => tree_get_post(self, shift, index, result),
} {
  match self {
    Node(children, Some(sizes)) => {
      let branch_index = get_branch_index(sizes, index)
      let sub_index = if branch_index == 0 {
        index
      } else {
        index - sizes[branch_index - 1]
      }
      children[branch_index].get(sub_index, shift - num_bits)
    }
    Node(children, None) => {
      let branch_index = radix_indexing(index, shift)
      let sub_index = radix_subindex(index, shift)
      children[branch_index].get(sub_index, shift - num_bits)
    }
    _ => abort("Expected an internal node")
  }
}

///|
fn[T] Tree::set(
  self : Tree[T],
  index : Int32,
  shift : Int32,
  value : T,
) -> Tree[T] where {
  proof_axiomatized: true,
  proof_require: valid_shift(shift),
  proof_require: tree_inv(self, root_level(shift)),
  proof_require: tree_valid_index_model(self, shift, index),
  proof_ensure: result => tree_set_post(self, shift, index, value, result),
} {
  match self {
    Leaf(leaf) => Leaf(immutable_set(leaf, index & bitmask, value))
    Node(children, Some(sizes)) => {
      let branch_index = get_branch_index(sizes, index)
      let sub_index = if branch_index == 0 {
        index
      } else {
        index - sizes[branch_index - 1]
      }
      Node(
        immutable_set(
          children,
          branch_index,
          children[branch_index].set(sub_index, shift - num_bits, value),
        ),
        Some(sizes),
      )
    }
    Node(children, None) => {
      let branch_index = radix_indexing(index, shift)
      let sub_index = radix_subindex(index, shift)
      Node(
        immutable_set(
          children,
          branch_index,
          children[branch_index].set(sub_index, shift - num_bits, value),
        ),
        None,
      )
    }
    Empty => abort("Index out of bounds")
  }
}

///|
fn append_sizes_last(
  sizes : ReadOnlyArray[Int32]?,
  delta : Int32,
) -> ReadOnlyArray[Int32]? {
  match sizes {
    Some(values) =>
      Some(
        immutable_set(
          values,
          values.length() - 1,
          values[values.length() - 1] + delta,
        ),
      )
    None => None
  }
}

///|
/// When a new sibling is added, the previous last child loses its
/// right-edge exemption. A short child now requires explicit offsets.
fn[T] push_sizes_last(
  children : ReadOnlyArray[Tree[T]],
  sizes : ReadOnlyArray[Int32]?,
  child_shift : Int32,
  delta : Int32,
) -> ReadOnlyArray[Int32]? {
  match sizes {
    Some(values) =>
      Some(immutable_push(values, values[values.length() - 1] + delta))
    None => {
      let previous = children[children.length() - 2]
      if child_shift < 30 &&
        previous.size(child_shift) == branching_factor << child_shift {
        None
      } else {
        compute_sizes(children, child_shift)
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
  proof_axiomatized: true,
  proof_require: valid_shift(shift),
  proof_require: tree_inv(self, root_level(shift)),
  proof_require: @mathint.int_model(0) < @readonlyarray.model(leaf).length(),
  proof_require: @readonlyarray.model(leaf).length() <= @mathint.int_model(32),
  proof_ensure: result => append_right_leaf_post(self, shift, leaf, result),
} {
  let delta = leaf.length()
  guard delta > 0 else { return (self, shift) }

  fn worker(
    node : Tree[T],
    shift : Int32,
    leaf : ReadOnlyArray[T],
    delta : Int32,
  ) -> Tree[T]? {
    match node {
      Leaf(elems) => {
        guard shift == 0 else { abort("Leaf should only appear at shift 0") }
        if elems.length() + delta <= branching_factor {
          Some(Leaf(immutable_concat(elems, leaf)))
        } else {
          None
        }
      }
      Node(nodes, sizes) => {
        let len = nodes.length()
        match worker(nodes[len - 1], shift - num_bits, leaf, delta) {
          Some(new_node) =>
            Some(
              Node(
                immutable_set(nodes, len - 1, new_node),
                append_sizes_last(sizes, delta),
              ),
            )
          None =>
            if len < branching_factor {
              let child_shift = shift - num_bits
              let children = immutable_push(
                nodes,
                new_branch_left(leaf, child_shift),
              )
              Some(
                Node(
                  children,
                  push_sizes_last(children, sizes, child_shift, delta),
                ),
              )
            } else {
              None
            }
        }
      }
      Empty => Some(Leaf(leaf))
    }
  }

  match worker(self, shift, leaf, delta) {
    Some(new_tree) => (new_tree, shift)
    None => {
      let children : ReadOnlyArray[Tree[T]] = [
        self,
        new_branch_left(leaf, shift),
      ]
      let sizes = push_sizes_last(children, None, shift, delta)
      (Node(children, sizes), shift + num_bits)
    }
  }
}
