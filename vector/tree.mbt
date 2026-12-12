///|
// Eq is used by the sequence postcondition.
#warnings("-unused_trait_bound")
fn[T : Eq] Tree::get(
  self : Tree[T],
  index : Int32,
  shift : Int32,
) -> T where {
  proof_decrease: root_level(shift),
  proof_require: valid_shift(shift),
  proof_require: tree_inv(self, root_level(shift)),
  proof_require: tree_valid_index_model(self, shift, index),
  proof_ensure: result => tree_get_post(self, shift, index, result),
} {
  match self {
    Leaf(leaf) => leaf[index]
    Empty => panic()
    Node(children, _) => {
      let (i, sub) = self.locate(index, shift)
      proof_assert located(self, index, shift, (i, sub))
      let value = children[i].get(sub, shift - 5)
      proof_assert value ==
        tree_model(self, root_level(shift)).get(@mathint.int_model(index))
      value
    }
  }
}

///|
fn[T] Tree::set(
  self : Tree[T],
  index : Int32,
  shift : Int32,
  value : T,
) -> Tree[T] where {
  proof_decrease: root_level(shift),
  proof_require: valid_shift(shift),
  proof_require: tree_inv(self, root_level(shift)),
  proof_require: tree_valid_index_model(self, shift, index),
  proof_ensure: result => tree_set_post(self, shift, index, value, result),
} {
  match self {
    Empty => panic()
    Leaf(leaf) => Leaf(immutable_set(leaf, index, value))
    Node(children, sizes) => {
      let (i, sub) = self.locate(index, shift)
      proof_assert located(self, index, shift, (i, sub))
      let child = children[i]
      let fresh = child.set(sub, shift - 5, value)
      proof_assert tree_set_post(child, shift - 5, sub, value, fresh)
      proof_assert editable(self, root_level(shift), i, fresh, SameWidth)
      let result = self.replace_child(shift, i, fresh, SameWidth)
      proof_assert tree_inv(result, root_level(shift))
      proof_assert vector_tree_model(result, root_level(shift)) ==
        splice(
          tree_model(self, root_level(shift)),
          offset(sizes, root_level(shift), i),
          tree_model(child, root_level(shift - 5)),
          tree_model(child, root_level(shift - 5)).set(
            @mathint.int_model(sub),
            value,
          ),
        )
      proof_assert tree_model(result, root_level(shift)) ==
        tree_model(self, root_level(shift)).set(
          @mathint.int_model(index),
          value,
        )
      result
    }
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
