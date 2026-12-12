///|
/// An Int32 index has at most six complete base-32 digits above the leaf.
/// Both operations use the same division by a constant power of two.
fn regular_slot(
  index : Int32,
  shift : Int32,
) -> (Int32, Int32) where {
  proof_require: 0 <= index && 5 <= shift && valid_shift(shift),
  proof_ensure: result => regular_slot_post(index, root_level(shift), result),
} {
  if shift == 5 {
    (index / 32, index % 32)
  } else if shift == 10 {
    (index / 1024, index % 1024)
  } else if shift == 15 {
    (index / 32768, index % 32768)
  } else if shift == 20 {
    (index / 1048576, index % 1048576)
  } else if shift == 25 {
    (index / 33554432, index % 33554432)
  } else if shift == 30 {
    (index / 1073741824, index % 1073741824)
  } else {
    (0, index)
  }
}

///|
/// Lookup and update share this descent so both handle partial children
/// and regular radix branches identically.
fn[T] Tree::locate(
  self : Tree[T],
  index : Int32,
  shift : Int32,
) -> (Int32, Int32) where {
  proof_require: internal_node(self),
  proof_require: valid_shift(shift),
  proof_require: tree_inv(self, root_level(shift)),
  proof_require: tree_valid_index_model(self, shift, index),
  proof_ensure: result => located(self, index, shift, result),
} {
  match self {
    Node(children, sizes) => {
      proof_assert 5 <= shift
      let (i, sub) = match sizes {
        Some(table) => {
          proof_assert search_input(table, index)
          let i = get_branch_index(table, index)
          let start = if i == 0 { 0 } else { table[i - 1] }
          proof_assert start <= index
          (i, index - start)
        }
        None => regular_slot(index, shift)
      }
      proof_assert 0 <= i && i < children.length()
      proof_assert 0 <= sub
      proof_assert @mathint.int_model(index) ==
        offset(sizes, root_level(shift), i) + @mathint.int_model(sub)
      proof_assert valid_child(self, root_level(shift), i)
      let child = children[i]
      proof_assert root_level(shift - 5) == root_level(shift) - 1
      proof_assert tree_inv(child, root_level(shift - 5))
      proof_assert tree_valid_index_model(child, shift - 5, sub)
      proof_assert segment(
        tree_model(self, root_level(shift)),
        offset(sizes, root_level(shift), i),
        tree_model(child, root_level(shift - 5)),
      )
      (i, sub)
    }
    _ => panic()
  }
}
