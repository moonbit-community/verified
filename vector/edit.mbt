///|
priv enum WidthChange {
  SameWidth
  Trim
  Grow(Int32)
}

///|
/// Rebuild just one internal node, leaving all other children shared. The
/// caller chooses the slot and constructs the replacement under proof.
fn[T] Tree::replace_child(
  self : Tree[T],
  shift : Int32,
  i : Int32,
  replacement : Tree[T],
  change : WidthChange,
) -> Tree[T] where {
  proof_axiomatized: true,
  proof_require: valid_shift(shift),
  proof_require: tree_inv(self, root_level(shift)),
  proof_require: editable(self, root_level(shift), i, replacement, change),
  proof_ensure: result => {
    edited(self, root_level(shift), i, replacement, result)
  },
} {
  match self {
    Node(children, sizes) => {
      let next = match replacement {
        Empty =>
          if i == 0 {
            return Empty
          } else {
            immutable_slice(children, 0, i)
          }
        _ => immutable_set(children, i, replacement)
      }
      let offsets = match change {
        SameWidth => sizes
        Trim => compute_sizes(next, shift - num_bits)
        Grow(delta) => append_sizes_last(sizes, delta)
      }
      Node(next, offsets)
    }
    _ => panic()
  }
}
