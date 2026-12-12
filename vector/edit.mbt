///|
/// Rebuild just one internal node, leaving all other children shared. The
/// caller chooses the slot and constructs the replacement under proof.
fn[T] Tree::replace_child(
  self : Tree[T],
  shift : Int32,
  i : Int32,
  replacement : Tree[T],
  resize : Bool,
) -> Tree[T] where {
  proof_axiomatized: true,
  proof_require: valid_shift(shift),
  proof_require: tree_inv(self, root_level(shift)),
  proof_require: editable(self, root_level(shift), i, replacement, resize),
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
      let offsets = if resize {
        compute_sizes(next, shift - num_bits)
      } else {
        sizes
      }
      Node(next, offsets)
    }
    _ => panic()
  }
}
