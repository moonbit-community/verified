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
