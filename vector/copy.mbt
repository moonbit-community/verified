///|
/// A patch may replace an existing element or supply the new last element.
fn[T] copy_element(
  source : ReadOnlyArray[T],
  start : Int32,
  patch : (Int32, T)?,
  index : Int32,
) -> T where {
  proof_require: 0 <= start && 0 <= index,
  proof_require: copy_index(source, start, patch, index),
  proof_ensure: r => {
    Seq::singleton(r) == Seq::singleton(copy_value(source, start, patch, index))
  },
} {
  match patch {
    Some((pos, value)) =>
      if index == pos {
        value
      } else {
        source[start + index]
      }
    None => source[start + index]
  }
}

///|
/// The prover cannot lower ReadOnlyArray::makei. Its only contract here
/// is tabulation of copy_element, with every source access in bounds.
fn[T] copy_array(
  source : ReadOnlyArray[T],
  start : Int32,
  count : Int32,
  patch : (Int32, T)?,
) -> ReadOnlyArray[T] where {
  proof_axiomatized: true,
  proof_require: copy_range(source, start, count, patch),
  proof_ensure: result => copied(source, start, count, patch, result),
} {
  ReadOnlyArray::makei(count, i => copy_element(source, start, patch, i))
}
