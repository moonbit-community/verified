///|
/// Edits to the elements copied into a fresh immutable array.
priv enum Patch[T] {
  Keep
  Write(Int32, T)
  Extend(ReadOnlyArray[T])
}

///|
fn[T] copy_element(
  source : ReadOnlyArray[T],
  start : Int32,
  patch : Patch[T],
  index : Int32,
) -> T where {
  proof_require: 0 <= start && 0 <= index,
  proof_require: copy_index(source, start, patch, index),
  proof_ensure: r => {
    Seq::singleton(r) == Seq::singleton(copy_value(source, start, patch, index))
  },
} {
  match patch {
    Write(pos, value) =>
      if index == pos {
        value
      } else {
        source[start + index]
      }
    Keep => source[start + index]
    Extend(extra) =>
      if index < source.length() {
        source[index]
      } else {
        extra[index - source.length()]
      }
  }
}

///|
/// The prover cannot lower ReadOnlyArray::makei. Its only contract here
/// is tabulation of copy_element, with every source access in bounds.
fn[T] copy_array(
  source : ReadOnlyArray[T],
  start : Int32,
  count : Int32,
  patch : Patch[T],
) -> ReadOnlyArray[T] where {
  proof_axiomatized: true,
  proof_require: copy_range(source, start, count, patch),
  proof_ensure: result => copied(source, start, count, patch, result),
} {
  ReadOnlyArray::makei(count, i => copy_element(source, start, patch, i))
}
