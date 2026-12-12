///|
fn[T] immutable_set(
  arr : ReadOnlyArray[T],
  i : Int32,
  v : T,
) -> ReadOnlyArray[T] where {
  proof_require: 0 <= i,
  proof_require: @mathint.int_model(i) < @readonlyarray.model(arr).length(),
  proof_ensure: result => immutable_set_post(arr, i, v, result),
} {
  copy_array(arr, 0, arr.length(), Write(i, v))
}

///|
fn[T] immutable_push(
  arr : ReadOnlyArray[T],
  value : T,
) -> ReadOnlyArray[T] where {
  proof_ensure: result => immutable_push_post(arr, value, result),
} {
  let len = arr.length()
  copy_array(arr, 0, len + 1, Write(len, value))
}

///|
fn[T] immutable_concat(
  left : ReadOnlyArray[T],
  right : ReadOnlyArray[T],
) -> ReadOnlyArray[T] where {
  proof_ensure: result => {
    @readonlyarray.model(result) ==
    @readonlyarray.model(left).append(@readonlyarray.model(right))
  },
} {
  copy_array(left, 0, left.length() + right.length(), Extend(right))
}

///|
fn[T] immutable_slice(
  arr : ReadOnlyArray[T],
  start : Int32,
  stop : Int32,
) -> ReadOnlyArray[T] where {
  proof_require: 0 <= start,
  proof_require: start <= stop,
  proof_require: @mathint.int_model(stop) <= @readonlyarray.model(arr).length(),
  proof_ensure: result => immutable_slice_post(arr, start, stop, result),
} {
  copy_array(arr, start, stop - start, Keep)
}

///|
/// Find the first cumulative child size strictly greater than the index.
fn get_branch_index(
  sizes : ReadOnlyArray[Int32],
  index : Int32,
) -> Int32 where {
  proof_require: search_input(sizes, index),
  proof_ensure: result => correct_branch(sizes, index, result),
} {
  let lo = for lo = 0, hi = sizes.length(); lo < hi - LINEAR_THRESHOLD; {
    let mid = (lo + hi) / 2
    if sizes[mid] <= index {
      continue mid, hi
    } else {
      continue lo, mid
    }
  } nobreak {
    lo
  } where {
    proof_invariant: scanned(sizes, index, lo),
    proof_invariant: lo < hi,
    proof_invariant: hi <= sizes.length(),
    proof_yield: p => scanned(sizes, index, p),
  }
  for lo = lo; lo < sizes.length() - 1; {
    if index < sizes[lo] {
      break lo
    }
    continue lo + 1
  } nobreak {
    lo
  } where {
    proof_invariant: scanned(sizes, index, lo),
    proof_yield: p => correct_branch(sizes, index, p),
  }
}
