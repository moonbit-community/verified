///|
fn[T] immutable_set(
  arr : ReadOnlyArray[T],
  i : Int32,
  v : T,
) -> ReadOnlyArray[T] where {
  proof_axiomatized: true,
  proof_require: 0 <= i,
  proof_require: @mathint.int_model(i) < @readonlyarray.model(arr).length(),
  proof_ensure: result => immutable_set_post(arr, i, v, result),
} {
  ReadOnlyArray::makei(arr.length(), fn(j) { if j == i { v } else { arr[j] } })
}

///|
fn[T] immutable_push(
  arr : ReadOnlyArray[T],
  value : T,
) -> ReadOnlyArray[T] where {
  proof_axiomatized: true,
  proof_ensure: result => immutable_push_post(arr, value, result),
} {
  let len = arr.length()
  ReadOnlyArray::makei(len + 1, fn(i) { if i < len { arr[i] } else { value } })
}

///|
fn[T] immutable_concat(
  left : ReadOnlyArray[T],
  right : ReadOnlyArray[T],
) -> ReadOnlyArray[T] {
  let left_len = left.length()
  let right_len = right.length()
  ReadOnlyArray::makei(left_len + right_len, fn(i) {
    if i < left_len {
      left[i]
    } else {
      right[i - left_len]
    }
  })
}

///|
fn[T] immutable_slice(
  arr : ReadOnlyArray[T],
  start : Int32,
  stop : Int32,
) -> ReadOnlyArray[T] where {
  proof_axiomatized: true,
  proof_require: 0 <= start,
  proof_require: start <= stop,
  proof_require: @mathint.int_model(stop) <= @readonlyarray.model(arr).length(),
  proof_ensure: result => immutable_slice_post(arr, start, stop, result),
} {
  let len = stop - start
  if len <= 0 {
    []
  } else {
    ReadOnlyArray::makei(len, fn(i) { arr[start + i] })
  }
}

///|
fn shr_as_uint(x : Int32, y : Int32) -> Int32 {
  (x.reinterpret_as_uint() >> y).reinterpret_as_int()
}

///|
fn radix_indexing(index : Int32, shift : Int32) -> Int32 {
  // Above the width of an index, every Int32 position lies in child zero.
  if shift >= 32 {
    0
  } else {
    shr_as_uint(index, shift) & bitmask
  }
}

///|
fn radix_subindex(index : Int32, shift : Int32) -> Int32 {
  if shift >= 32 {
    index
  } else {
    index & ((1 << shift) - 1)
  }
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
