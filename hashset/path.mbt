///|
/// Treat an Int32 as its own hash and keep its low 30 bits. Normalizing the
/// signed remainder also handles negative keys, including Int32::MIN_VALUE.
fn path(
  key : Int32,
) -> Int32 where {
  proof_ensure: result => {
    result == hash30(key) && 0 <= result && result < 1073741824
  },
} {
  let r = key % 1073741824
  if r < 0 {
    r + 1073741824
  } else {
    r
  }
}

///|
/// Each descent consumes five bits, least significant segment first.
fn path_index(
  key : Int32,
  depth : Int32,
) -> Int32 where {
  proof_require: 0 <= depth && depth < 6,
  proof_ensure: result => {
    result == slot(key, depth) && 0 <= result && result < 32
  },
} {
  let step = if depth == 0 {
    1
  } else if depth == 1 {
    32
  } else if depth == 2 {
    1024
  } else if depth == 3 {
    32768
  } else if depth == 4 {
    1048576
  } else {
    33554432
  }
  proof_assert step == stride(depth)
  proof_assert 0 < step
  let rest = path(key) / step
  proof_assert 0 <= rest
  rest % 32
}
