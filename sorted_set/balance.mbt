///|
/// The Compare bound is used in the ordering and set contracts.
#warnings("-unused_trait_bound")
fn[T : Compare] create(
  l : SortedSet[T],
  x : T,
  r : SortedSet[T],
) -> SortedSet[T] where {
  proof_require: ordered(l, x, r),
  proof_require: balanced(l.length(), r.length()),
  proof_ensure: result => node_post(l, x, r, result),
} {
  proof_assert 0 <= l.length() && 0 <= r.length()
  Node(l, x, r, l.length() + r.length() + 1)
}

///|
/// Rebuild the path after a single update using core's weight ratio of 3
/// and single-versus-double rotation threshold of 2.
fn[T : Compare] balance(
  l : SortedSet[T],
  x : T,
  r : SortedSet[T],
) -> SortedSet[T] where {
  proof_require: balance_pre(l, x, r),
  proof_ensure: result => node_post(l, x, r, result),
} {
  let a = l.length()
  let b = r.length()
  if a + b < 2 {
    create(l, x, r)
  } else if a > 3 * b {
    match l {
      Empty => panic()
      Node(ll, y, lr, _) =>
        if lr.length() < 2 * ll.length() {
          let nr = create(lr, x, r)
          create(ll, y, nr)
        } else {
          match lr {
            Empty => panic()
            Node(lrl, z, lrr, _) => {
              proof_assert y < z && z < x
              proof_assert all_lt(ll.model(), z)
              proof_assert all_gt(z, r.model())
              proof_assert 0 <= ll.length() &&
                0 <= lrl.length() &&
                0 <= lrr.length() &&
                0 <= b
              proof_assert balanced(lrr.length(), b)
              proof_assert balanced(
                ll.length() + lrl.length() + 1,
                lrr.length() + b + 1,
              )
              let nl = create(ll, y, lrl)
              let nr = create(lrr, x, r)
              proof_assert nl.model() == ll.model().union(lrl.model()).add(y)
              proof_assert nr.model() == lrr.model().union(r.model()).add(x)
              proof_assert l.model() == ll.model().union(lr.model()).add(y)
              proof_assert lr.model() == lrl.model().union(lrr.model()).add(z)
              proof_assert all_lt(nl.model(), z)
              proof_assert all_gt(z, nr.model())
              proof_assert ∀ v : T,
                nl.model().union(nr.model()).add(z).mem(v) →
                l.model().union(r.model()).add(x).mem(v)
              proof_assert ∀ v : T,
                l.model().union(r.model()).add(x).mem(v) →
                nl.model().union(nr.model()).add(z).mem(v)
              proof_assert nl.model().union(nr.model()).add(z) ==
                l.model().union(r.model()).add(x)
              create(nl, z, nr)
            }
          }
        }
    }
  } else if b > 3 * a {
    match r {
      Empty => panic()
      Node(rl, y, rr, _) =>
        if rl.length() < 2 * rr.length() {
          let nl = create(l, x, rl)
          create(nl, y, rr)
        } else {
          match rl {
            Empty => panic()
            Node(rll, z, rlr, _) => {
              proof_assert x < z && z < y
              proof_assert all_lt(l.model(), z)
              proof_assert all_gt(z, rr.model())
              proof_assert 0 <= rr.length() &&
                0 <= rll.length() &&
                0 <= rlr.length() &&
                0 <= a
              proof_assert balanced(rlr.length(), rr.length())
              proof_assert balanced(
                a + rll.length() + 1,
                rlr.length() + rr.length() + 1,
              )
              let nl = create(l, x, rll)
              let nr = create(rlr, y, rr)
              proof_assert nl.model() == l.model().union(rll.model()).add(x)
              proof_assert nr.model() == rlr.model().union(rr.model()).add(y)
              proof_assert r.model() == rl.model().union(rr.model()).add(y)
              proof_assert rl.model() == rll.model().union(rlr.model()).add(z)
              proof_assert all_lt(nl.model(), z)
              proof_assert all_gt(z, nr.model())
              proof_assert ∀ v : T,
                nl.model().union(nr.model()).add(z).mem(v) →
                l.model().union(r.model()).add(x).mem(v)
              proof_assert ∀ v : T,
                l.model().union(r.model()).add(x).mem(v) →
                nl.model().union(nr.model()).add(z).mem(v)
              proof_assert nl.model().union(nr.model()).add(z) ==
                l.model().union(r.model()).add(x)
              create(nl, z, nr)
            }
          }
        }
    }
  } else {
    create(l, x, r)
  }
}
