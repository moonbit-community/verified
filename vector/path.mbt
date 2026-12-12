///|
/// Proof-only paths let us state a local layout rule at every reachable node.
priv enum Path {
  Here
  Step(Int32, Path)
}
