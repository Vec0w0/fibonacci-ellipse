# A sharp Fibonacci threshold for triangles among elliptic focal distances

**Formalization author and responsible maintainer**  Vec0w0

Choose $n$ distinct points on an ellipse of eccentricity $0\le e<1$.
Each point gives two distances, one to each focus. Among the $2n$ labelled
distances, let $K$ be the number of triples of positions that form a
nondegenerate triangle. Equal numerical lengths keep their multiplicities.
Put

$$
L_n=\frac14\binom{2n}{3}+n-2, \qquad F_0=0,\quad F_1=1,\quad F_{j+2}=F_j+F_{j+1}.
$$

For $n\ge3$, a configuration with $K\le L_n$ exists exactly when
$e\ge 1-2/F_{n+2}$. In this range one can attain $K=L_n$.
For $n=2$ the sharp threshold for $K\le1$ is $3/5$.
For example, five points give ten labelled lengths. At $e=11/13$, the
shorter lengths $(2,2,4,6,10)/13$ together with their complements to two
give 33 qualifying triples out of 120. Below that eccentricity every
configuration has at least 34.

## Counts close to the threshold

For an extremal geometry question, the count also gives information about
the shape of the ellipse. Suppose $n\ge3$ and allow an integer slack
$d\ge0$ in the target count. If $K\le L_n+d$, the quantitative inequality
below gives

$$
1-e\le \frac{2}{F_{n+2}}\left(\frac87\right)^d.
$$

Thus even a fixed number of extra triangles forces $e$ towards one at
least as fast as a constant times $1/F_{n+2}$. The estimate survives
coincident points. This consequence illustrates how a count of triples
in a list of complementary pairs constrains a geometric parameter. It
does not assert a sharp threshold for positive slack.

## Read the statement

[Challenge.lean](Challenge.lean) defines the objects and states six theorems.
The only holes in it are the six expected theorem proofs. The separate
[Solution.lean](Solution.lean) contains the entire development and does not
import the challenge. [comparator.json](comparator.json) names the declarations.

| Declaration in namespace `Ellipse` | Mathematical meaning |
|---|---|
| `original_question` | For $n\ge2$ distinct points, $e<1-2/F_{n+2}$ implies $K>L_n$. |
| `geometry_bound` | For $n\ge3$, even with point repetitions, $(1-e)F_{n+2}(8/7)^{L_n-K}\le2$. The exponent is an integer and may be negative. |
| `conjecture` | For $n\ge3$ the strict lower bound below the threshold also permits repeated points. |
| `construction` | For $n\ge3$ and $1-2/F_{n+2}\le e<1$, distinct points attain $K=L_n$. This range implies $e>0$. |
| `threshold` | For $n\ge3$, combining necessity and attainment gives the exact criterion for $K\le L_n$. |
| `threshold_two` | For two distinct points the exact criterion is $e\ge3/5$. This implies the requested necessity below $1/3$ for two points. |

The formal model fixes the center at the origin, the horizontal semimajor
axis at one and the foci at $(\pm e,0)$. The circle $e=0$ is included.
The elementary reduction of a general ellipse to this position by a rigid
motion and a positive common scale is outside the Lean development. Such
a motion and scaling preserve all three strict inequalities. The function
`triangles` selects three distinct list positions once each. It never
identifies equal values. The division by four in `limit` is exact by
`four_baseline`. Collinear degenerate triangles do not count.

## How the proof works

The sum of a point's two distances is two. Sorting the shorter lengths
turns the problem into a count for complementary pairs. The proof of
`permTri` preserves the count under reordering, and `triangles_labels`
connects the list count to a sum over two-point and three-point choices.
The excess over the baseline records shortfalls from Fibonacci growth.

The induction in `potential` uses shorter lengths clipped at twice the
preceding clipped length. A Fibonacci-weighted sum of consecutive lengths
is invariant at a Fibonacci step. A correction term controls small ratios
between adjacent lengths. Combining the induction with the last pair
bound gives `quantitative`, then `geometry_bound`. For attainment, the two
equal initial Fibonacci lengths are realized on opposite sides of the
vertical axis. The remaining shorter lengths increase strictly.
The two-point case has its own counting and construction arguments.

## Sources, scope and verification

[Nilotpal Kanti Sinha's question](https://math.stackexchange.com/questions/5153255/)
poses the necessary direction. His [answer](https://math.stackexchange.com/a/5153340)
gives the attaining Fibonacci construction. The port includes a formal
derivation of the lower bound, a quantitative refinement and the exact
two-point result. The novelty of these results has not been established.
No priority or endorsement by the proposer is claimed.

This project contains the substantive proof. It ports the earlier
[Lean 4.26 implementation](https://github.com/Vec0w0/fibonacci-ellipse/tree/a4867eeb4476d2ed0df2441aabec90bd9b6f570d)
to Lean 4.37.1. Mathlib and its transitive dependencies are pinned in the
manifest. AI assistance included proof development, Lean programming, the
port, statement alignment and documentation. The maintainer directed the
project. No independent human peer review is claimed. See
[formalization.yaml](formalization.yaml) for the provenance and disclosures.

With the recorded Lean toolchain and Git dependencies available, start
in this directory. Use a fresh copy for the isolated Comparator run.

```sh
lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.NormNum Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Data.Nat.Fib.Basic Mathlib.Algebra.Order.Field.Power Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Nat.Choose.Basic Mathlib.Data.Fin.Tuple.Sort Mathlib.Analysis.Real.Sqrt Mathlib.Tactic.LinearCombination
lake build Challenge Solution
lake env lean -DwarningAsError=true Solution.lean
```

For an isolated check on Linux with bubblewrap, run
`lake comparator --json` in a fresh checkout with the committed manifest.
Local Windows checks do not reproduce Palomar's isolated verifier.
The six solution theorems use only `propext`, `Classical.choice` and
`Quot.sound`. Numerical experiments do not enter the proof.

The submitted code and its documentation use the [MIT license](LICENSE).
The cited posts and imported libraries retain their own licenses.
