# A Fibonacci threshold for triangles among elliptic focal distances

[中文说明](README.zh-CN.md) · [中文证明 PDF](Fibonacci-Ellipse-Verified.pdf) · [Lean 4 proof](FibonacciEllipse.lean) · [Verification log](logs/lean.txt)

This repository gives a machine-checked proof of [Nilotpal Kanti Sinha's conjecture](https://math.stackexchange.com/questions/5153255/) about the smallest eccentricity at which a prescribed triangle count can be attained. Sinha supplied the [Fibonacci construction](https://math.stackexchange.com/a/5153340). The proof here establishes the matching lower bound, a quantitative refinement, and the separate sharp threshold for two points.

## Result

Choose $n$ distinct points on an ellipse of eccentricity $0\le e<1$. Record each point's two distances to the foci. Among the $2n$ labelled distances, let $K$ count triples that form a nondegenerate triangle. Equal lengths retain separate labels. Set

$$
L_n=\frac14\binom{2n}{3}+n-2,\qquad F_1=F_2=1,\quad F_{k+2}=F_{k+1}+F_k.
$$

For $n\ge 3$, a configuration with $K\le L_n$ exists **if and only if**

$$
e\ge 1-\frac{2}{F_{n+2}}.
$$

The construction attains $K=L_n$ throughout this range. For $n=2$, the exact threshold for $K\le 1$ is $3/5$.

For example, five points give ten distances and 120 labelled triples. At $e=11/13$, the shorter distances $(2,2,4,6,10)/13$ on the ellipse with semimajor axis one give exactly 33 nondegenerate triangles. Below that eccentricity, every configuration gives at least 34.

### A stronger bound

For all $n\ge 3$, even allowing the points to coincide, we prove

$$
(1-e) F_{n+2}\left(\frac87\right)^{L_n-K}\le 2.
$$

When $K\le L_n$, the power is at least one. The conjectured lower bound follows immediately.

## How the proof works

1. Normalize the semimajor axis to one. Each pair of distances sums to two. Sort the shorter distances, then divide all lengths by the smallest. This yields pairs $(x_i,S-x_i)$ with $1=x_1\le\cdots\le x_n\le S/2$.
2. Count triples that use two points separately from those that use three. When $x_i+x_j>x_k$ for $i<j<k$, three additional triangles arise. This controls steps that fall short of Fibonacci growth.
3. Set $z_1=1$ and $z_j=\min(x_j,2z_{j-1})$. Track $F_{n-j+3}z_j+F_{n-j+2}z_{j-1}$, which stays constant at a Fibonacci step. A correction when $3z_{j-1}>2z_j$ lets the induction handle consecutive steps of different sizes.
4. Account for the final two lengths and use $S\le 2/(1-e)$. For attainment, reflect the first point across the minor axis so that the two identical initial Fibonacci values correspond to different points.

## Audit the statement

The [Lean file](FibonacciEllipse.lean) starts from Euclidean distances on a standard ellipse of semimajor axis one. Translation, rotation and uniform scaling to standard position are the usual geometric reduction outside the formalization. The code counts triples of positions in the original distance list and proves invariance under reordering.

| Lean declaration in `Ellipse` | Claim |
| --- | --- |
| `original_question` | The stated implication for every $n\ge2$ |
| `geometry_bound` | The quantitative inequality for $n\ge3$ |
| `conjecture` | Necessity for $n\ge3$, even with repeated points |
| `construction` | Attainment by distinct points |
| `threshold` | The sharp equivalence for $n\ge3$ |
| `threshold_two` | The sharp equivalence for two points |

## Reproduce the checks

Use Lean 4.26.0 and Mathlib v4.26.0. With Git and Elan installed, run from the project root.

```sh
lake update
lake exe cache get
lake env lean -t0 -j4 -DwarningAsError=true FibonacciEllipse.lean
```

The six `#print axioms` reports should list only `propext`, `Classical.choice` and `Quot.sound`. The proof was checked with the matching tagged source archives and Mathlib cache, then checked again using Lake with local dependencies. A Git certificate issue prevented a fresh network bootstrap in the verification environment.

### Independent checks

```sh
python checks/check_ellipse.py
python -m pip install z3-solver==4.15.4.0
python checks/independent.py 15
```

- [Integer enumeration](logs/grid.txt) compares direct counts with the counting formula on 140,877 inputs and checks 98 Fibonacci constructions.
- [Z3](checks/independent.py) directly encodes the triangle inequalities over real lengths for each fixed $2\le n\le15$. The [first run](logs/z3_first_run.txt) timed out at 15. The [longer run](logs/z3_n15_retry.txt) returned `unsat` there as well.

The Python checks are optional. The Lean proof uses neither solver output nor precomputed data. [SHA256SUMS](SHA256SUMS) records the file digests.

## Attribution and status

The problem and the attaining construction are due to Nilotpal Kanti Sinha. This proof and its formalization were developed with AI assistance. The results have been checked by Lean. No claim of publication priority or independent peer review is made.
