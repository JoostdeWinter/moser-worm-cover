# Certificate formats

Both files contain one gzip-compressed JSON object. Use exact arithmetic throughout. Indices start at zero. Pages 2 and 3 explain the upper certificate. Pages 4–6 give the lower argument.

## Pentagon

In `pentagon.json.gz`, read `a` and `b` as rational strings. Divide the integers `c` and `d` by 10⁹ to recover c and d. The region satisfies nᵢ · x ≤ hᵢ for the following normals in storage order.

| i | nᵢ | hᵢ |
| --- | --- | --- |
| 0 | (−1,a) | 0 |
| 1 | (−1,−a) | 0 |
| 2 | (1,−b) | c |
| 3 | (1,b) | c |
| 4 | (1,0) | d |

Cyclic side order is 0, 1, 2, 4, 3. Check all five adjacent intersections, their feasibility, a diagonal of length greater than one and the area. Normal lengths matter for the supplied weights.

## Case tree

Begin at `root` with an empty list of rotation choices and an empty list of visit comparisons. Every child of each internal node must pass.

* `["r", w, left, right, middle]` specifies the rotation M by complex multiplication by ((1−w²)/(1+w²), 2w/(1+w²)). Append one rotation choice as described below.
* `["o", es, i, j, left, right]` compares two distinct local labels. Append the weak visit-rank comparison i ≤ j on the left branch or j ≤ i on the right branch. Store the label identities in the comparison. Their local indices may change below this node. Equal ranks allow both branches.
* `["l", es, items]` is a terminal case. Its rows must pass the length test below.

The list `es` selects rotation choices from the path in the order listed. Entry 0 refers to the first rotation on the path. Only rotation nodes contribute to this numbering. Each child inherits the complete path, even if a comparison uses only a subset.

For j in {2,3,4}, let Aⱼ = (a − nⱼᵧ)/(2a) and Bⱼ = 1 − Aⱼ. Check that both are positive and that Aⱼn₀ + Bⱼn₁ + nⱼ = 0. With s the support function put Eⱼ = Aⱼs(Mn₀) + Bⱼs(Mn₁) + s(Mnⱼ).

| Child | Strict row | Additional weak rows |
| --- | --- | --- |
| left | E₂ > c | None |
| right | E₃ > c | None |
| middle | E₄ > d | −G₂ ≥ −c and −G₃ ≥ −c |

The middle branch assumes that E₂ ≤ c and E₃ ≤ c. For j = 2,3 form Gⱼ by replacing s(Mnⱼ) in Eⱼ with (Mnⱼ) · T, where T is the contact for Mn₄. This is valid since the replacement cannot increase the support value. In particular both weak rows use the same three labels as E₄.

## Local labels

The first three labels, in storage order, are P₋, P₊ and P₀. Their support directions are down, down and up, with unit length. Collect the three rotated normals of each strict inequality selected by `es` and all direction labels named in inherited comparisons. Remove vertical directions and duplicate vectors. Append the remaining right-facing directions (x > 0) in increasing order of y/x, then the left-facing directions (x < 0) in increasing order of y/x. Use P₊ for down and P₀ for up in every rotation row. Retain the actual length of every coefficient vector. The controls check that distinct nonvertical vectors in each terminal list point along distinct rays.

The cyclic order on the polygon is P₋, P₊, right list, P₀, left list. It differs from storage order. Different directions can attain their maxima at the same vertex. Such labels enter the actual path prefix together. The test may check extra prefixes.

## Rows and weights

Let n be the number of local labels and m the length of `es`. For each pair `[k,w]` in `items`, multiply row k by the positive integer w and add it to the running inequality. Unlisted rows have zero weight.

| Index k | Row |
| --- | --- |
| 0 ≤ k < n² | Take (i,j) = divmod(k,n), with i ≠ j. Use uᵢ · (Pᵢ − Pⱼ) ≥ 0, where uᵢ is the local support direction. |
| k = n² | x(P₊) − x(P₋) ≥ 0 |
| n² < k ≤ n²+m | Use the strict row for path entry `es[k − n² − 1]`, replacing s(v) with v · P for its maximizing label P. |
| k > n²+m | Iterate over the selected middle branches in `es` order, appending −G₂ and then −G₃ for each one. The first such row is at n²+m+1. |

Collect the coefficient vector fᵢ at each contact. The right side is B = c(U−W) + dV. The quantities U, V and W are the total weights of E₂ and E₃ together, E₄, and the negative G rows respectively. Require B > 0 and Σ fᵢ = 0.

## Length test

Every completed prefix must have coefficient sum F with F · F < B². Empty and full sets have sum zero. A complement has the same squared norm as the prefix. For each inherited comparison A ≤ B′, reject a proposed prefix from consideration if it includes B′ but omits A.

The primary checker enumerates four families of prefixes or complements listed on page 3. The second checker enumerates all nonempty proper cyclic intervals and retains those closed under all inherited comparisons and the following additional predecessor rules.

* P₋ precedes P₀, and P₀ precedes P₊.
* Each left label is visited at or before P₀.
* Each right label is visited at or after P₀.

The minimum normalized slack printed by the primary checker is a conservative lower estimate of the minimum over leaves of (B − max ‖F‖)/(U+V). The integer square root of the largest squared scaled norm is rounded up by adding one to its floor. The strict acceptance test uses exact squares directly.

## Counts

The tree has 1,214 rotation nodes, 103 order comparisons and 2,532 leaves. The maximum depth is 25 edges. There are 27,816 positive multipliers. The alternative replay checks 230,038 proper cyclic intervals across the leaves. Both programs return the exact fraction on page 1.

## Lower certificate for all convex kites

Read `kites.json.gz` as one gzip-compressed JSON object. The first test in the proof is a V-shaped arc consisting of two sides of an equilateral triangle. The remaining 22 arcs and their subdivision data are stored here.

- `limit` is the rational area 12751909/50000000 = 0.25503818.
- `arcs` lists triples [sign, length, turn]. With the notation on page 6 this means ε, ℓ, t, in that order. The lengths and directions reconstruct four rational points for each arc. Arc 1 in the paper has index 0 in the file.
- `cycles` lists [arc index, row codes]. Each row code is 64e + 16i + 4j + k. For e = 0 use σ = +1 and for e = 1 use σ = −1. Indices i, j and k identify vertices in the three inequalities on page 5.
- `tree` gives a quadtree in preorder. Start with the half-open parameter square [0,8) × [0,8). An entry of −1 requires four children. Visit lower left, upper left, lower right and upper right, in that order, with the first parameter horizontal. An entry of −2 discards a square using the ordering or width bounds on page 4. Every nonnegative entry selects one cycle, including its closing pair. The tree must end exactly when every square has been processed.

For a square with lower left (p,q) and side d, use C² = L(p+q+2d). Every consecutive pair of rows v,w must have det(v,w) > 0 and det(v,w)² > C² ‖v−w‖². The first replay uses 2ADH as a common denominator for the vectors, with p=A/D, q=B/D, d=1/D and the vertices expressed over H. The second uses a common dyadic grid, reconstructs all four original normal directions, then computes the intersections of consecutive constraint lines. It also checks the discarded regions against the width of the V directly.

The tree has 93,609 nodes at depths up to 30. Its 23,402 splits lead to 27 discarded squares and 70,180 tests, using 66 cycles and 1,029,950 adjacent pairs. The area reported by `kite_audit.py` is the sum of tested squares in parameter space. It has no role as an estimate of the cover area.
