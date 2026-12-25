# Lean proof

A proof in [Lean 4](https://lean-lang.org) that an explicit convex polygon with eight sides covers every curve of length one, using rotations and translations only.

The theorem is `moser_octagon`. `Challenge.lean` states it with all definitions it needs and uses only Mathlib. `Solution.lean` proves it. In words: the set given by the eight inequalities is convex, every continuous curve of length one fits in it after a rotation and a translation, and its area is

6904434120858907849280850330945750058482408537/27773628828406650464181228220407711814625000000 = 0.24859675930417513…

This is an upper bound for constant 13a on [Optimization Constants in Mathematics](https://teorth.github.io/optimizationproblems/constants/13a.html). The theorem does not say that the polygon is the smallest possible one. Reflections are not allowed. If they are, a smaller cover is known: the quadrilateral of area 0.24633 by [Ethan Keller](https://arxiv.org/abs/2609.21968).

The proof uses the three standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`). It has no `sorry` and no `native_decide`.

## Check it

```
lake exe cache get
lake build Solution
```

The build needs about 20 minutes on two processor cores.

The folder also proves the same for an earlier shape, a pentagon of area 0.25095448953665334… with 2,528 final cases (theorem `MoserWorm.Polygon.pentagon_main`). `lake build MoserPolygon.PentagonCover` checks it in about one minute.

## How it works

1. A curve that does not fit gives a convex polygon whose corners are visited by a path of length at most one (`MoserWormCover`).
2. For each rotation of this polygon some balanced set of sides of the shape is too wide (`MoserPolygon/Shape.lean`). This uses Helly's theorem.
3. A tree of rotations and comparisons splits all possibilities into final cases. In each final case a weighted sum of inequalities shows that the path is longer than one (`MoserPolygon/Sound.lean`).

The kernel of Lean checks the final cases with `MoserPolygon/Checker.lean`. The checker keeps all partial sums of the forces in one long whole number and compares many distances at once, because the kernel multiplies long numbers fast. The case tree has 19,100 rotations, 3,907 comparisons and 175,808 final cases. It is cut into 2,283 pieces, and each piece is one theorem.

| File | Content |
| --- | --- |
| `MoserWormCover/` | from a curve to a polygon with a short path, by Ethan Keller and G. Du, unchanged |
| `MoserPolygon/Checker.lean` | the checker |
| `MoserPolygon/Lists.lean`, `Long.lean`, `Force.lean`, `Length.lean`, `Sound.lean` | proof that the checker is right |
| `MoserPolygon/Shape.lean` | area of a polygon, and balanced sets of sides |
| `MoserPolygon/Load.lean` | reads the pieces from text files and joins the theorems |
| `MoserPolygon/Pentagon*.lean`, `MoserPolygon/Octagon/` | the two shapes |
| `data/` | the final cases, as text files that Lean reads |
| `tools/convert.py` | makes `data/octagon` from `cover.json.xz` |
| `formalization.yaml` | sources, authorship and status for the [Palomar registry](https://palomar-registry.org) |

The files in `data/octagon` are made from `cover.json.xz` in the main folder. To make them again (a few minutes, Python 3.9 or later):

```
cd tools && python3 convert.py ../../cover.json.xz ../data/octagon 24 100
```

## Second checker

The complete proof was exported and checked again with con-ron, a kernel written independently of Lean's own (the version that comes with Lean 4.37.0-rc2). It accepted all 49,465 declarations, in 38 minutes on one core.

## Credits

The files in `MoserWormCover` are unchanged copies from the [proof by G. Du](https://github.com/math-optimization-problems/c13a-moser-convex-worm-cover) (commit 046dd6f), which adapts the [formalization by Ethan Keller](https://github.com/ethan-keller/moser-worm-improved-bounds). Both are under the Apache License 2.0. Everything else in this folder was written by Claude Opus 5.6 (Anthropic) for Joost de Winter, and has the same license.
