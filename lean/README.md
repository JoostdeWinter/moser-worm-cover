# Lean proof

A proof in [Lean 4](https://lean-lang.org) that two convex shapes cover every curve of length one, using rotations and translations only.

| Theorem | Shape | Area | Final cases |
| --- | --- | --- | --- |
| `moser_octagon` | convex, eight sides | 0.24859675930417513… | 175,808 |
| `moser_pentagon` | convex pentagon | 0.25095448953665334… | 2,528 |

`Challenge.lean` states both theorems with all definitions they need. It uses only Mathlib. `Solution.lean` proves them. The proof uses the three standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`) and has no `sorry` and no `native_decide`.

## Check it

The final cases of the pentagon are in `data/pentagon`. Those of the eight-sided shape are made from `cover.json.xz` first. This takes a few minutes and needs Python 3.9 or later.

```
cd tools && python3 convert.py ../../cover.json.xz ../data/octagon 24 100 && cd ..
lake exe cache get
lake build Solution
```

The build needs about 20 minutes on two processor cores. `lake build MoserPolygon.PentagonCover` checks the pentagon alone in about one minute.

## How it works

1. A curve that does not fit gives a convex polygon whose corners are visited by a path of length at most one (`MoserWormCover`).
2. For each rotation of this polygon some balanced set of sides of the shape is too wide (`MoserPolygon/Shape.lean`). This uses Helly's theorem.
3. A tree of rotations and comparisons splits all possibilities into final cases. In each final case a weighted sum of inequalities shows that the path is longer than one (`MoserPolygon/Sound.lean`).

The kernel of Lean checks the final cases with `MoserPolygon/Checker.lean`. The checker keeps all partial sums of the forces in one long whole number and compares many distances at once, because the kernel multiplies long numbers fast. The case tree is cut into 2,283 pieces for the eight-sided shape and 31 for the pentagon. Each piece is one theorem.

| File | Content |
| --- | --- |
| `MoserWormCover/` | from a curve to a polygon with a short path, by Ethan Keller and G. Du, unchanged |
| `MoserPolygon/Checker.lean` | the checker |
| `MoserPolygon/Lists.lean`, `Long.lean`, `Force.lean`, `Length.lean`, `Sound.lean` | proof that the checker is right |
| `MoserPolygon/Shape.lean` | area of a polygon, and balanced sets of sides |
| `MoserPolygon/Load.lean` | reads the pieces from text files and joins the theorems |
| `MoserPolygon/Pentagon*.lean`, `MoserPolygon/Octagon/` | the two shapes |
| `tools/convert.py` | writes the final cases in the form that Lean reads |

## Credits

The files in `MoserWormCover` are unchanged copies from the [proof by G. Du](https://github.com/math-optimization-problems/c13a-moser-convex-worm-cover) (commit 046dd6f), which adapts the [formalization by Ethan Keller](https://github.com/ethan-keller/moser-worm-improved-bounds). Both are under the Apache License 2.0. Everything else in this folder was written by Claude Opus 5.6 (Anthropic) for Joost de Winter, and has the same license.
