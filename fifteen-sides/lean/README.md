# Lean proof for fifteen sides

A proof in [Lean 4](https://lean-lang.org) that an explicit convex polygon with fifteen sides covers every curve of length one, using rotations and translations only.

The theorem is `moser_fifteen`. `Challenge.lean` states it with all definitions it needs and uses only Mathlib. `Solution.lean` proves it. In words: the set given by the fifteen inequalities is convex, every continuous curve of length one fits in it after a rotation and a translation, and its area is

144074466204751529338982688198378449093217520734385129829/582442597590558689672175456270381596056470694764000000000 = 0.24736251572387904…

This is an upper bound for constant 13a on [Optimization Constants in Mathematics](https://teorth.github.io/optimizationproblems/constants/13a.html). The theorem does not say that the polygon is the smallest possible one. Reflections are not allowed. If they are, smaller covers are known: the quadrilateral of area 0.24633 by [Ethan Keller](https://arxiv.org/abs/2609.21968) and the hexagon of area 0.243900 by [Tomás Correia](https://doi.org/10.5281/zenodo.25421571).

The proof uses the three standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`). It has no `sorry` and no `native_decide`.

## Check it

```
lake exe cache get
lake build Solution
```

The build needs about 80 minutes on two processor cores, 8 GB of memory and 14 GB of disk space, including Mathlib.

## How it works

1. A curve that does not fit gives a convex polygon whose corners are visited by a path of length at most one (`MoserWormCover`).
2. For each rotation of this polygon some balanced set of sides of the shape is too wide. The same holds for every polygon inside the shape (`MoserPolygon/Shape.lean`). This uses Helly's theorem.
3. A tree of rotations and comparisons splits all possibilities into final cases. In each final case a weighted sum of inequalities shows that the path is longer than one (`MoserPolygon/Sound.lean`).

The kernel of Lean checks the tree with `MoserPolygon/Checker.lean`. The tree has 81,002 rotations, 16,914 comparisons and 1,399,765 final cases. It is cut into 21,252 pieces, and each piece is one theorem.

The files are based on the [Lean proof for eight sides](../../lean/README.md). Three things are different:

- A rotation may use the balanced sets of a polygon inside the shape. The 1,179 polygons are in `data/fifteen/inner*.txt`. Lean checks that each of them lies inside the shape and that its list of balanced sets is complete.
- The balanced sets may be treated in any order, which can differ from rotation to rotation.
- A final case can have up to 127 contact points. The limit was 63.

| File | Content |
| --- | --- |
| `MoserWormCover/` | from a curve to a polygon with a short path, by Ethan Keller and G. Du, unchanged |
| `MoserPolygon/Checker.lean` | the checker |
| `MoserPolygon/Lists.lean`, `Long.lean`, `Force.lean`, `Length.lean`, `Sound.lean` | proof that the checker is right |
| `MoserPolygon/Shape.lean` | area of a polygon, balanced sets of sides, and polygons inside |
| `MoserPolygon/Load.lean` | reads the pieces from text files and joins the theorems |
| `MoserPolygon/Fifteen/` | the shape |
| `data/fifteen/` | the polygons inside and the case tree, as text files that Lean reads |
| `tools/shape.py` | writes the Lean files for a shape |
| `formalization.yaml` | sources, authorship and status for the [Palomar registry](https://palomar-registry.org) |

## The data files

The numbered files in `data/fifteen` were written by the C++ program in the folder `program` (see [the page of the shape](../README.md)). `tools/shape.py` then wrote `inner*.txt` and the files in `MoserPolygon/Fifteen`.

Each numbered file starts with the number of its first piece, the number of pieces, and the normals of the polygons it uses. A piece starts with the choices that lead to it, last one first: the rotations (cosine and sine times r, then r), each with the number of its polygon, the number of the chosen set and the sets that came before it, and then the comparisons. Its tree follows:

| Line | Meaning |
| --- | --- |
| `R c s r p S...` | a rotation with polygon p and the order of its sets, followed by one subtree for each set |
| `C....` | a comparison of two contacts, followed by two subtrees |
| `H` | the next piece of the proof comes here |
| `L... w w w` | a final case: all small numbers as one character each (two from 79 on), then the weights |

## Credits

The files in `MoserWormCover` are unchanged copies from the [proof by G. Du](https://github.com/math-optimization-problems/c13a-moser-convex-worm-cover) (commit 046dd6f), which adapts the [formalization by Ethan Keller](https://github.com/ethan-keller/moser-worm-improved-bounds). Both are under the Apache License 2.0. Everything else in this folder was written by Claude Opus 5.6 (Anthropic) for Joost de Winter, and has the same license.
