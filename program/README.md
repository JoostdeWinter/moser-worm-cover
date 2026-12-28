# The proof program

`proof.cpp` looks for a proof that a convex polygon covers every curve of length 1, and checks each final case as soon as it is found. `second.cpp` is a second check of the final cases. It is written separately and is included by `proof.cpp`. Section 2 of [the paper](../paper/moser-cover-v2.pdf) explains the terms.

```sh
g++ -std=c++17 -O3 -march=native -ffast-math -fno-finite-math-only -pthread proof.cpp -o proof
ulimit -s 262144
ROOT=2519 SECOND=1 ./proof ../fifteen-sides/shape.txt 2 7200 60
```

For a quick test, the shape with 8 sides takes about 2 seconds:

```sh
ROOT=3000 SECOND=1 ./proof eight-sides.txt 2 60
```

The arguments are the shape, the number of threads, the time limit in seconds and, if wanted, the time between two progress lines. It needs g++ or clang on a 64-bit computer and no other libraries. The option `-ffast-math` only concerns the search. The checks use whole numbers.

| Setting | Meaning |
| --- | --- |
| `SECOND=1` | use the second check as well |
| `ROOT=number` | the first rotation: 1000 times the tangent of half its angle |
| `LOG=file` | write the result of each branch of the first rotation. The same command continues a run that was stopped. |
| `LEAN=folder` | write the case tree as text files for the Lean proof |

The program accepts any convex polygon with 3 to 20 sides, none of them parallel. If the polygon does not cover every curve, the program does not end by itself or reports a case that is stuck.

| Shape | Final cases | Time |
| --- | --- | --- |
| 8 sides (`eight-sides.txt`), area 0.2485967593 | 13,679 | 2 seconds on two cores |
| 15 sides, area 0.2473625157 | 1,399,765 | 10 minutes on two cores |
| 15 sides, area 0.2473357827 | 2,744,607 | 20 minutes on ten cores |

At the end the program prints how both checks went:

- **First check.** `check()` in `proof.cpp` tests every final case with whole numbers.
- **Second check.** `second.cpp` tests that each polygon in use lies inside the given one, finds the balanced sets by another formula, orders the contacts by exact fractions, and tests every interval of the boundary order that a visiting path can produce.
- **Complete tree.** Every branch gets the same share of the weight of its parent. The weights of all final cases together must be one, computed modulo the prime 2^61 − 1. This shows that no branch is missing. The program also counts that the number of final cases fits the number of branches.

`area.py` prints the exact area of a shape and checks that the shape contains a segment longer than one, which the proof needs.
