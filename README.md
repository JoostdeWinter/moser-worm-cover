# A smaller convex cover for Moser's worm problem

Moser asked in 1966 for the smallest shape that can cover every curve of length 1. This repository gives a convex polygon with fifteen sides that covers every such curve, using rotations and translations only. The complete proof is checked in Lean. A slightly smaller polygon of the same form is checked by a separate program.

| Shape | Area | How the proof is checked | Date |
| --- | --- | --- | --- |
| [15 sides](fifteen-sides/README.md) | **0.2473625157...** | Lean, and a C++ program that checks every final case in two separate ways | 28 December 2026 |
| [15 sides, smaller](fifteen-sides/README.md#the-smaller-shape) | **0.2473357827...** | the C++ program only | 28 December 2026 |
| 8 sides | 0.2485967593... | Lean, and two Python programs | 25 December 2026 |

![The shape with fifteen sides and three curves of length 1 inside it](fifteen-sides/shape.png)

- These areas are upper bounds for constant 13a on [Optimization Constants in Mathematics](https://teorth.github.io/optimizationproblems/constants/13a.html). Lower is better. On 27 December 2026 the smallest value listed there was 0.2479485223 (unverified) and the smallest verified value was 0.2564005641.
- Reflections are not allowed here. If they are, smaller covers are known: the quadrilateral of area 0.24633 by [Ethan Keller](https://arxiv.org/abs/2609.21968) and the hexagon of area 0.243900 by [Tomás Correia](https://doi.org/10.5281/zenodo.25421571).
- The written argument is in [paper/moser-cover-v2.pdf](paper/moser-cover-v2.pdf). The one for 8 sides is in [paper/moser-cover.pdf](paper/moser-cover.pdf).
- A numerical search suggests that shapes with this outline cannot have an area below about 0.2473. The smaller shape is close to its own limit: when it is shrunk by 0.002%, there is a curve of length 1 that no longer fits.

## Check it yourself

**15 sides, in Lean.** The build takes about 80 minutes on two processor cores. See [fifteen-sides/lean/README.md](fifteen-sides/lean/README.md).

```sh
cd fifteen-sides/lean
lake exe cache get
lake build Solution
```

**15 sides, with the C++ program.** It makes the proof again and checks every final case in two ways. This takes about 10 minutes on two cores.

```sh
cd program
g++ -std=c++17 -O3 -march=native -ffast-math -fno-finite-math-only -pthread proof.cpp -o proof
ulimit -s 262144
ROOT=2519 SECOND=1 ./proof ../fifteen-sides/shape.txt 2 7200 60
```

For the smaller shape, use `../fifteen-sides/smaller.txt`. That takes about 20 minutes on ten cores.

**8 sides.** You need Python 3.9 or later and no other packages.

```sh
python3 verify.py    # about 20 seconds on two cores
python3 audit.py     # about 40 seconds
```

| File | Content |
| --- | --- |
| `fifteen-sides/` | the two shapes with fifteen sides, and the proof in Lean |
| `program/` | the C++ program that finds and checks the proofs |
| `paper/` | the written arguments |
| `cover.json.xz` | the shape with 8 sides and its proof (6 MB): 175,808 final cases, 19,100 rotations, 3,907 comparisons |
| `lean/` | the Lean proof for 8 sides (about 20 minutes) |
| `verify.py`, `audit.py` | two checkers for 8 sides, written separately |
| `controls.py` | damages the proof for 8 sides in ten ways and tests that both checkers notice (several minutes) |
| `FORMAT.md` | the format of `cover.json.xz` |
| `search/` | the programs that found the proof for 8 sides |
| `earlier/` | the first version of 20 December 2026: a pentagon of area 0.2509544896, and a proof that no kite can do better than 0.25503818 |

## What is new in the proof

The proof splits all curves that do not fit into many cases. With the program and the Lean proof of 28 December 2026 the number of cases is more than ten times smaller. For the shape with 8 sides it goes from 175,808 to 13,679. Section 2.3 of the [paper](paper/moser-cover-v2.pdf) explains the three changes:

1. For each rotation, the proof uses a polygon inside the shape with fewer sides.
2. The order in which the sets of sides are treated is chosen for each rotation.
3. When the curve is known to be narrow enough for a set of sides, all later cases use this, with any three points of the curve.

## Status

The Lean proofs cover the whole argument: the shape is convex, it covers every curve of length 1, and it has the stated area. They use only the three standard axioms of Lean. The smaller shape with fifteen sides has no Lean proof. Its 2,744,607 final cases are checked by the C++ program, and it relies on the written argument in Section 2 of the paper. No independent person has reviewed the results for fifteen sides yet.

## Related work (updated 28 December 2026)

Other covers without reflections, from large to small:

- [Tomás Correia](https://doi.org/10.5281/zenodo.25421571), 19 December 2026: a hexagon of area 0.248490. [Pranav Bijwe](https://github.com/pranavbijwe/moser-worm-se2-record) refined it to 0.248489 on 24 December 2026. The shape with 8 sides was found independently of both.
- [Michael King](https://github.com/rincewind611/moser-worm-hexagon), 27 December 2026: a hexagon of area 0.248266 that starts from the one by Bijwe. It has a proof in Lean that uses the method and the Lean files of this repository.
- [Roberto Blanco Gómez](https://doi.org/10.5281/zenodo.25688823), 27 December 2026: a decagon of area 0.2479485223. Its proof uses the method, the search program and the checkers of this repository.

The hexagon by Correia and the decagon by Blanco Gómez were starting shapes in the search for the shape with fifteen sides.

## Credits

The method builds on work by [Ethan Keller](https://arxiv.org/abs/2609.21968), [Toru Tanaka](https://github.com/truth-mines/moser-worm-direct-cover/tree/8c9f6fe9a80e06eeeb2981d685cf5ade3fc1513c), [Alex Gu](https://github.com/FireflySentinel/optimization-constants-llm-experiment/tree/a7dcaf1d16d13f4e0deb49af73783658c23d49c4/moser-worm-cover), [Devin Wright](https://github.com/teorth/optimizationproblems/pull/1083) and [Roberto Blanco Gómez](https://doi.org/10.5281/zenodo.25428536), whose certificates were the starting point. The shape with fifteen sides also owes to the hexagon by [Tomás Correia](https://doi.org/10.5281/zenodo.25421571) and the decagon by [Roberto Blanco Gómez](https://doi.org/10.5281/zenodo.25688823).

**AI use.** GPT-6.3 Astra (OpenAI) made the first version of 20 December 2026: the pentagon, the certificate format, the search program and the first checkers. Claude Opus 5.6 (Anthropic) extended the method to any convex polygon, found the shapes with 8 and 15 sides, and wrote the present checkers, the C++ program, the papers and the Lean proofs. The Lean proofs reuse files by Ethan Keller and G. Du (see `lean/THIRD_PARTY_NOTICES.md`). The Python checkers follow the design of the first version.

Author: Joost de Winter. License: Apache 2.0.
