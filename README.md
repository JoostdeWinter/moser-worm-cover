# A smaller convex cover for Moser's worm problem

Moser asked in 1966 for the smallest shape that can cover every curve of length 1. This repository gives a convex polygon with eight sides and area **0.2485967593...** that covers every such curve, using rotations and translations only. It includes the complete proof, which is also checked in Lean.

![The shape with three curves of length 1 inside it](paper/cover.png)

- Exact area: 6904434120858907849280850330945750058482408537/27773628828406650464181228220407711814625000000
- This is an upper bound for constant 13a on [Optimization Constants in Mathematics](https://teorth.github.io/optimizationproblems/constants/13a.html). Lower is better. On 25 December 2026 the smallest value listed there was 0.2560904278 (unverified) and the smallest verified value was 0.2564005641.
- Reflections are not allowed here. If they are, a smaller cover is known: the quadrilateral of area 0.24633 by [Ethan Keller](https://arxiv.org/abs/2609.21968).
- The written argument is in [paper/moser-cover.pdf](paper/moser-cover.pdf).

## Check it yourself

You need Python 3.9 or later and no other packages.

```sh
python3 verify.py   # about 20 seconds on two cores
python3 audit.py    # about 40 seconds on two cores
```

`verify.py` uses exact fractions. `audit.py` uses integers with proven rounding margins. Each prints `PASS.` and the area, and stops with an error if any check fails. Both use all processor cores.

| File | Content |
| --- | --- |
| `cover.json.xz` | the shape and the proof (6 MB): 175,808 final cases, 19,100 rotations, 3,907 comparisons |
| `verify.py` | first checker |
| `audit.py` | second checker, written separately |
| `lean/` | the proof in Lean 4 (about 20 minutes), with its own instructions |
| `controls.py` | damages the proof in ten ways and tests that both checkers notice (several minutes) |
| `FORMAT.md` | the format of the proof file |
| `paper/` | the written argument |
| `search/` | the programs that found the proof (not needed for checking) |
| `earlier/` | the first version of 20 December 2026: a pentagon of area 0.2509544896, and a proof that no kite can do better than 0.25503818 |

## Status

The proof in `lean/` covers the whole argument: the shape is convex, it covers every curve of length 1, and it has the stated area. It uses only the three standard axioms of Lean. A second checker, con-ron, accepts the same proof. The two Python programs check the final cases and rely on the written argument in Section 2 of the paper. No independent person has reviewed the result yet.

## Related work (added 26 December 2026)

Two slightly smaller covers without reflections exist. [Tomás Correia](https://doi.org/10.5281/zenodo.25421571) published a hexagon of area 0.248490 on 19 December 2026, and [Pranav Bijwe](https://github.com/pranavbijwe/moser-worm-se2-record) refined it to 0.248489 on 24 December 2026. I became aware of both on 26 December 2026, one day after publishing the present shape, which was found independently. As far as I know, the present shape is the smallest cover without reflections that has a complete proof in Lean.

## Credits

The method builds on work by [Ethan Keller](https://arxiv.org/abs/2609.21968), [Toru Tanaka](https://github.com/truth-mines/moser-worm-direct-cover/tree/8c9f6fe9a80e06eeeb2981d685cf5ade3fc1513c), [Alex Gu](https://github.com/FireflySentinel/optimization-constants-llm-experiment/tree/a7dcaf1d16d13f4e0deb49af73783658c23d49c4/moser-worm-cover), [Devin Wright](https://github.com/teorth/optimizationproblems/pull/1083) and [Roberto Blanco Gómez](https://doi.org/10.5281/zenodo.25428536), whose certificates were the starting point.

**AI use.** GPT-6.3 Astra (OpenAI) made the first version of 20 December 2026: the pentagon, the certificate format, the search program and the first checkers. Claude Opus 5.6 (Anthropic) extended the search program to any convex polygon, found the present shape, and wrote the present checkers, the paper and the Lean proof. The Lean proof reuses files by Ethan Keller and G. Du (see `lean/THIRD_PARTY_NOTICES.md`). The checkers follow the design of the first version.

Author: Joost de Winter. License: Apache 2.0.
