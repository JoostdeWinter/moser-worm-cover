# A pentagonal cover for Moser’s worm problem

**20 December 2026 · Computer-assisted proof for independent review**

The [eight-page note](Moser-13a-v5.pdf) gives a single pentagon of area 166545946981 / 663650000000 = 0.25095448953665335… covering every unit curve by translations and rotations. It also excludes every convex kite of area at most 0.25503818. Together the results rule out a kite as a minimizer. The lower bound is restricted to kites. The minimum over all convex covers is still unknown.

## Exact construction

Use a = 0.761, b = 0.26, c = 0.51739 and d = 0.46335. The two inequalities are

    a |y| ≤ x ≤ c − b |y|
    x ≤ d

Write Y = c/(a+b) and Z = (c−d)/b. The vertices in counterclockwise order are (0,0), (aY,−Y), (d,−Z), (d,Z) and (aY,Y). The area is c²/(a+b) − (c−d)²/b. All input decimals are exact.

The two complete certificates and four exact replay programs need only the Python standard library. The numerical search is optional.

## How to verify

Extract the ZIP and open a terminal in this directory. Use Python 3.9 or later.

| Task | Windows | Linux or macOS |
| --- | --- | --- |
| Check both main certificates | `py -3 check.py` | `python3 check.py` |
| Include both alternative checks, examples and 12 negative controls | `py -3 check.py --full` | `python3 check.py --full` |

A successful run ends with “PASS. All requested checks completed.” The programs raise an exception on failure. The following files also run separately.

| Program | Expected result |
| --- | --- |
| `verify.py` | The exact pentagon, its five sides, 2,532 terminal cases and the fraction above |
| `audit.py` | The same area and 230,038 proper cyclic intervals |
| `kite.py` | 70,180 tested squares, 27 discarded squares and 1,029,950 exact chord tests |
| `kite_audit.py` | The lower bound from the original side inequalities on a common integer grid |
| `controls.py` | Rejection of eight damaged upper inputs and four damaged lower inputs |
| `examples.py` | All 24 placements on page 8, including the straight unit segment |

The controls additionally repeat calculations after omitting the visit comparisons or the two weak inequalities for the flat edge, keeping all other coefficients fixed. They report the number of cases that then lose the length contradiction. This is a diagnostic about these weights.

[FORMAT.md](FORMAT.md) describes the two compressed JSON files. `SHA256SUMS` covers the rest of the archive and can be verified on Linux with `sha256sum -c SHA256SUMS`. To compile the paper, enter `source` and run `tectonic Moser-13a-v5.tex`. The figures illustrate the geometry. The proof uses the exact data in the text and certificate files.

## Comparison with the public table

The last applicable entry under **Known upper bounds** on [Optimization Constants in Mathematics, 13a](https://teorth.github.io/optimizationproblems/constants/13a.html) at the time checked was [BG2026-13aR2] by Roberto Blanco Gómez. His exact fraction is

    317782408562042256759696368212683994370699
    / 1237950246312769767926301266911000000000000
    = 0.25670046878584659266748…

The pentagon uses 2.2384% less area than Blanco Gómez’s quadrilateral. The source for that comparison is the row BG2026-13aR2. Its Lean proof concerns his own construction. We have no Lean proof for the new bounds.

## Optional search

The [search directory](search/) includes the numerical program used to generate the upper tree and a short guide. Replay the two stored certificates to check the claims. Searching afresh can produce different weights or a different tree, depending on platform and linear programming routines.

## Scope, origins and review

OpenAI ChatGPT carried out the search, wrote this draft and the programs, and ran all checks as part of one investigation. The two upper programs share the geometric reduction on pages 2 and 3. The lower programs share the exclusion argument on pages 4 and 5. Independent review of both reductions and new Lean formalizations remain open. No optimality claim is made for all convex covers.

The proof builds on [Ethan Keller, Section 4](https://arxiv.org/abs/2609.21968v1), [Toru Tanaka’s symmetric kite](https://github.com/truth-mines/moser-worm-direct-cover/tree/8c9f6fe9a80e06eeeb2981d685cf5ade3fc1513c), [Alex Gu’s reversal argument](https://github.com/FireflySentinel/optimization-constants-llm-experiment/tree/a7dcaf1d16d13f4e0deb49af73783658c23d49c4/moser-worm-cover), [Devin Wright’s offset refinement](https://github.com/teorth/optimizationproblems/pull/1083) and [Roberto Blanco Gómez’s certificate, version 3](https://doi.org/10.5281/zenodo.25428536).

The investigation began from [Blanco Gómez’s files at commit a587a01](https://github.com/RobertoBlanco-lab/optimizationproblems/tree/a587a01da4b795bad3d968e0ffa306b29d75d9bb/lean_rigido/certificates/upper_rigido). The present upper construction uses five rational normals, a three-way rotation split and two extra weak inequalities for the cut. Its rotation tree starts at the half-angle parameter −21/20. The kite exclusion uses separate data. The upstream Apache 2.0 license text is included in `LICENSE-upstream.txt`.
