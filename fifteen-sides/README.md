# Fifteen sides, area 0.2473625157...

![The shape with fifteen sides and three curves of length 1 inside it](shape.png)

This convex polygon covers every curve of length 1, using rotations and translations only. The exact area is

144074466204751529338982688198378449093217520734385129829/582442597590558689672175456270381596056470694764000000000

The polygon is the set of points (x, y) with

| Sides 1 to 8 | Sides 9 to 15 |
| --- | --- |
| −x − 0.0846 y ≤ 0.348046 | x + 0.6228 y ≤ 0.147712 |
| −0.5278 x − y ≤ 0.249063 | x + 0.7163 y ≤ 0.150655 |
| −0.4617 x − y ≤ 0.232367 | x + 0.8976 y ≤ 0.21693 |
| −0.346 x − y ≤ 0.206735 | x + 0.9685 y ≤ 0.248581 |
| −0.2488 x − y ≤ 0.188094 | 0.8815 x + y ≤ 0.297207 |
| x + 0.3581 y ≤ 0.178047 | −x + 0.1278 y ≤ 0.376916 |
| x + 0.48 y ≤ 0.151225 | −x + 0.0871 y ≤ 0.358486 |
| x + 0.5086 y ≤ 0.14825 |  |

The proof has 1,399,765 final cases, 81,002 rotations and 16,914 comparisons. It uses 1,179 polygons inside this one.

## The smaller shape

The same normals with slightly smaller limits give a polygon of area **0.2473357827...** that also covers every curve of length 1. The exact area is

1972498726938764363110191948858202612261815508426431627839/7974983259316880520126710093548301853696291051384000000000

| Sides 1 to 8 | Sides 9 to 15 |
| --- | --- |
| −x − 0.0846 y ≤ 0.34803 | x + 0.6228 y ≤ 0.147706 |
| −0.5278 x − y ≤ 0.249051 | x + 0.7163 y ≤ 0.150648 |
| −0.4617 x − y ≤ 0.232358 | x + 0.8976 y ≤ 0.216921 |
| −0.346 x − y ≤ 0.206727 | x + 0.9685 y ≤ 0.248569 |
| −0.2488 x − y ≤ 0.188083 | 0.8815 x + y ≤ 0.297195 |
| x + 0.3581 y ≤ 0.178039 | −x + 0.1278 y ≤ 0.376899 |
| x + 0.48 y ≤ 0.151217 | −x + 0.0871 y ≤ 0.358462 |
| x + 0.5086 y ≤ 0.148243 |  |

Its proof has 2,744,607 final cases, 197,357 rotations and 21,893 comparisons. The C++ program checks every final case in two separate ways. There is no Lean proof for this shape.

## Files

| File | Content |
| --- | --- |
| `lean/` | the complete proof in Lean 4. See [lean/README.md](lean/README.md) |
| `shape.txt` | the shape: the number of sides, then X, Y and H of each side, for (X/10000) x + (Y/10000) y ≤ H/1000000 |
| `result.txt` | the output of the C++ program for this shape |
| `smaller.txt`, `smaller_result.txt` | the same for the smaller shape |

## How the proof was made

```sh
cd program
g++ -std=c++17 -O3 -march=native -ffast-math -fno-finite-math-only -pthread proof.cpp -o proof
ulimit -s 262144
mkdir data
ROOT=2519 SECOND=1 LEAN=data ./proof ../fifteen-sides/shape.txt 2 7200 60
```

The program looks for the case tree and checks every final case in two ways with whole numbers. With `LEAN` it also writes the files that Lean reads. The search uses ordinary floating-point numbers, so another computer can find a slightly different tree. Any tree that passes the checks is a proof.

`python3 program/area.py fifteen-sides/shape.txt`, run from the main folder, prints the exact area. It also checks that the shape contains a segment longer than one, which the proof needs.
