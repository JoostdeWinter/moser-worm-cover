# How the proof was found

These programs are not needed for checking the result. They were run on Linux with Python 3.13, NumPy 2.5 and SciPy 1.18.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
CFG=shape.json BUDGET=9000000 python3 polysearch.py 2 found   # about 26 minutes on two cores
python3 shrink.py found.json.gz cover.json.xz                 # a few minutes
python3 ../verify.py cover.json.xz
python3 ../audit.py cover.json.xz
```

`shape.json` holds the sides of the polygon. The first number after `polysearch.py` is the number of processes. `polysearch.py` is an extended version of `earlier/search/pentsearch.py`, the search program of the first version. `shrink.py` removes unused inequalities and shortens the weights. These steps reduced the proof from 45 MB to 6 MB. The published file was made with an earlier two-part form of `shrink.py`. Another computer or another SciPy version can find a different proof.
