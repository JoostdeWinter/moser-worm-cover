# Optional numerical search for the upper certificate

Verification is independent of this folder. Use the parent directory’s `check.py` for that purpose.

The search ran on Linux with Python, NumPy 2.3.5 and SciPy 1.17.0. It uses SciPy’s internal HiGHS interface and multiprocessing with fork. Internal interfaces can vary between versions. The program uses a numerical linear approximation to choose nonnegative multipliers. If the current approximation leaves a possible obstruction, its contacts suggest either a visit comparison or a new rotation. A completed numerical tree still requires exact verification.

In this directory run the following command using a fresh output name. The last two arguments are the number of workers and the name. The slopes default to 761/1000 and 13/50, the starting parameter to −21/20. The offsets are in billionths.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 KA=761/1000 KB=13/50 FIRST=-21/20 python3 pentsearch.py 517390000 463350000 4 candidate
```

An outcome of `final 0` creates `candidate.json.gz`. Leave the originals in the parent directory unchanged. Put the candidate in a fresh directory as `pentagon.json.gz` alongside copies of `verify.py` and `audit.py`, then run each of those programs. Only a tree accepted by both checkers should be used. The lower certificate is separate. Its full curves, subdivision and row choices are already supplied in `kites.json.gz`.
