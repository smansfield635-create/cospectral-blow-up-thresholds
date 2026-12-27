# Numerical programs

These programs belong to the paper that this repository accompanies. **They are not part of the formal proof, and no
theorem in `Challenge.lean` depends on them.** Three of them concern statements that are not in this repository.

They were run with Python 3.13, numpy 2.5.5, scipy 1.18.1 and sympy 1.14.0. Run them from this directory.

| Command | What it does | Result obtained |
|---|---|---|
| `python3 cospectral_check.py` | builds one star and one chain graph of order 14 with integer data and compares both spectra in exact arithmetic; the control leaves out the edges inside the groups | both spectra equal; control: not equal |
| `python3 star_chain.py 4 100` | thresholds of a star and a chain with 4 slow stages, floating point | ratio of the thresholds 1.973 |
| `python3 counterexample.py` | a single slow neighbour that is ignited although the linear response suggests otherwise (statement not in this repository) | product 0.945, below 1 |
| `python3 factor_four.py` | a computable quantity that gives the threshold up to a factor 4, on 40 small random graphs (statement not in this repository) | product between 0.872 and 1.000; the proved range is 0.25 to 1 |
| `python3 maps.py FILE real 60` | thresholds on a network map (statement not in this repository); the map files are not included | not rerun for this package |

`threshold.py` and `load_map.py` contain functions used by the others.

The graphs whose thresholds can be computed directly have moderate ratios. Large ratios come from the proof, not from
these computations.
