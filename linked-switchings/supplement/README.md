# Programs

These programs belong to the paper that this repository accompanies. **They are not part of the formal proof, and the theorems in
`Challenge.lean` do not depend on them.** Except for `check_seed.py`, they concern counts and examples that are not formalized.

- `check_seed.py`: checks the statements about the pair on 41 vertices (Python 3 only, exact, about one second).
- `verify27.py` (with `linked2.py`): the example with 27 vertices. Also needs nauty (`nauty-labelg`).
- `rank.py` (with `pairwise.py`, `ranklib.py`, `gamma.py`): a sufficient condition for reconstructibility; `rank10_output.txt` is its output for ten vertices.
- `cmp07.py`: comparison with the condition of Wang and Xu (2007); `cmp07_output10.txt` is its output for ten vertices.
- `three.py` (with `mates_util.py`): three factors, and the search for single switchings.
- `fam44.py`: random extensions of the core (`g44.txt`).
- `scan.c`: lists of controllable graphs from the output of nauty `geng`; `pairs.txt`: the 58 pairs with the same data on ten vertices.

The programs other than `check_seed.py` need python-flint. The programs for the counts expect lists of graphs made with `scan.c`, which are
not included.
