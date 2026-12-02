# 12. Phan Three-Layer Lattice C₄-Free Density

The stronger density bound in [MathOverflow #507835](https://mathoverflow.net/questions/507835) holds for dimensions two through four and fails in dimension five. The four-cycle counting bound is `3/4` in every dimension, and a parity pattern attains it in dimension four. In dimension five, a residue pattern attains limiting density `29/40` in Phan's finite boxes. The exact extremal density in dimension five remains between `29/40` and `11/15`.

- [Dimension-five counterexample and finite-box proof](N5_COUNTEREXAMPLE.md)
- [Lean residue certificate, finite-block lemma, and exact inequalities](PhanFiniteBlocks.lean) 🟡
- [Independent Python verification of the dimension-five pattern](verify_phan_n5.py)
- [Counting proof, dimension-four construction, and periodic search results](NOTES.md)
- [CPU periodic search](phan_periodic.py) and [exploratory GPU notebook](colab_phan_gpu.ipynb)

~~~sh
lean PhanFiniteBlocks.lean
python3 -B verify_phan_n5.py
python3 -B phan_periodic.py --dimensions 2 3 4 --periods 3 4 6
~~~
