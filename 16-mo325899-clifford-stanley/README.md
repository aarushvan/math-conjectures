# 16. How large is the Clifford-Stanley kernel?

[The original question](https://mathoverflow.net/questions/325899) asks for
a construction of $a_n$ independent null vectors of $R-D$, where $a_n$
counts Dyck paths of peak sum $n$ ([OEIS A129528](https://oeis.org/A129528)).
Here $R$ changes the power-sum basis to the monomial basis in degree $n$
and $D$ is its diagonal.

**Partial answer.** We prove $d(n)=\dim\ker(R-D)\le a_n$ for **every** $n$.
We also prove $\liminf d(n)/a_n\ge 2/e$ and verify equality by exact
rational arithmetic through $n=36$. Equality in all degrees remains open.

## What explains the Dyck paths?

The [proof](PROOF.md) computes the kernel of the first nonzero part of
the operator, the quadratic derivation $E(C)=C^2$. Homogenizing a series
as the ratio of two series turns its constants into invariant polynomials.
Polarization then gives the symmetric-group coinvariant ring. The resulting
Hilbert series in each length $l$ is $q^l\mathrm{Cat}_l(q)$, exactly the
peak-sum polynomial for Dyck paths of semilength $l$.

The length filtration gives the upper bound. For $n<3l+4$ every basis
vector of the quadratic kernel can be corrected to an actual right null
vector. At $n=16$ this procedure gives 38 independent vectors. The exact
nullity is 39, so the automatic construction alone leaves one dimension
unexplained. The verifier solves that extra equation directly and checks all
39 vectors in degree 16. The remaining lifting question is confined to $3l+4\le n\le l^2$.

## Exact checks

The original [notes](NOTES.md) derive the cubic normal form and report
direct ranks through 25 and full normal-form ranks through 30. The new
[truncated rank test](PROOF.md#5-an-exact-smaller-test-for-equality)
gives the following further results. The rank column refers to the
truncated operator.

| $n$ | Source dimension | Target dimension | Rank | $d(n)=a_n$ |
|---:|---:|---:|---:|---:|
| 31 | 3494 | 3442 | 3242 | 812 |
| 32 | 4182 | 4168 | 3903 | 974 |
| 33 | 4970 | 5022 | 4668 | 1165 |
| 34 | 6958 | 6932 | 6470 | 1393 |
| 35 | 8258 | 8317 | 7716 | 1658 |
| 36 | 9778 | 9952 | 9183 | 1975 |

Run from this directory with Python 3.10 or later, standard library only.

```sh
python3 verify_mo325899.py --quick
python3 verify_lifting.py
python3 verify_lifting.py --vectors 16
python3 verify_lifting.py --through 36
```

The default lifting check constructs independent right null vectors and
checks them against the literal matrix through 16. The longer command
checks the truncated ranks and the Dyson rank identity, and can take
several minutes. The mathematical arguments are written proofs without
Lean formalization.
