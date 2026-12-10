# Minimally-Sorted and $t$-Stack-Sortable Permutations under $s_{123, 132}$ (Zhang, arXiv:2405.01854, Conjectures 4.3, 4.4, 4.5)

- **Source:** Owen Zhang, *The Order of the (123, 132)-Avoiding Stack Sort* ([arXiv:2405.01854](https://arxiv.org/abs/2405.01854)), Section 4, Conjectures 4.3, 4.4, and 4.5.
- **Verdicts:**
  - **Conjecture 4.3 (necessary conditions on $\mathfrak{M}_n$):** **Proved for all $n \ge 5$**; literally false at $n = 3, 4$ (where the first bullet $\pi_1 \ge 2$ directly contradicts $\pi_{n-2} = 1$ at $n = 3$ and $\pi_{n-3} = 1$ at $n = 4$, and indeed $\mathfrak{M}_3 = \{123, 132\}$ and $\mathfrak{M}_4 = \{1234, 1243, 1324, 1342, 1423, 1432\}$ all have $\pi_1 = 1$).
  - **Conjecture 4.4 ($|\mathfrak{M}_{2n}| = (n+1)|\mathfrak{M}_{2n-1}|$):** **Proved for all $n \ge 1$.**
  - **Conjecture 4.5 (enumeration of $\mathrm{Sort}_{t, n}(123, 132)$):** **Resolved for all $t \ge 1$ and $n \ge 2t + 1$.** The literally printed index pairing ($n$ vs $n - 2$) is false for every $t \ge 1$ and $n \ge 2t + 1$ (for instance at $t = 1, n = 3$: $|\mathrm{Sort}_{1, 3}| = 4 \ne \frac{3+3}{2} |\mathrm{Sort}_{1, 1}| = 3$; at $t = 1, n = 5$: $|\mathrm{Sort}_{1, 5}| = 12 \ne \frac{5+3}{2} |\mathrm{Sort}_{1, 3}| = 16$). With the intended $n + 2$ vs $n$ alignment,
    $$|\mathrm{Sort}_{t, n+2}(123, 132)| = \begin{cases} \frac{n+3}{2} |\mathrm{Sort}_{t, n}(123, 132)| & \text{if } n \text{ is odd}, \\ \frac{n+4}{2} |\mathrm{Sort}_{t, n}(123, 132)| & \text{if } n \text{ is even}, \end{cases}$$
    is **proved for all $t \ge 1$ and all $n \ge 2t + 1$**.
- **Files:**
  - [`PROOF.md`](PROOF.md): complete proof of all three conjectures via the Large-Element Semiconjugacy Theorem, One-Step Backward Locking Lemma, Early-$m$ Rigidity Theorem, and Suffix Inflation Bijection.
  - [`verify_zhang_123_132.py`](verify_zhang_123_132.py): exact standalone Python verifier checking the semiconjugacy on full $S_1 \dots S_7$, every structural lemma, and exact counts $|\mathfrak{M}_n|$ and $|\mathrm{Sort}_{t, n}(123, 132)|$ through $n = 10$ (including explicit counterexamples to the literal printed edge cases).

## Run verification

```bash
python3 verify_zhang_123_132.py
```
