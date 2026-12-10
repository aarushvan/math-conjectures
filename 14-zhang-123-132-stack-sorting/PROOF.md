# Complete Resolution of Conjectures 4.3, 4.4, and 4.5 of Zhang (arXiv:2405.01854)

- **Source:** Owen Zhang, *The Order of the (123, 132)-Avoiding Stack Sort* ([arXiv:2405.01854](https://arxiv.org/abs/2405.01854)), Section 4.
- **Definitions:** Let $s := s_{123, 132} : S_n \to S_n$ be the $\{123, 132\}$-avoiding stack-sorting map (stack read top-to-bottom): reading $\pi = \pi_1 \cdots \pi_n$ from left to right, before pushing $\pi_i$, pop from the stack while pushing $\pi_i$ would create a top-to-bottom $123$ or $132$ pattern, i.e., **while the stack contains at least two elements strictly greater than $\pi_i$**; after all letters are pushed, flush the stack from top to bottom.
  - Set $k := \lfloor (n - 1)/2 \rfloor$ and $\epsilon := (n + 1) \bmod 2 \in \{0, 1\}$, so $n = 2k + 1 + \epsilon$. Call elements in $\{1, \dots, k\}$ **small** and elements in $\{k + 1, \dots, n\}$ **large** (note $k + 1 = \lfloor (n + 1)/2 \rfloor$).
  - By Berlow's Theorem ([arXiv:2008.01164](https://arxiv.org/abs/2008.01164)), $\pi \in S_n$ is periodic under $s$ if and only if $\pi$ is **half-decreasing**:
    $$\pi_{n-1} = 1,\; \pi_{n-3} = 2,\; \dots,\; \pi_{n - 2k + 1} = k.$$
  - For $\pi \in S_n$, let $\mathrm{ord}(\pi) := \min\{t \ge 0 : s^t(\pi) \text{ is periodic}\}$. By Zhang's Theorem 1.1, $\max_{\pi \in S_n} \mathrm{ord}(\pi) = 2k$.
  - Let $\mathfrak{M}_n := \{\pi \in S_n : \mathrm{ord}(\pi) = 2k\}$ be the set of minimally-sorted permutations, and let $\mathrm{Sort}_{t, n}(123, 132) := \{\pi \in S_n : \mathrm{ord}(\pi) \le t\}$ be the set of $t$-stack-sortable permutations.

---

## Summary of Results

1. **Conjecture 4.3 (Necessary Conditions on $\mathfrak{M}_n$):**
   - For $n = 3$ and $n = 4$, the literal statement is **false** (the first bullet $\pi_1 \ge \lfloor (n+1)/2 \rfloor = 2$ contradicts $\pi_{n-2} = 1$ at $n = 3$ and $\pi_{n-3} = 1$ at $n = 4$; explicitly, $\mathfrak{M}_3 = \{123, 132\}$ and $\mathfrak{M}_4 = \{\pi \in S_4 : \pi_1 = 1\}$).
   - For **every $n \ge 5$** and every $\pi \in \mathfrak{M}_n$:
     - $\pi_1 \ge \lfloor (n+1)/2 \rfloor$;
     - if $n$ is odd, $\pi_{n-2} = 1$ and $\pi_{n-1}, \pi_n \ge \lfloor (n+1)/2 \rfloor$;
     - if $n$ is even, $\pi_{n-3} = 1$ and $\pi_{n-2}, \pi_{n-1}, \pi_n \ge \lfloor (n+1)/2 \rfloor$.
2. **Conjecture 4.4 (Ratio of Minimally-Sorted Counts):** For **every integer $n \ge 1$**,
   $$|\mathfrak{M}_{2n}| = (n + 1)\,|\mathfrak{M}_{2n - 1}|.$$
3. **Conjecture 4.5 (Enumeration of $\mathrm{Sort}_{t, n}(123, 132)$):**
   - The literally printed formula pairing $n$ with $n - 2$ is **false** for every $t \ge 1$ and $n \ge 2t + 1$ (e.g., at $t = 1, n = 3$: $|\mathrm{Sort}_{1, 3}| = 4 \ne 3 \cdot |\mathrm{Sort}_{1, 1}| = 3$; at $t = 1, n = 5$: $|\mathrm{Sort}_{1, 5}| = 12 \ne 4 \cdot |\mathrm{Sort}_{1, 3}| = 16$).
   - With the intended $n + 2$ vs $n$ index pairing, for **every $t \ge 1$ and every $n \ge 2t + 1$**,
     $$|\mathrm{Sort}_{t, n+2}(123, 132)| = \begin{cases} \frac{n+3}{2}\,|\mathrm{Sort}_{t, n}(123, 132)| & \text{if } n \text{ is odd}, \\ \frac{n+4}{2}\,|\mathrm{Sort}_{t, n}(123, 132)| & \text{if } n \text{ is even}. \end{cases}$$

---

## 1. The Large-Element Semiconjugacy Theorem

For any integers $n \ge 1$ and $0 \le m \le n$, let $\overline{W}_{n, m}$ denote the set of words of length $n$ containing each of $1, 2, \dots, m$ exactly once and $n - m$ copies of a formal symbol $\infty$ (ordered by $1 < 2 < \dots < m < \infty$). Define the projection $\Phi_m : S_n \to \overline{W}_{n, m}$ by replacing every element $> m$ with $\infty$ and keeping $1, \dots, m$ unchanged.

Define the reduced stack-sorting map $\bar{s} : \overline{W}_{n, m} \to \overline{W}_{n, m}$ by:
- when $\infty$ arrives, push $\infty$ without popping;
- when $x \in \{1, \dots, m\}$ arrives, pop from the top of the stack while $\#\{y \in S : y > x\} \ge 2$, then push $x$;
- flush the stack top-to-bottom at the end.

Notice that in both $s$ and $\bar{s}$, the bottom element of a nonempty stack is never popped before the final flush (a stack of size $1$ cannot contain two elements $> x$), so $s(\pi)_n = \pi_1$ and $\bar{s}(w)_n = w_1$.

**Theorem 1 (Strict Semiconjugacy).** For all $n \ge 1$, $0 \le m \le n$, and $\pi \in S_n$,
$$\Phi_m(s(\pi)) = \bar{s}(\Phi_m(\pi)).$$
Consequently, for $k = \lfloor (n-1)/2 \rfloor$, $\mathrm{ord}(\pi) = \mathrm{ord}_{\bar{s}}(\Phi_k(\pi))$ depends only on $\Phi_k(\pi)$, and every fiber $\Phi_k^{-1}(w)$ has size $(n - k)!$.

*Proof.* Run $s(\pi)$ and $\bar{s}(\Phi_m(\pi))$ in lockstep. At any step, split the stack of $s(\pi)$ as $A \cdot L$ (bottom to top), where $A$ ends at the topmost small element ($\le m$), or $A = \emptyset$ if no small element is on the stack, and $L$ consists strictly of large elements ($> m$). Split the stack of $\bar{s}(\Phi_m(\pi))$ similarly as $\bar{A} \cdot \bar{L}$.

We first note that $A$ always contains **at most one** large element: initially $A = \emptyset$; when a large element $y > m$ arrives, since $A$ has at most one large element and no small element exceeds $y$, $y$ never pops into $A$ (it only pops from $L$); when a small element $x \le m$ arrives, it pops until at most one element $> x$ (hence at most one large element) remains on the stack before pushing $x$.

Let $\mathrm{out}$ and $\overline{\mathrm{out}}$ be the outputs emitted so far. We maintain three loop invariants before each letter of $\pi$:
1. $\Phi_m(A) = \bar{A}$;
2. $\Phi_m(\mathrm{out}) \cdot \infty^{|L|} = \overline{\mathrm{out}} \cdot \infty^{|\bar{L}|}$;
3. $|L| \ge 1 \iff |\bar{L}| \ge 1$ whenever $A$ contains zero large elements.

All three hold initially ($A = \bar{A} = L = \bar{L} = \mathrm{out} = \overline{\mathrm{out}} = \emptyset$).

- **Incoming large element $y > m$ (mapped to $\infty$):** In $s(\pi)$, $y$ never touches $A$; it pops $r \ge 0$ large elements from $L$ to $\mathrm{out}$ and pushes $y$ onto $L$. Thus $\Phi_m(\mathrm{out}) \cdot \infty^{|L|}$ appends one $\infty$, $A$ is unchanged, and the new $L'$ has $|L'| = |L| - r + 1 \ge 1$. In $\bar{s}(\Phi_m(\pi))$, $\infty$ pops nothing and pushes $\infty$ onto $\bar{L}$, so $\overline{\mathrm{out}} \cdot \infty^{|\bar{L}|}$ also appends one $\infty$, $\bar{A}$ is unchanged, and $|\bar{L}'| \ge 1$. All three invariants persist.

- **Incoming small element $x \le m$:** Let $c := \#\{z \in A : z > x\} = \#\{z \in \bar{A} : z > x\}$ (equal by invariant 1).
  - *Case $c \ge 1$:* Every element of $L$ (resp. $\bar{L}$) exceeds $x$, so while $L$ is nonempty there are $\ge c + 1 \ge 2$ elements $> x$ on the stack. Hence $x$ first pops all of $L$ (resp. $\bar{L}$), making $\Phi_m(\mathrm{out}) = \overline{\mathrm{out}}$ by invariant 2 and reducing the stacks to $A$ and $\bar{A}$. Since $\Phi_m(A) = \bar{A}$ and comparisons against $x \le m$ depend only on $\Phi_m$, the remaining pops from $A$ and $\bar{A}$ match identically, and pushing $x$ yields $\Phi_m(A') = \bar{A}'$, $L' = \bar{L}' = \emptyset$, preserving all three invariants.
  - *Case $c = 0$:* Then $A$ contains zero large elements (and all elements of $A$ are $< x$). By invariant 3, $L$ and $\bar{L}$ are either both empty (no pops in either run) or both nonempty. In the latter case, $x$ pops $|L| - 1$ large elements from $L$ (leaving one large element on the stack) and pops $|\bar{L}| - 1$ copies of $\infty$ from $\bar{L}$ (leaving one $\infty$). By invariant 2, after these pops $\Phi_m(\mathrm{out}) = \overline{\mathrm{out}}$, the new stacks are $A' = A \cdot (\text{large}) \cdot x$ and $\bar{A}' = \bar{A} \cdot \infty \cdot x$ with $\Phi_m(A') = \bar{A}'$, and $L' = \bar{L}' = \emptyset$. All three invariants persist.

At the final flush, $L$ and $\bar{L}$ flush first (yielding $\Phi_m(\mathrm{out}) = \overline{\mathrm{out}}$ by invariant 2), followed by $A$ and $\bar{A}$ (identical under $\Phi_m$ by invariant 1). Hence $\Phi_m(s(\pi)) = \bar{s}(\Phi_m(\pi))$.

Finally, since half-decreasingness depends only on the positions of $1, \dots, k$, we have $\Phi_k(\pi) = \mathrm{HD}_n := (\infty^{1+\epsilon}, k, \infty, k-1, \infty, \dots, 2, \infty, 1, \infty)$ iff $\pi$ is periodic, so $\mathrm{ord}(\pi) = \mathrm{ord}_{\bar{s}}(\Phi_k(\pi))$. $\square$

In particular, for any $0 \le m_1 \le m_2 \le n$, the forgetful projection $\Phi_{m_1} : \overline{W}_{n, m_2} \to \overline{W}_{n, m_1}$ (replacing $m_1 + 1, \dots, m_2$ by $\infty$) also satisfies $\Phi_{m_1} \circ \bar{s} = \bar{s} \circ \Phi_{m_1}$.

---

## 2. Suffix Commutation, Backward Locking, and Proof of Conjecture 4.5

For a word $w \in \overline{W}_{n, k}$, write $w^{+1}$ for the word obtained by incrementing every small element $x \in \{1, \dots, k\}$ to $x + 1$ while keeping $\infty$ fixed. Let $m(w) \in \{0, 1, \dots, k\}$ denote the largest integer $m$ such that $w$ ends in the alternating half-decreasing suffix
$$(m,\ \infty,\ m-1,\ \infty,\ \dots,\ 2,\ \infty,\ 1,\ \infty).$$
Notice that $m(w) = k$ if and only if $w = \mathrm{HD}_n$.

**Lemma 2 (Suffix Commutation).** Let $w \in \overline{W}_{n, k}$ satisfy $w_1 = \infty$. Then
$$\bar{s}\big(w^{+1} \cdot (1, \infty)\big) = \bar{s}(w)^{+1} \cdot (1, \infty).$$

*Proof.* Write $\bar{s}(w) = u \cdot \infty$ (since the bottom of the stack $w_1 = \infty$ exits last). In running $\bar{s}$ on $w^{+1} \cdot (1, \infty)$, the prefix $w^{+1}$ has identical relative order to $w$, so right before the suffix $(1, \infty)$ arrives, the output equals the pre-flush output of $\bar{s}(w)$ incremented by $+1$, and the stack equals the final stack of $\bar{s}(w)$ incremented by $+1$ (with $w_1^{+1} = \infty$ at the bottom). When $1$ arrives, every element on the stack exceeds $1$, so $1$ pops everything strictly above the bottom $\infty$ (emitting the rest of $u^{+1}$), leaving $[\infty, 1]$ on the stack. Then the final $\infty$ is pushed, leaving $[\infty, 1, \infty]$, and the final flush emits $(\infty, 1, \infty)$. Thus the full output is $u^{+1} \cdot (\infty, 1, \infty) = (u \cdot \infty)^{+1} \cdot (1, \infty) = \bar{s}(w)^{+1} \cdot (1, \infty)$. $\square$

**Lemma 3 (One-Step Backward Locking).** Let $w \in \overline{W}_{n, k}$ and $u := \bar{s}(w)$.
1. If $m(u) \ge 1$, then $w_1 = \infty$.
2. $m(u) \le m(w) + 1$.

*Proof.*
1. If $m(u) \ge 1$, then $u_n = \infty$; since $u_n = w_1$, we get $w_1 = \infty$.
2. We induct on $m(u)$. The cases $m(u) \le 1$ are trivial since $m(w) \ge 0$. Now suppose $m(u) \ge 2$, so $u$ ends in $(2, \infty, 1, \infty)$ and $w_1 = \infty$ by part (1).
   We first prove that $w$ ends in $(1, \infty)$, i.e., $m(w) \ge 1$. Consider the suffix $R$ of $w$ strictly after $1$. When $1$ arrives during $\bar{s}(w)$, it pops everything above the bottom $w_1 = \infty$, leaving stack $[\infty, 1]$, and $1$ is never popped before the final flush.
   - Suppose $R$ contains some small element $\ge 2$, and let $s_{\min}$ be the smallest element of $R$. When $s_{\min}$ arrives onto $[\infty, 1, \dots]$, because $w_1 = \infty > s_{\min}$ lies below $1$, $s_{\min}$ pops every element strictly above $1$ (each of which exceeds $s_{\min}$) and is pushed directly onto $[\infty, 1]$, forming $[\infty, 1, s_{\min}]$. Since no subsequent element of $R$ is smaller than $s_{\min}$, $s_{\min}$ stays directly above $1$ until the final flush, so $u$ ends in $(s_{\min}, 1, \infty)$, contradicting $u_{n-2} = \infty$.
   - Hence $R = \infty^r$ for some $r \ge 0$ (no small elements after $1$). Therefore $2$ arrives **before** $1$ in $w$. When $2$ arrives, it pops everything above $w_1 = \infty$, leaving $[\infty, 2]$, and $2$ cannot be popped by any element $> 2$, so $2$ remains directly above $w_1 = \infty$ until $1$ arrives. Thus $2$ is the very last element popped by $1$. Afterward $R = \infty^r$ is pushed onto $[\infty, 1]$, so the final flush emits $(\infty^r, 1, \infty)$ immediately after $2$. That is, $u$ ends in $(2, \infty^r, 1, \infty)$. Comparing with $(2, \infty, 1, \infty)$ forces $r = 1$, so $w$ ends in $(1, \infty)$!

   Write $w = (w')^{+1} \cdot (1, \infty)$ with $w' \in \overline{W}_{n-2, k-1}$ and $w'_1 = \infty$. By Lemma 2, $u = \bar{s}(w')^{+1} \cdot (1, \infty)$, so $m(u) = m(\bar{s}(w')) + 1$ and $m(w) = m(w') + 1$. By the induction hypothesis on $w'$, $m(\bar{s}(w')) \le m(w') + 1$, whence $m(u) \le m(w) + 1$. $\square$

**Theorem 4 (Complete Resolution of Conjecture 4.5).**
Let $\overline{\mathrm{Sort}}_{t, n} := \{w \in \overline{W}_{n, k} : \bar{s}^t(w) = \mathrm{HD}_n\}$ where $k = \lfloor (n - 1)/2 \rfloor$. For every integer $t \ge 0$ and every $n \ge 2t + 1$, the map
$$\psi : \overline{\mathrm{Sort}}_{t, n} \longrightarrow \overline{\mathrm{Sort}}_{t, n+2}, \qquad \psi(w) := w^{+1} \cdot (1, \infty),$$
is a bijection. Consequently, for all $t \ge 1$ and $n \ge 2t + 1$,
$$|\mathrm{Sort}_{t, n+2}(123, 132)| = \begin{cases} \frac{n+3}{2}\,|\mathrm{Sort}_{t, n}(123, 132)| & \text{if } n \text{ is odd}, \\ \frac{n+4}{2}\,|\mathrm{Sort}_{t, n}(123, 132)| & \text{if } n \text{ is even}. \end{cases}$$

*Proof.* Since $n \ge 2t + 1$, we have $k = \lfloor (n - 1)/2 \rfloor \ge t$.
- **Well-definedness ($\psi(\overline{\mathrm{Sort}}_{t, n}) \subseteq \overline{\mathrm{Sort}}_{t, n+2}$):** Let $w \in \overline{\mathrm{Sort}}_{t, n}$, so $m(\bar{s}^t(w)) = m(\mathrm{HD}_n) = k$. Iterating Lemma 3(2) backwards from $t$ down to $j + 1$ ($0 \le j \le t - 1$) gives
  $$m(\bar{s}^{j+1}(w)) \ge k - (t - j - 1) \ge 1,$$
  so Lemma 3(1) yields $\bar{s}^j(w)_1 = \infty$ for all $0 \le j \le t - 1$. Repeated application of Lemma 2 therefore gives
  $$\bar{s}^t(w^{+1} \cdot (1, \infty)) = \bar{s}^t(w)^{+1} \cdot (1, \infty) = \mathrm{HD}_n^{+1} \cdot (1, \infty) = \mathrm{HD}_{n+2},$$
  so $\psi(w) \in \overline{\mathrm{Sort}}_{t, n+2}$.
- **Injectivity and surjectivity:** Injectivity of $\psi$ is immediate. For surjectivity, let $u \in \overline{\mathrm{Sort}}_{t, n+2}$. Since $n + 2$ has $k' = k + 1 \ge t + 1$ small elements and $m(\bar{s}^t(u)) = k'$, iterating Lemma 3(2) $t$ times yields $m(u) \ge k' - t \ge 1$ (so $u$ ends in $(1, \infty)$) and $m(\bar{s}^{j+1}(u)) \ge 1$ for all $0 \le j \le t - 1$ (so $\bar{s}^j(u)_1 = \infty$ for all $0 \le j \le t - 1$). Write $u = w^{+1} \cdot (1, \infty)$ with $w \in \overline{W}_{n, k}$. By induction on $j = 0, \dots, t$ using Lemma 2 (at step $j$, $w^{(j)} := \bar{s}^j(w)$ satisfies $w^{(j)}_1 = \bar{s}^j(u)_1 = \infty$), we obtain $\bar{s}^t(u) = \bar{s}^t(w)^{+1} \cdot (1, \infty) = \mathrm{HD}_{n+2}$, hence $\bar{s}^t(w) = \mathrm{HD}_n$ and $w \in \overline{\mathrm{Sort}}_{t, n}$.
- **Factoring out large elements:** By Theorem 1, $|\mathrm{Sort}_{t, n}(123, 132)| = (n - k)!\,|\overline{\mathrm{Sort}}_{t, n}|$ and $|\mathrm{Sort}_{t, n+2}(123, 132)| = (n + 2 - (k + 1))!\,|\overline{\mathrm{Sort}}_{t, n+2}| = (n - k + 1)!\,|\overline{\mathrm{Sort}}_{t, n}|$. Thus the ratio is
  $$n - k + 1 = n - \left\lfloor \frac{n-1}{2} \right\rfloor + 1 = \begin{cases} \frac{n+3}{2} & \text{if } n \text{ is odd}, \\ \frac{n+4}{2} & \text{if } n \text{ is even}. \end{cases} \qquad \square$$

*Remark on the literal printed version of Conjecture 4.5:* Zhang wrote $|\mathrm{Sort}_{t, n}| = \frac{n+3}{2}|\mathrm{Sort}_{t, n-2}|$ (odd $n \ge 2t + 1$) and $\frac{n+4}{2}|\mathrm{Sort}_{t, n-2}|$ (even $n \ge 2t + 1$). That printed form has an off-by-two index shift: for $t = 1$, $|\mathrm{Sort}_{1, 1}| = 1$, $|\mathrm{Sort}_{1, 3}| = 4$, $|\mathrm{Sort}_{1, 5}| = 12$, $|\mathrm{Sort}_{1, 7}| = 48$, so $|\mathrm{Sort}_{1, 3}|/|\mathrm{Sort}_{1, 1}| = 4 \ne 3$ and $|\mathrm{Sort}_{1, 5}|/|\mathrm{Sort}_{1, 3}| = 3 \ne 4$ (whereas $|\mathrm{Sort}_{1, 5}|/|\mathrm{Sort}_{1, 3}| = 3 = \frac{3+3}{2}$ and $|\mathrm{Sort}_{1, 7}|/|\mathrm{Sort}_{1, 5}| = 4 = \frac{5+3}{2}$).

---

## 3. The Early-$m$ Rigidity Theorem

To prove Conjectures 4.3 and 4.4, we establish a universal rigidity property for the image $\bar{s}^{m-1}(\overline{W}_{n, m})$.

**Theorem 5 (Early-$m$ Rigidity).** Let $m \ge 1$, $n \ge 2m + 1$, and $e := n - 2m - 1 \ge 0$. Suppose $u \in \bar{s}^{m-1}(\overline{W}_{n, m})$ begins with $(\infty^a, x)$ for some $0 \le a \le e$ and some small element $x \in \{1, \dots, m\}$. Then $x = m$ and $u$ is uniquely determined:
$$u = (\infty^a,\ m,\ \infty^{2 + e - a},\ m-1,\ \infty,\ m-2,\ \infty,\ \dots,\ 2,\ \infty,\ 1,\ \infty).$$

*Proof.* We induct on $m \ge 1$.
- **Base case $m = 1$:** Here $n = 3 + e$ and $u \in \overline{W}_{n, 1}$ contains only a single small element $x = 1$ and $2 + e$ copies of $\infty$. If $u$ begins with $(\infty^a, 1)$ with $0 \le a \le e$, then all remaining $2 + e - a$ letters must be $\infty$, giving $u = (\infty^a, 1, \infty^{2+e-a})$.

- **Induction step ($m - 1 \to m$, $m \ge 2$):** Let $u = \bar{s}(v)$ with $v \in \bar{s}^{m-2}(\overline{W}_{n, m})$, and suppose $u$ begins with $(\infty^a, x)$ for $0 \le a \le e$ and $x \in \{1, \dots, m\}$.
  Apply the forgetful projection $\Phi_{m-1} : \overline{W}_{n, m} \to \overline{W}_{n, m-1}$ (replacing $m$ with $\infty$). By Theorem 1,
  $$v' := \Phi_{m-1}(v) \in \bar{s}^{m-2}(\overline{W}_{n, m-1}),$$
  where the extra-$\infty$ parameter for $(n, m - 1)$ is $e' := n - 2(m - 1) - 1 = e + 2$.

  **Claim:** The first small element of $v'$ (i.e., the first element of $v$ in $\{1, \dots, m-1\}$) appears at $0$-indexed position $a' \le a + 2$.
  *Proof of Claim.* Suppose for contradiction that the first $a + 3$ letters of $v'$ are all $\infty$. Then the prefix of $v$ of length $a + 3$ lies in $\{m, \infty\}$ and contains at most one $m$ and at least $a + 2$ copies of $\infty$.
  - If $m$ does not appear in this prefix, $v$ begins with $\infty^{a+3}$. The first small element of $v$ (or the final flush) then emits at least $a + 2 > a$ copies of $\infty$ before emitting any small element, contradicting that $u$ begins with $(\infty^a, x)$.
  - If the prefix is $(\infty^p, m, \infty^q)$ with $p + q \ge a + 2$: when $p \ge 1$, $m$ pops $p - 1$ copies of $\infty$ leaving $[\infty, m]$, then $\infty^q$ is pushed, and the next small element $y < m$ (or the final flush) pops all $q$ copies of $\infty$ before emitting $m$, giving at least $(p - 1) + q \ge a + 1 > a$ leading $\infty$'s in $u$; when $p = 0$, $q \ge a + 2$ copies of $\infty$ are pushed above $[m]$ and all $q \ge a + 2 > a$ are popped before any small element is emitted. Both cases contradict that $u$ begins with $(\infty^a, x)$. $\blacksquare$

  Since $a' \le a + 2 \le e + 2 = e'$, the induction hypothesis applies to $v' \in \bar{s}^{m-2}(\overline{W}_{n, m-1})$ and fixes $v'$ uniquely:
  $$v' = \Phi_{m-1}(v) = (\infty^{a'},\ m-1,\ \infty^{4 + e - a'},\ m-2,\ \infty,\ \dots,\ 2,\ \infty,\ 1,\ \infty).$$
  The word $v$ is obtained from $v'$ by replacing a single $\infty$ with $m$. We evaluate $\bar{s}(v)$ according to which $\infty$ is replaced:

  1. **Replacing an $\infty$ after $m - 1$:**
     - *In the block $\infty^{4 + e - a'}$ between $m - 1$ and $m - 2$:* write this block as $(\infty^c, m, \infty^d)$ with $c + d = 3 + e - a'$.
       - If $a' \ge 1$: $m - 1$ pops $a' - 1$ copies of $\infty$ leaving $[\infty, m - 1]$; then $\infty^c$ is pushed, and $m$ (which is $< \infty$) pops all $c$ copies of $\infty$ (since the bottom $\infty$ is $> m$), leaving $[\infty, m - 1, m]$; then $\infty^d$ is pushed, and $m - 2$ pops all $d$ copies of $\infty$ before popping $m$. Thus the number of leading $\infty$'s emitted before any small element is $(a' - 1) + c + d = e + 2 > e \ge a$, impossible.
       - If $a' = 0$: $m - 1$ sits on $[m - 1]$, $\infty^c$ is pushed; if $c \ge 1$, $m$ pops $c - 1$ copies of $\infty$ leaving $[m - 1, \infty, m]$, and $m - 2$ pops $d$ copies of $\infty$ before $m$, giving $(c - 1) + d = e + 2 > e \ge a$ leading $\infty$'s; if $c = 0$, $m - 2$ pops all $d = 3 + e > e \ge a$ copies of $\infty$ before $m$. Impossible.
     - *After $m - 2$:* then all $4 + e - a'$ copies of $\infty$ between $m - 1$ and $m - 2$ are popped by $m - 2$ before any small element is emitted, yielding at least $\max(0, a' - 1) + (4 + e - a') \ge e + 3 > e \ge a$ leading $\infty$'s. Impossible.

  2. **Replacing an $\infty$ before $m - 1$:** Then $a' \ge 1$, and the prefix of $v$ up to $m - 1$ is $(\infty^p, m, \infty^q, m - 1)$ with $p + q = a' - 1$.
     - *If $p = 0$:* $m$ sits at the bottom of the stack $[m]$, $\infty^q$ is pushed, and $m - 1$ pops all $q$ copies of $\infty$ (leaving $[m, m - 1]$, without popping the bottom $m$). Then $\infty^{4 + e - a'}$ is pushed, and $m - 2$ pops all $4 + e - a'$ copies of $\infty$ before popping $m - 1$. Thus the number of leading $\infty$'s is $q + (4 + e - a') = e + 3 > e \ge a$, impossible.
     - *If $p \ge 1$:* $m$ pops $p - 1$ copies of $\infty$ leaving $[\infty, m]$; then $\infty^q$ is pushed; then $m - 1$ pops all $q$ copies of $\infty$ and then pops $m$, leaving $[\infty, m - 1]$. Hence the first small element emitted is $x = m$, preceded by $(p - 1) + q = a' - 2$ copies of $\infty$. Matching $(\infty^a, x)$ forces $a' = a + 2$.
       Now the remaining input after $m - 1$ is $(\infty^{2 + e - a}, m - 2, \infty, m - 3, \infty, \dots, 2, \infty, 1, \infty)$, processed on stack $[\infty, m - 1]$:
       - $m - 2$ pops $\infty^{2 + e - a}$ and $m - 1$, leaving $[\infty, m - 2]$;
       - inductively, each $j = m - 3, \dots, 1$ pops the preceding $\infty$ and $j + 1$, leaving $[\infty, j]$;
       - the final $\infty$ sits on $[\infty, 1]$ and flushes as $(\infty, 1, \infty)$.
       Therefore
       $$u = \bar{s}(v) = (\infty^a,\ m,\ \infty^{2 + e - a},\ m-1,\ \infty,\ m-2,\ \infty,\ \dots,\ 2,\ \infty,\ 1,\ \infty),$$
       completing the induction. $\square$

---

## 4. Proof of Conjectures 4.3 and 4.4

For $n \ge 5$, set $k = \lfloor (n - 1)/2 \rfloor \ge 2$ and $\epsilon = (n + 1) \bmod 2 \in \{0, 1\}$, and define the distinguished word
$$\mathbf{y}_n := (k,\ \infty^{2 + \epsilon},\ k - 1,\ \infty,\ k - 2,\ \infty,\ \dots,\ 2,\ \infty,\ 1,\ \infty) \in \overline{W}_{n, k}.$$
For $0 \le j \le k - 1$, define the suffix pattern
$$P_j^{(\epsilon)} := (j + 1,\ \infty^{2 + \epsilon},\ j,\ \infty,\ j - 1,\ \infty,\ \dots,\ 1,\ \infty).$$
Note that $P_{k-1}^{(\epsilon)} = \mathbf{y}_n$ and $P_0^{(\epsilon)} = (1, \infty^{2 + \epsilon})$.

**Lemma 6 (Valley-Region Order Drop When $\sigma_n = \infty$).** Let $n \ge 3$ and $k = \lfloor (n - 1)/2 \rfloor \ge 1$. Suppose $\pi \in S_n$ has all $k$ small elements $\{1, \dots, k\}$ in its valley-region $\pi_{[\mathfrak{B}(\pi):n]}$ (in Zhang's terminology, Section 2 of [arXiv:2405.01854]), and set $\sigma = \Phi_k(\pi)$.
1. $\mathrm{ord}(\sigma) \le k$.
2. If $\sigma_n = \infty$ (i.e., $\pi_n > k$), then $\mathrm{ord}(\sigma) \le k - 1$.

*Proof.* Part (1) is Zhang's Lemma 3.8 (`2msorts`), whose proof uses only that all small elements lie in the valley-region of $\pi$. We prove part (2) by induction on $k \ge 1$.
- **Base case $k = 1$ ($n = 3, 4$):** Since $1$ is in the valley-region and $\pi_n > 1$, the last valley-block is $(1)$ at position $n - 1$, so $\sigma = \mathrm{HD}_n$ and $\mathrm{ord}(\sigma) = 0 = k - 1$.
- **Induction step $k \ge 2$:** Suppose all $k$ small elements lie in the valley-region of $\pi$ and $\pi_n > k$. By Zhang's Proposition 3.2 (`valleys`), the valley-blocks $\overline{v_1}, \dots, \overline{v_r}$ concatenate to $(M, M - 1, \dots, 1)$, so $\pi_{n-1} = 1$ and $\sigma$ ends in $(1, \infty)$. Moreover, the valley-region contains at most $k$ valley-blocks and $k$ separators, so its length is at most $2k < n$; by Zhang's Lemma 3.5 (`invariantexpansion1`), all $k$ small elements remain in the valley-region of $s^j(\pi)$ for every $j \ge 0$, so $\mathfrak{B}(s^j(\pi)) \ge 2$ and hence $\bar{s}^j(\sigma)_1 = \infty$ for all $j \ge 0$.
  Write $\sigma = (\sigma')^{+1} \cdot (1, \infty)$ with $\sigma' \in \overline{W}_{n-2, k-1}$. Repeated application of Lemma 2 gives $\bar{s}^j(\sigma) = \bar{s}^j(\sigma')^{+1} \cdot (1, \infty)$ for all $j \ge 0$, so $\mathrm{ord}(\sigma) = \mathrm{ord}(\sigma')$.
  - *Case (i): The last valley-block is $\overline{v_r} = (1)$.* Deleting the final pair $(1, \pi_n)$ from $\pi$ and standardizing yields $\pi' \in S_{n-2}$ with $\Phi_{k-1}(\pi') = \sigma'$ and all $k - 1$ small elements in the valley-region of $\pi'$ (since $1$ was smaller than every element of $\pi_{[1:n-2]}$, the valley-blocks $\overline{v_1}, \dots, \overline{v_{r-1}}$ and separators $a_1, \dots, a_{r-1}$ are preserved). By part (1) for $k - 1$, $\mathrm{ord}(\sigma) = \mathrm{ord}(\sigma') \le k - 1$.
  - *Case (ii): $|\overline{v_r}| \ge 2$, so $\pi_{n-2} = 2, \pi_{n-1} = 1, \pi_n > k$.* Consider $\tau := s(\pi)$ (with $\Phi_k(\tau) = \bar{s}(\sigma)$). Since $\sigma_1 = \infty$ and $\sigma$ ends in $(2, 1, \infty)$, during $\bar{s}(\sigma)$ the element $2$ sits directly above the bottom $\infty$ until popped by $1$, after which the final $\infty$ is pushed and flushed, so $\bar{s}(\sigma)$ ends in $(2, \infty, 1, \infty)$. Thus in $\tau = s(\pi)$, $(1)$ is now a **singleton** last valley-block, all $k$ small elements remain in the valley-region of $\tau$ (by `invariantexpansion1`), and $\tau_n = \pi_1 > k$. Deleting $(1, \tau_n)$ from $\tau$ and standardizing yields $\tau' \in S_{n-2}$ with $\Phi_{k-1}(\tau') = \bar{s}(\sigma')$, all $k - 1$ small elements in the valley-region of $\tau'$, and $\bar{s}(\sigma')_{n-2} = \sigma'_1 = \infty$ (since $\sigma'_1 = \sigma_1 = \infty$). By the induction hypothesis (2) applied to $\tau'$, $\mathrm{ord}(\bar{s}(\sigma')) \le k - 2$, whence $\mathrm{ord}(\sigma) = \mathrm{ord}(\sigma') = 1 + \mathrm{ord}(\bar{s}(\sigma')) \le k - 1$. $\square$

**Proposition 7 (Unique $(k - 1)$-Step Bottleneck).** For every $n \ge 5$ ($k = \lfloor (n - 1)/2 \rfloor \ge 2$),
$$\overline{\mathfrak{M}}_n := \{w \in \overline{W}_{n, k} : \mathrm{ord}(w) = 2k\} = \bar{s}^{-(k-1)}(\mathbf{y}_n).$$

*Proof.*
- ($\subseteq$): Let $w \in \overline{\mathfrak{M}}_n$ and set $\tau := \bar{s}^{k-1}(w)$ and $\sigma := \bar{s}^k(w) = \bar{s}(\tau)$. Choose $\pi \in \Phi_k^{-1}(w)$. By Zhang's Corollary 3.6 (`msorts`), all $k$ small elements lie in the valley-region of $s^k(\pi)$ (whose $\Phi_k$-image is $\sigma$). Since $\mathrm{ord}(\sigma) = 2k - k = k$, Lemma 6(2) forces $\sigma_n \ne \infty$. Because $\sigma_n = \tau_1$, we have $\tau_1 \in \{1, \dots, k\}$. Applying Theorem 5 with $m = k$, $e = \epsilon$, and $a = 0$ to $\tau \in \bar{s}^{k-1}(\overline{W}_{n, k})$ immediately forces $\tau = \mathbf{y}_n$.
- ($\supseteq$): Direct evaluation gives
  $$\bar{s}(\mathbf{y}_n) = (\infty^{3 + \epsilon},\ k - 1,\ \infty,\ k - 2,\ \infty,\ \dots,\ 2,\ \infty,\ 1,\ k),$$
  $$\bar{s}^2(\mathbf{y}_n) = (\infty^{3 + \epsilon},\ k - 1,\ \infty,\ \dots,\ 2,\ k,\ 1,\ \infty).$$
  Since $k \ge 2$, the position $n - 2$ of $\bar{s}^2(\mathbf{y}_n)$ is $k \ne \infty$, so $m(\bar{s}^2(\mathbf{y}_n)) = 1$. By Lemma 3(2), reaching $m(\mathrm{HD}_n) = k$ from $\bar{s}^2(\mathbf{y}_n)$ requires at least $k - 1$ further sorts, so $\mathrm{ord}(\mathbf{y}_n) \ge 2 + (k - 1) = k + 1$. Thus every $w \in \bar{s}^{-(k-1)}(\mathbf{y}_n)$ satisfies $\mathrm{ord}(w) = (k - 1) + \mathrm{ord}(\mathbf{y}_n) \ge 2k$; since $\mathrm{ord}(w) \le 2k$ by Zhang's Theorem 1.1, we get $\mathrm{ord}(w) = 2k$ and $w \in \overline{\mathfrak{M}}_n$. $\square$

**Lemma 8 (Backward Suffix Propagation).** Let $n \ge 5$, $k = \lfloor (n - 1)/2 \rfloor \ge 2$, $\epsilon = (n + 1) \bmod 2$, and $1 \le j \le k - 1$. If $w \in \overline{W}_{n, k}$ and $u := \bar{s}(w)$ ends in $P_j^{(\epsilon)}$, then $w_1 = \infty$ and $w$ ends in $P_{j-1}^{(\epsilon)}$.

*Proof.* We induct on $j \ge 1$.
- **Base case $j = 1$:** Here $u$ ends in $P_1^{(\epsilon)} = (2, \infty^{2+\epsilon}, 1, \infty)$, so $w_1 = u_n = \infty$. Repeating the exact argument from Lemma 3(2) for the suffix $R$ of $w$ after $1$: if $R$ contained any small element, its minimum $s_{\min}$ would exit immediately before $(1, \infty)$, contradicting $u_{n-2} = \infty$. Thus $R = \infty^r$ for some $r \ge 0$, so $2$ arrives before $1$ and is the last element popped by $1$, causing $u$ to end in $(2, \infty^r, 1, \infty)$. Comparing with $P_1^{(\epsilon)}$ forces $r = 2 + \epsilon$, so $w$ ends in $(1, \infty^{2+\epsilon}) = P_0^{(\epsilon)}$.
- **Induction step ($j \ge 2$):** Since $P_j^{(\epsilon)}$ ends in $(2, \infty, 1, \infty)$, we have $m(u) \ge 2$. By Lemma 3, $w_1 = \infty$ and $w$ ends in $(1, \infty)$, so $w = (w')^{+1} \cdot (1, \infty)$ with $w' \in \overline{W}_{n-2, k-1}$ and $w'_1 = \infty$. By Lemma 2, $u = \bar{s}(w')^{+1} \cdot (1, \infty)$, so $\bar{s}(w')$ ends in $P_{j-1}^{(\epsilon)}$. By the induction hypothesis, $w'$ ends in $P_{j-2}^{(\epsilon)}$, hence $w = (w')^{+1} \cdot (1, \infty)$ ends in $P_{j-1}^{(\epsilon)}$. $\square$

**Theorem 9 (Proof of Conjecture 4.3 for all $n \ge 5$).** For every $n \ge 5$ and every $\pi \in \mathfrak{M}_n$, $w := \Phi_k(\pi)$ satisfies $w_1 = \infty$ and ends in $(1, \infty^{2+\epsilon})$. Equivalently, $\pi_1 \ge \lfloor (n+1)/2 \rfloor$, and:
- for odd $n \ge 5$, $\pi_{n-2} = 1$ and $\pi_{n-1}, \pi_n \ge \lfloor (n+1)/2 \rfloor$;
- for even $n \ge 6$, $\pi_{n-3} = 1$ and $\pi_{n-2}, \pi_{n-1}, \pi_n \ge \lfloor (n+1)/2 \rfloor$.

*Proof.* By Proposition 7, $\bar{s}^{k-1}(w) = \mathbf{y}_n = P_{k-1}^{(\epsilon)}$. Applying Lemma 8 inductively for $j = k - 1, k - 2, \dots, 1$ shows that for every $0 \le r \le k - 2$, $\bar{s}^r(w)_1 = \infty$ and $\bar{s}^r(w)$ ends in $P_r^{(\epsilon)}$. Taking $r = 0$ gives $w_1 = \infty$ and that $w$ ends in $P_0^{(\epsilon)} = (1, \infty^{2+\epsilon})$. $\square$

**Lemma 10 (Suffix Inflation Commutation).** Let $k \ge 2$ and $0 \le j \le k - 2$. For any $v \in \overline{W}_{2k+1, k}$ with $v_1 = \infty$ and ending in $P_j^{(0)}$, write $v = A \cdot P_j^{(0)}$ and define $\iota_j(v) := A \cdot P_j^{(1)} \in \overline{W}_{2k+2, k}$ (replacing the block $\infty^2$ right after $j + 1$ with $\infty^3$). Also set $\iota_{k-1}(\mathbf{y}_{2k+1}) := \mathbf{y}_{2k+2}$. Then:
$$\bar{s}(v) \text{ ends in } P_{j+1}^{(0)} \iff \bar{s}(\iota_j(v)) \text{ ends in } P_{j+1}^{(1)},$$
and whenever this holds, $\bar{s}(\iota_j(v)) = \iota_{j+1}(\bar{s}(v))$.

*Proof.* Write $v = A \cdot (j + 1) \cdot \infty^2 \cdot B$ and $\iota_j(v) = A \cdot (j + 1) \cdot \infty^3 \cdot B$, where $B = (j, \infty, j - 1, \infty, \dots, 1, \infty)$ (empty when $j = 0$). Note that $A$ starts with $v_1 = \infty$, so after processing $A \cdot (j + 1)$ both runs produce the exact same output $\mathrm{out}_1$ and the exact same stack $S_1$, with $v_1 = \infty$ at the bottom and $j + 1$ at the top. Next, $\infty^2$ (resp. $\infty^3$) is pushed onto $S_1$.
- If $j = 0$ ($B = \emptyset$), then $j + 1 = 1$ popped everything above $v_1 = \infty$, so $S_1 = [\infty, 1]$, and the final flush produces $\bar{s}(v) = \mathrm{out}_1 \cdot (\infty^2, 1, \infty)$ and $\bar{s}(\iota_0(v)) = \mathrm{out}_1 \cdot (\infty^3, 1, \infty)$.
- If $j \ge 1$, then $B$ starts with $j$. Because the bottom element $v_1 = \infty$ of $S_1$ is $> j$, as long as any $\infty$ sits above $S_1$ there are at least two elements $> j$ on the stack; hence $j$ pops all copies of $\infty$ above $S_1$ (emitting $\infty^2$ vs $\infty^3$), then pops $j + 1$ (since $j + 1 > j$ is on top of $S_1$), and finishes processing $B$ identically in both runs! Thus $\bar{s}(v) = \mathrm{out}_1 \cdot \infty^2 \cdot \mathrm{out}_2$ and $\bar{s}(\iota_j(v)) = \mathrm{out}_1 \cdot \infty^3 \cdot \mathrm{out}_2$, where $\mathrm{out}_2$ begins with $j + 1$.

In both cases, $\mathrm{out}_1 \cdot \infty^2 \cdot \mathrm{out}_2$ ends in $P_{j+1}^{(0)} = (j + 2, \infty^2, j + 1, \infty, \dots, 1, \infty)$ if and only if $\mathrm{out}_1$ ends in $j + 2$ and $\mathrm{out}_2 = (j + 1, \infty, \dots, 1, \infty)$, which holds if and only if $\mathrm{out}_1 \cdot \infty^3 \cdot \mathrm{out}_2$ ends in $P_{j+1}^{(1)}$; and when this holds, $\bar{s}(\iota_j(v)) = \iota_{j+1}(\bar{s}(v))$. $\square$

**Theorem 11 (Proof of Conjecture 4.4 for all $m \ge 1$).** For every integer $m \ge 1$,
$$|\mathfrak{M}_{2m}| = (m + 1)\,|\mathfrak{M}_{2m - 1}|.$$

*Proof.*
- For $m = 1$: $\mathfrak{M}_1 = S_1$ ($|\mathfrak{M}_1| = 1$) and $\mathfrak{M}_2 = S_2$ ($|\mathfrak{M}_2| = 2 = 2 \cdot 1$).
- For $m = 2$: direct check gives $\overline{\mathfrak{M}}_3 = \{(1, \infty, \infty)\}$ ($|\mathfrak{M}_3| = 2! \cdot 1 = 2$) and $\overline{\mathfrak{M}}_4 = \{(1, \infty, \infty, \infty)\}$ ($|\mathfrak{M}_4| = 3! \cdot 1 = 6 = 3 \cdot 2$).
- For $m \ge 3$: set $k := m - 1 \ge 2$, so $2m - 1 = 2k + 1$ and $2m = 2k + 2$ both have $k$ small elements. By Theorem 9, every $w \in \overline{\mathfrak{M}}_{2k+1}$ has $w_1 = \infty$ and ends in $P_0^{(0)} = (1, \infty^2)$, and every $w' \in \overline{\mathfrak{M}}_{2k+2}$ has $w'_1 = \infty$ and ends in $P_0^{(1)} = (1, \infty^3)$, so $w' = \iota_0(w) = w \cdot \infty$ for a unique $w \in \overline{W}_{2k+1, k}$ with $w_1 = \infty$ ending in $P_0^{(0)}$.

  We show that for every $w \in \overline{W}_{2k+1, k}$ with $w_1 = \infty$ ending in $P_0^{(0)}$,
  $$w \in \overline{\mathfrak{M}}_{2k+1} \iff w \cdot \infty \in \overline{\mathfrak{M}}_{2k+2}.$$
  - ($\Rightarrow$): If $w \in \overline{\mathfrak{M}}_{2k+1}$, then by Proposition 7 and Lemma 8, $\bar{s}^j(w)_1 = \infty$ and $\bar{s}^j(w)$ ends in $P_j^{(0)}$ for all $0 \le j \le k - 2$, with $\bar{s}^{k-1}(w) = \mathbf{y}_{2k+1}$. Inductively applying Lemma 10 for $j = 0, 1, \dots, k - 2$ gives $\bar{s}^{j+1}(w \cdot \infty) = \iota_{j+1}(\bar{s}^{j+1}(w))$, so $\bar{s}^{k-1}(w \cdot \infty) = \iota_{k-1}(\mathbf{y}_{2k+1}) = \mathbf{y}_{2k+2}$, whence $w \cdot \infty \in \overline{\mathfrak{M}}_{2k+2}$ by Proposition 7.
  - ($\Leftarrow$): If $w' = w \cdot \infty \in \overline{\mathfrak{M}}_{2k+2}$, then by Proposition 7 and Lemma 8, $\bar{s}^j(w')_1 = \infty$ and $\bar{s}^j(w')$ ends in $P_j^{(1)}$ for all $0 \le j \le k - 2$, with $\bar{s}^{k-1}(w') = \mathbf{y}_{2k+2}$. Inductively applying Lemma 10 for $j = 0, 1, \dots, k - 2$ shows that $\bar{s}^{j+1}(w)$ ends in $P_{j+1}^{(0)}$ and $\iota_{j+1}(\bar{s}^{j+1}(w)) = \bar{s}^{j+1}(w')$ (note also $\bar{s}^{j+1}(w)_1 = \bar{s}^{j+1}(w')_1 = \infty$ for $j \le k - 3$ since $\iota_{j+1}$ leaves the first letter unchanged). At $j = k - 2$ this gives $\iota_{k-1}(\bar{s}^{k-1}(w)) = \mathbf{y}_{2k+2}$, hence $\bar{s}^{k-1}(w) = \mathbf{y}_{2k+1}$, so $w \in \overline{\mathfrak{M}}_{2k+1}$ by Proposition 7.

  Thus $w \mapsto w \cdot \infty$ is a bijection $\overline{\mathfrak{M}}_{2m-1} \xrightarrow{\sim} \overline{\mathfrak{M}}_{2m}$. By Theorem 1,
  $$|\mathfrak{M}_{2m}| = (m + 1)!\,|\overline{\mathfrak{M}}_{2m}| = (m + 1) \cdot m!\,|\overline{\mathfrak{M}}_{2m-1}| = (m + 1)\,|\mathfrak{M}_{2m-1}|. \qquad \square$$
