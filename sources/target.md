# Target: Single-Row and Odd-Column Single-Gap Law and Exact Infinite-Product Factorization for the Open Superstring Character Family

## Definitions and Setup

Fix an even integer $D = 2r + 2 \ge 4$ (so $r \in \mathbb{Z}_{\ge 1}$; the critical superstring dimension $D = 10$ corresponds to $r = 4$), with massive little groups $\mathrm{Spin}(2r + 1)$ and $\mathrm{SO}(2r + 1)$ of Cartan type $B_r$. Let $\pi : \mathrm{Spin}(2r + 1) \to \mathrm{SO}(2r + 1)$ be the double cover. Fix a generic element $\tilde{g}$ in a maximal torus of $\mathrm{Spin}(2r + 1)$ represented by torus angles $(\theta_1, \dots, \theta_r) \in \mathbb{R}^r$ (determined modulo $2\pi\mathbb{Z}^r$ with even coordinate sum, so half-integer weight characters are well-defined on $\tilde{g}$), let $g = \pi(\tilde{g}) \in \mathrm{SO}(2r + 1)$ be its projection in the defining $(2r+1)$-dimensional representation with eigenvalues $1, e^{\pm i\theta_1}, \dots, e^{\pm i\theta_r}$, and set $x_a = e^{i\theta_a}$ and $x_a^{1/2} = e^{i\theta_a/2}$ for $a = 1, \dots, r$.

**Physical Scope.** For $D = 10$ ($r = 4$), the odd powers of $u$ in the formal series $Z_{\mathrm{NS}}^+(u, g)$ and, at the massive levels $N \ge 1$, the formal series $Z_{\mathrm{R}}^+(q, \tilde{g})$ below are the GSO-projected Neveu-Schwarz and Ramond light-cone character generating functions of the open superstring organized under the massive little group $\mathrm{SO}(9)$ and $\mathrm{Spin}(9)$ (Corollary 1). For $D \ne 10$ ($r \ne 4$), the theorems concern this formal light-cone character family organized under $\mathrm{SO}(D - 1)$ and $\mathrm{Spin}(D - 1)$, and do not assert the existence of a Lorentz-invariant or consistent interacting superstring theory in non-critical dimensions.

Every dominant integral weight of $\mathrm{SO}(2r + 1)$ is represented by a weakly decreasing $r$-tuple of nonnegative integers $\lambda = (\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_r \ge 0)$, identified with the partition obtained by stripping trailing zeros:
- the empty partition $()$ denotes the trivial (scalar) representation $(0, \dots, 0)$;
- $(k)$ denotes a single row of length $k \ge 1$;
- $(1^h)$ denotes a single column of height $h \in \{1, \dots, r\}$;
- $(k^h)$ denotes a rectangle of width $k \ge 1$ and height $h \in \{1, \dots, r\}$.

Let $\ell(\lambda) = \#\{a : \lambda_a > 0\}$ be the length of $\lambda$, and let $d(\lambda) = \#\{\lambda_a : 1 \le a \le \ell(\lambda)\}$ be the number of distinct nonzero part sizes of $\lambda$.

### Neveu-Schwarz (NS) Sector

Define the formal generating series in an indeterminate $u$:
$$Z_{\mathrm{NS}}^+(u, g) = \prod_{m \ge 1} \frac{1 - u^{2m}}{\det(1 - u^{2m} g)} \cdot \frac{\det(1 + u^{2m-1} g)}{1 + u^{2m-1}}.$$
This is the full product before the GSO projection: its constant coefficient is $1$, and it has even powers of $u$. The projection keeps the odd powers of $u$, and it is made below in the definition of the levels $H_N^{\mathrm{NS}}$.
For each integer $n \ge 0$, let $c_D(\lambda, n) \in \mathbb{Z}$ be the coefficient of the irreducible $\mathrm{SO}(2r + 1)$ character $\chi_\lambda^{\mathrm{SO}(2r+1)}(g)$ in $[u^n] Z_{\mathrm{NS}}^+(u, g)$, and set
$$M_D^{\mathrm{NS}}(\lambda; u) = \sum_{n \ge 0} c_D(\lambda, n) u^n.$$
For each integer $N \ge 0$, let $H_N^{\mathrm{NS}}(g) = [u^{2N+1}] Z_{\mathrm{NS}}^+(u, g)$ (equivalently $[u^{2N+1}] \tfrac{1}{2}(Z_{\mathrm{NS}}^+(u, g) - Z_{\mathrm{NS}}^+(-u, g))$), and let $m_D^{\mathrm{NS}}(\lambda, N) = c_D(\lambda, 2N + 1)$ be the coefficient of $\chi_\lambda^{\mathrm{SO}(2r+1)}$ in $H_N^{\mathrm{NS}}$.

**Massless ($N = 0$) vs. Massive Levels ($N \ge 1$).** The massive levels are the integers $N \ge 1$, on which $H_N^{\mathrm{NS}}(g)$ is the character of a genuine $\mathrm{SO}(2r + 1)$ representation ($m_D^{\mathrm{NS}}(\lambda, N) \in \mathbb{Z}_{\ge 0}$ for all $\lambda$ and all $N \ge 1$). At the formal massless level $N = 0$, $H_0^{\mathrm{NS}}(g) = [u^1] Z_{\mathrm{NS}}^+(u, g) = \chi_{(1)}^{\mathrm{SO}(2r+1)}(g) - \chi_{()}^{\mathrm{SO}(2r+1)}(g)$ is a virtual $\mathrm{SO}(2r + 1)$ character: $m_D^{\mathrm{NS}}((), 0) = -1$ (a formal negative coefficient for the NS scalar, excluded from positive appearances), $m_D^{\mathrm{NS}}((1), 0) = 1$, and $m_D^{\mathrm{NS}}(\lambda, 0) = 0$ for all $\lambda \notin \{(), (1)\}$.

Define the first level of appearance (threshold level) and gap set:
$$N_0^{\mathrm{NS}}(\lambda) = \min\{N \ge 0 : m_D^{\mathrm{NS}}(\lambda, N) > 0\}, \qquad G_D^{\mathrm{NS}}(\lambda) = \{N - N_0^{\mathrm{NS}}(\lambda) : N \ge N_0^{\mathrm{NS}}(\lambda),\; m_D^{\mathrm{NS}}(\lambda, N) = 0\}.$$
Notice that the strict inequality $m_D^{\mathrm{NS}}(\lambda, N) > 0$ automatically excludes the formal $N = 0$ coefficient $-1$ of the scalar $()$, so $N_0^{\mathrm{NS}}(\lambda) \ge 1$ lies in the massive levels for every $\lambda \ne (1)$, while the vector $\lambda = (1)$ first appears at $N_0^{\mathrm{NS}}((1)) = 0$ with $m_D^{\mathrm{NS}}((1), 0) = 1$, vanishes at $N = 1$, and is positive for every $N \ge 2$. (If one restricts strictly to massive levels $N \ge 1$, then $\lambda = (1)$ first appears at $N = 2$ and has no massive-level gap, while $N_0^{\mathrm{NS}}(\lambda)$ and $G_D^{\mathrm{NS}}(\lambda)$ are unchanged for every $\lambda \ne (1)$.)

**Definition of "gap $1$" (single gap immediately after first appearance).** A weight $\lambda$ has *gap $1$* (equivalently $G_D^{\mathrm{NS}}(\lambda) = \{1\}$) if, writing $N_0 = N_0^{\mathrm{NS}}(\lambda)$ for its first level of appearance, its multiplicity satisfies:
$$m_D^{\mathrm{NS}}(\lambda, N_0) > 0, \qquad m_D^{\mathrm{NS}}(\lambda, N_0 + 1) = 0, \qquad \text{and} \qquad m_D^{\mathrm{NS}}(\lambda, N) > 0 \quad \text{for every } N \ge N_0 + 2.$$
A weight $\lambda$ has *no gap* (equivalently $G_D^{\mathrm{NS}}(\lambda) = \emptyset$) if $m_D^{\mathrm{NS}}(\lambda, N) > 0$ for every $N \ge N_0$.

### GSO-Projected Ramond (R) Sector

For $\tilde{g} \in \mathrm{Spin}(2r + 1)$ with projection $g = \pi(\tilde{g}) \in \mathrm{SO}(2r + 1)$ and torus angles $(\theta_1, \dots, \theta_r)$ representing $\tilde{g}$, let $\Delta(\tilde{g}) = \prod_{a=1}^r (e^{i\theta_a/2} + e^{-i\theta_a/2})$ be the fundamental $\mathrm{Spin}(2r+1)$ spinor character (highest weight $(\tfrac{1}{2}, \dots, \tfrac{1}{2})$). Define the formal generating series with explicit GSO prefactor $\tfrac{1}{2}$:
$$Z_{\mathrm{R}}^+(q, \tilde{g}) = \frac{1}{2} \Delta(\tilde{g}) \prod_{m \ge 1} \frac{1 - q^m}{1 + q^m} \cdot \frac{\det(1 + q^m g)}{\det(1 - q^m g)}.$$
Restricting to **massive levels $N \ge 1$** (excluding the formal $q^0$ term $\tfrac{1}{2}\Delta(\tilde{g})$), let $H_N^{\mathrm{R}}(\tilde{g}) = [q^N] Z_{\mathrm{R}}^+(q, \tilde{g})$, and let $m_D^{\mathrm{R}}(\lambda, N)$ be the multiplicity in $H_N^{\mathrm{R}}$ of the irreducible $\mathrm{Spin}(2r + 1)$ representation of highest weight $\lambda + (\tfrac{1}{2}, \dots, \tfrac{1}{2})$ (the $\mathrm{SO}(2r+1)$ dominant weight $\lambda$ plus the spinor weight $(\tfrac{1}{2}, \dots, \tfrac{1}{2})$; in particular $\lambda = ()$ labels the basic spinor representation of highest weight $(\tfrac{1}{2}, \dots, \tfrac{1}{2})$). Define the threshold massive level and gap set:
$$N_0^{\mathrm{R}}(\lambda) = \min\{N \ge 1 : m_D^{\mathrm{R}}(\lambda, N) > 0\}, \qquad G_D^{\mathrm{R}}(\lambda) = \{N - N_0^{\mathrm{R}}(\lambda) : N \ge N_0^{\mathrm{R}}(\lambda),\; m_D^{\mathrm{R}}(\lambda, N) = 0\}.$$

### Notation for the Exact NS Factorization

Given $r \ge 1$ and $\lambda = (\lambda_1 \ge \dots \ge \lambda_r \ge 0)$, define the strictly decreasing odd positive integers
$$L_a = 2(\lambda_a + r - a) + 1 \qquad (a = 1, \dots, r).$$
Set $\mathcal{L}^* = \{L_1, \dots, L_r\}$ if $\lambda \ne ()$, and $\mathcal{L}^* = \{L_1, \dots, L_{r-1}\} = \{3, 5, \dots, 2r - 1\}$ if $\lambda = ()$ (empty when $r = 1$). Define:
- the leading exponent
  $$E(r, \lambda) = \sum_{(a, j) \in \lambda} \begin{cases} 2j - 1 & \text{if } a \ge j, \\ 2a & \text{if } a < j, \end{cases}$$
  where $(a, j) \in \lambda$ runs over all cells of the Young diagram of $\lambda$ ($1 \le a \le \ell(\lambda)$, $1 \le j \le \lambda_a$), with $E(r, ()) = 0$;
- for each integer $m \ge 1$ (with odd $M = 2m - 1$),
  $$\alpha_m(r, \lambda) = \sum_{a=1}^r \big(2 - N_a(M)\big), \qquad N_a(M) = \begin{cases} 2 & \text{if } L_a + M \le 2r, \\ 1 & \text{if } L_a + M > 2r \text{ and } |L_a - M| \le 2r, \\ 0 & \text{if } |L_a - M| > 2r, \end{cases}$$
  and $\tilde{\alpha}_m(r, \lambda) = \alpha_m(r, \lambda) - \mathbf{1}_{2m - 1 \in \mathcal{L}^*}$;
- for each integer $k \ge 1$,
  $$\beta_k(r, \lambda) = 2r - C(r, k) - D_-(L, k) - D_+(L, k), \qquad \tilde{\beta}_k(r, \lambda) = \beta_k(r, \lambda) - \mathbf{1}_{k \in \mathcal{L}^*},$$
  where
  $$C(r, k) = \begin{cases} r + 1 - \lfloor k/2 \rfloor & 1 \le k \le r, \\ r - \lfloor k/2 \rfloor & r + 1 \le k \le 2r - 1, \\ 0 & k \ge 2r, \end{cases}$$
  $$D_-(L, k) = \#\{1 \le a < b \le r : L_a - L_b = 2k\}, \qquad D_+(L, k) = \#\{1 \le a < b \le r : L_a + L_b = 2k\}.$$

---

## Main Theorems

### Theorem 1 (Exact Infinite-Product Factorization of NS Multiplicities)

For every even $D = 2r + 2 \ge 4$ ($r \ge 1$) and every dominant weight $\lambda = (\lambda_1 \ge \dots \ge \lambda_r \ge 0)$ of $\mathrm{SO}(2r + 1)$, all exponents $\tilde{\alpha}_m(r, \lambda)$ ($m \ge 1$) and $\tilde{\beta}_k(r, \lambda)$ ($k \ge 1$) are nonnegative integers, and as formal power series in $u$:

1. If $\lambda \ne ()$, then
   $$M_D^{\mathrm{NS}}(\lambda; u) = u^{E(r, \lambda)} \frac{\prod_{m \ge 1} (1 + u^{2m - 1})^{\tilde{\alpha}_m(r, \lambda)}}{\prod_{k \ge 1} (1 - u^{2k})^{\tilde{\beta}_k(r, \lambda)}}.$$
   Moreover, $\tilde{\beta}_1(r, \lambda) = d(\lambda) - 1$ and $\tilde{\beta}_2(r, \lambda) \ge 1$.

2. If $\lambda = ()$, then
   $$M_D^{\mathrm{NS}}((); u) = (1 - u) \frac{\prod_{m \ge 2} (1 + u^{2m - 1})^{\tilde{\alpha}_m(r, ())}}{\prod_{k \ge 2} (1 - u^{2k})^{\tilde{\beta}_k(r, ())}},$$
   with explicit closed-form exponents
   $$\tilde{\alpha}_m(r, ()) = \begin{cases} 0 & m = 1, \\ m - 2 & 2 \le m \le r, \\ \min(2r, m - 1) & m \ge r + 1, \end{cases} \qquad \tilde{\beta}_k(r, ()) = \begin{cases} 0 & k = 1, \\ 2\lfloor k/2 \rfloor - 1 & 2 \le k \le r, \\ 2\lfloor k/2 \rfloor & r + 1 \le k \le 2r - 1, \\ 2r & k \ge 2r, \end{cases}$$
   satisfying the interlacing inequalities $\tilde{\alpha}_k(r, ()) \le \tilde{\beta}_k(r, ()) \le \tilde{\alpha}_{k+1}(r, ())$ for all $k \ge 2$.

In particular, $c_D(\lambda, n) \ge 0$ for every $\lambda$ and every $n \ge 2$ (and every $n \ge 0$ when $\lambda \ne ()$), so $H_N^{\mathrm{NS}}$ is the character of a genuine $\mathrm{SO}(2r + 1)$ representation for every massive level $N \ge 1$ and every even $D \ge 4$.

### Theorem 2 (Single-Row and Odd-Column Single-Gap Law in the NS Sector)

For every even $D = 2r + 2 \ge 4$ ($r \ge 1$) and every dominant weight $\lambda$ of $\mathrm{SO}(2r + 1)$:

1. $N_0^{\mathrm{NS}}(\lambda) < \infty$, and every nonempty gap set $G_D^{\mathrm{NS}}(\lambda)$ is strictly $\{1\}$ (gap $1$).
2. Exhaustive case-by-case classification of $G_D^{\mathrm{NS}}(\lambda)$:
   - **Scalar $\lambda = ()$:** $G_D^{\mathrm{NS}}(()) = \{1\}$ if $r \notin \{2, 4\}$ (i.e., $D \in \{4, 8, 12, 14\}$ or $D \ge 16$), and $G_D^{\mathrm{NS}}(()) = \emptyset$ if $r \in \{2, 4\}$ (i.e., $D \in \{6, 10\}$). Specifically, the first appearance is at massive level $N_0^{\mathrm{NS}}(()) = 1$ for $r = 1$, $N_0^{\mathrm{NS}}(()) = 2$ for $r = 2$, and $N_0^{\mathrm{NS}}(()) = 3$ for all $r \ge 3$.
   - **Rectangles $\lambda = (k^h)$ ($k \ge 1$, $1 \le h \le r$):**
     - *Single rows ($h = 1$, $k \ge 1$):* if $r \ge 2$ ($D \ge 6$), then $G_D^{\mathrm{NS}}((k)) = \{1\}$ for every $k \ge 1$; if $r = 1$ ($D = 4$), then $G_4^{\mathrm{NS}}((1)) = \{1\}$ and $G_4^{\mathrm{NS}}((k)) = \emptyset$ for every $k \ge 2$.
     - *Single columns of height $\ge 2$ ($k = 1$, $2 \le h \le r$):* $G_D^{\mathrm{NS}}((1^h)) = \{1\}$ if $h$ is odd ($3 \le h \le r$), and $G_D^{\mathrm{NS}}((1^h)) = \emptyset$ if $h$ is even ($2 \le h \le r$).
     - *Multi-row, multi-column rectangles ($k \ge 2$, $2 \le h \le r$):* $G_D^{\mathrm{NS}}((k^h)) = \emptyset$.
   - **Non-rectangular weights ($d(\lambda) \ge 2$):** $G_D^{\mathrm{NS}}(\lambda) = \emptyset$.
3. Furthermore:
   - for every non-rectangular weight ($d(\lambda) \ge 2$), $m_D^{\mathrm{NS}}(\lambda, N + 1) \ge m_D^{\mathrm{NS}}(\lambda, N)$ for all $N \ge 0$;
   - for every non-scalar weight ($\lambda \ne ()$), $m_D^{\mathrm{NS}}(\lambda, N + 2) \ge m_D^{\mathrm{NS}}(\lambda, N)$ for all $N \ge 0$.

### Theorem 3 (Monotonicity and Absence of Gaps in the Ramond Sector)

For every even $D = 2r + 2 \ge 4$ ($r \ge 1$) and every dominant weight $\lambda = (\lambda_1 \ge \dots \ge \lambda_r \ge 0)$ of $\mathrm{SO}(2r + 1)$ (including the basic spinor $\lambda = ()$ of highest weight $(\tfrac{1}{2}, \dots, \tfrac{1}{2})$):

1. $m_D^{\mathrm{R}}(\lambda, N) \in \mathbb{Z}_{\ge 0}$ for all massive levels $N \ge 1$, and $N_0^{\mathrm{R}}(\lambda) < \infty$ (with $N_0^{\mathrm{R}}(()) = 2$).
2. The multiplicity sequence is weakly increasing across all massive levels $N \ge 1$:
   $$m_D^{\mathrm{R}}(\lambda, N + 1) \ge m_D^{\mathrm{R}}(\lambda, N) \qquad (\forall\, N \ge 1).$$
3. Consequently, $G_D^{\mathrm{R}}(\lambda) = \emptyset$ for every even $D = 2r + 2 \ge 4$ and every dominant weight $\lambda$.

### Corollary 1 (Critical $D = 10$ Open Superstring Spectrum)

Specializing Theorems 1–3 to the critical superstring dimension $D = 10$ ($r = 4$, massive little group $\mathrm{SO}(9)$ and $\mathrm{Spin}(9)$):

1. In the GSO-projected NS sector, every nonempty gap set $G_{10}^{\mathrm{NS}}(\lambda)$ is strictly $\{1\}$, and $G_{10}^{\mathrm{NS}}(\lambda) = \{1\}$ if and only if $\lambda = (k)$ is a single row ($k \ge 1$) or $\lambda = (1, 1, 1)$ is the 3-form (which first appears at $N_0 = 1$, vanishes at $N = 2$, and is positive for every $N \ge 3$). In particular, the scalar $()$ (first appearing at $N_0 = 3$ with $m_{10}^{\mathrm{NS}}((), 3) = m_{10}^{\mathrm{NS}}((), 4) = 1$), the even columns $(1^2)$ and $(1^4)$, all multi-row multi-column rectangles $(k^h)$ ($2 \le h \le 4, k \ge 2$), and all non-rectangular weights have empty gap set.
2. In the GSO-projected Ramond sector, for every dominant weight $\lambda$ of $\mathrm{SO}(9)$ (including the basic $\mathrm{Spin}(9)$ spinor $\lambda = ()$), the multiplicity $m_{10}^{\mathrm{R}}(\lambda, N)$ is weakly increasing for all massive levels $N \ge 1$, and $G_{10}^{\mathrm{R}}(\lambda) = \emptyset$.
