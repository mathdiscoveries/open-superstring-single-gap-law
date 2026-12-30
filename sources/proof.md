# Complete Proof of Theorems 1, 2, and 3 and Corollary 1

> This package omits the external script described here.

We prove Theorems 1, 2, and 3 unconditionally for every even integer $D = 2r + 2 \ge 4$ ($r \ge 1$) and every dominant weight $\lambda = (\lambda_1 \ge \dots \ge \lambda_r \ge 0)$ of $\mathrm{SO}(2r + 1)$, and then record the $D = 10$ ($r = 4$) specialization as Corollary 1. As noted in `target.md`, for $D \ne 10$ these theorems concern the formal light-cone character family $Z_{\mathrm{NS}}^+(u, g)$ and $Z_{\mathrm{R}}^+(q, \tilde{g})$ organized under $\mathrm{SO}(D - 1)$ and $\mathrm{Spin}(D - 1)$, and do not assert a consistent interacting superstring theory in non-critical dimensions.

Section 1 proves Theorem 1 via a $q$-difference equation and a Cauchy determinant reduction of the $B_r$ Weyl numerator. Section 2 derives the complete NS gap classification (Theorem 2) from the exact exponents of Theorem 1 together with a standalone lemma (Lemma 2.1) treating the NS scalar representation for all $r \ge 1$ via a colored-partition injection and explicit tail witnesses. Section 3 proves Theorem 3 (Ramond weak monotonicity and absence of gaps across all massive levels $N \ge 1$ for every $\lambda$, explicitly including the basic spinor $\lambda = ()$) via the $B_r/C_r$ spinor-character identity and an $\mathrm{Sp}(2r)$-equivariant derivation on the Ramond Fock superalgebra that is injective in positive degree $N \ge 1$ (on the positive-degree ideal, with kernel $\mathbb{C}$ in degree $0$). Section 4 deduces Corollary 1.

---

## 1. Proof of Theorem 1 (Exact Infinite-Product Factorization of $M_D^{\mathrm{NS}}(\lambda; u)$)

### Step 1.1: Factoring $Z_{\mathrm{NS}}^+(u, g)$ and the $B_r$ Weyl-Numerator Determinant

Let $g \in \mathrm{SO}(2r + 1)$ have eigenvalues $1, x_1, x_1^{-1}, \dots, x_r, x_r^{-1}$ where $x_a = e^{i\theta_a}$. For every $m \ge 1$,
$$\det(1 - u^{2m} g) = (1 - u^{2m}) \prod_{a=1}^r (1 - u^{2m} x_a)(1 - u^{2m} x_a^{-1}),$$
$$\det(1 + u^{2m-1} g) = (1 + u^{2m-1}) \prod_{a=1}^r (1 + u^{2m-1} x_a)(1 + u^{2m-1} x_a^{-1}).$$
Canceling the eigenvalue-$1$ factors $(1 - u^{2m})$ and $(1 + u^{2m-1})$ yields the complete variable separation
$$Z_{\mathrm{NS}}^+(u, g) = \prod_{a=1}^r F_{\mathrm{NS}}(u, x_a), \qquad F_{\mathrm{NS}}(u, x) := \prod_{m \ge 1} \frac{(1 + u^{2m-1} x)(1 + u^{2m-1} x^{-1})}{(1 - u^{2m} x)(1 - u^{2m} x^{-1})}.$$
Fix $u \in \mathbb{C}$ with $0 < |u| < 1$. The infinite product $F_{\mathrm{NS}}(u, x)$ converges absolutely and uniformly on compact subsets of the annulus $|u|^2 < |x| < |u|^{-2}$ (since its poles lie at $x = u^{\pm 2m}$, $m \ge 1$), so it admits a unique Laurent expansion
$$F_{\mathrm{NS}}(u, x) = \sum_{k \in \mathbb{Z}} f_k(u) x^k \qquad (|u|^2 < |x| < |u|^{-2}),$$
whose coefficients $f_k(u) \in \mathbb{Z}[[u]]$ (converging on $|u| < 1$) satisfy $f_{-k}(u) = f_k(u)$ by the $x \leftrightarrow x^{-1}$ symmetry of $F_{\mathrm{NS}}(u, x)$.

In Cartan type $B_r$, let $d_b := r - b + \tfrac{1}{2}$ and $l_b := \lambda_b + r - b + \tfrac{1}{2}$ ($b = 1, \dots, r$). The Weyl denominator and character formula are
$$\Delta_{B_r}(x) = \det_{1 \le a, b \le r} \big(x_a^{d_b} - x_a^{-d_b}\big), \qquad \chi_\lambda^{\mathrm{SO}(2r+1)}(x) \cdot \Delta_{B_r}(x) = \det_{1 \le a, b \le r} \big(x_a^{l_b} - x_a^{-l_b}\big).$$
Because $l_1 > l_2 > \dots > l_r > 0$, the monomial $x_1^{l_1} x_2^{l_2} \cdots x_r^{l_r}$ occurs in $\chi_\mu^{\mathrm{SO}(2r+1)}(x)\Delta_{B_r}(x)$ if and only if $\mu = \lambda$, and then with coefficient $+1$. Multiplying $Z_{\mathrm{NS}}^+(u, g)$ by $\Delta_{B_r}(x)$ and pulling the $a$-th factor $F_{\mathrm{NS}}(u, x_a)$ into row $a$ of the determinant gives
$$Z_{\mathrm{NS}}^+(u, g)\,\Delta_{B_r}(x) = \det_{1 \le a, b \le r} \Big( F_{\mathrm{NS}}(u, x_a)\big(x_a^{d_b} - x_a^{-d_b}\big) \Big).$$
Extracting the coefficient of $x_1^{l_1} \cdots x_r^{l_r}$ row by row yields the exact $r \times r$ determinant representation
$$M_D^{\mathrm{NS}}(\lambda; u) = \det_{1 \le a, b \le r} \big( f_{l_a - d_b}(u) - f_{l_a + d_b}(u) \big), \tag{1}$$
where $l_a - d_b = \lambda_a - a + b \in \mathbb{Z}$ and $l_a + d_b = \lambda_a + 2r + 1 - a - b \in \mathbb{Z}_{> 0}$.

### Step 1.2: Exact Closed Form for $f_k(u)$ via the $q$-Difference Equation

Let $0 < |u| < 1$. Consider the open annulus $\mathcal{A} = \{x \in \mathbb{C} : 1 < |x| < |u|^{-2}\}$, which is nonempty because $|u| < 1$. For $x \in \mathcal{A}$ we have both $|u|^2 < |x| < |u|^{-2}$ and $|u|^2 < |u^2 x| < 1 < |u|^{-2}$, so both $F_{\mathrm{NS}}(u, x) = \sum_{k \in \mathbb{Z}} f_k(u) x^k$ and $F_{\mathrm{NS}}(u, u^2 x) = \sum_{k \in \mathbb{Z}} u^{2k} f_k(u) x^k$ converge absolutely and define holomorphic functions on $\mathcal{A}$. On $\mathcal{A}$, the factor $1 + u^{2m-1} x$ vanishes only at $m = 1$, $x = -u^{-1}$, and no other factor in the numerator or denominator of $F_{\mathrm{NS}}(u, x)$ vanishes on $\mathcal{A}$; hence $F_{\mathrm{NS}}(u, x) \ne 0$ and $1 + ux \ne 0$ for all $x \in \mathcal{A} \setminus \{-u^{-1}\}$. Comparing the infinite products directly on $\mathcal{A} \setminus \{-u^{-1}\}$ gives:
$$\frac{F_{\mathrm{NS}}(u, u^2 x)}{F_{\mathrm{NS}}(u, x)} = \frac{(1 + u^{-1} x^{-1})(1 - u^2 x)}{(1 + u x)(1 - x^{-1})} = \frac{u^{-1} x^{-1}(1 + u x)(1 - u^2 x)}{(1 + u x)(-x^{-1})(1 - x)} = -u^{-1} \frac{1 - u^2 x}{1 - x}.$$
Multiplying both sides by $(1 - x) F_{\mathrm{NS}}(u, x)$ yields $(1 - x) F_{\mathrm{NS}}(u, u^2 x) = -u^{-1} (1 - u^2 x) F_{\mathrm{NS}}(u, x)$ on $\mathcal{A} \setminus \{-u^{-1}\}$. Because both sides are holomorphic on $\mathcal{A}$ (and indeed both vanish at $x = -u^{-1}$), continuity across the isolated point $x = -u^{-1}$ extends this equality to all of $\mathcal{A}$, giving an identity of convergent Laurent series on $\mathcal{A}$:
$$(1 - x) \sum_{k \in \mathbb{Z}} u^{2k} f_k(u) x^k = -u^{-1} (1 - u^2 x) \sum_{k \in \mathbb{Z}} f_k(u) x^k.$$
Equating coefficients of $x^k$ for each $k \in \mathbb{Z}$ gives $u^{2k} f_k(u) - u^{2k-2} f_{k-1}(u) = -u^{-1} f_k(u) + u f_{k-1}(u)$, and multiplying by $u$ yields
$$(1 + u^{2k+1}) f_k(u) = (u^2 + u^{2k-1}) f_{k-1}(u) \qquad (\forall\, k \in \mathbb{Z}). \tag{2}$$

We claim that for every $k \in \mathbb{Z}$,
$$f_k(u) = \frac{u^{2k-1}(1 + u)^2}{(1 + u^{2k-1})(1 + u^{2k+1})} f_0(u). \tag{3}$$
Indeed, at $k = 0$ the right-hand side equals $\frac{u^{-1}(1+u)^2}{(1+u^{-1})(1+u)} f_0(u) = f_0(u)$. For any $k \in \mathbb{Z}$, multiplying the right-hand side at $k - 1$ by $\frac{u^2 + u^{2k-1}}{1 + u^{2k+1}} = \frac{u^2(1 + u^{2k-3})}{1 + u^{2k+1}}$ produces
$$\frac{u^2(1 + u^{2k-3})}{1 + u^{2k+1}} \cdot \frac{u^{2k-3}(1 + u)^2}{(1 + u^{2k-3})(1 + u^{2k-1})} f_0(u) = \frac{u^{2k-1}(1 + u)^2}{(1 + u^{2k-1})(1 + u^{2k+1})} f_0(u),$$
so (3) satisfies (2) for all $k \in \mathbb{Z}$ and agrees at $k = 0$; since $1 + u^{2k+1} \ne 0$ and $u^2 + u^{2k-1} \ne 0$ for $0 < |u| < 1$, this determines $f_k(u)$ uniquely for all $k \in \mathbb{Z}$.

Using the partial-fraction identity
$$\frac{1}{1 + u^{2k-1}} - \frac{1}{1 + u^{2k+1}} = \frac{u^{2k-1}(u^2 - 1)}{(1 + u^{2k-1})(1 + u^{2k+1})} = -\frac{(1 - u)(1 + u) u^{2k-1}}{(1 + u^{2k-1})(1 + u^{2k+1})},$$
equation (3) rewrites as
$$f_k(u) = -\frac{1 + u}{1 - u} f_0(u) \left(\frac{1}{1 + u^{2k-1}} - \frac{1}{1 + u^{2k+1}}\right) \qquad (\forall\, k \in \mathbb{Z}).$$
Since $x = 1$ lies in the convergence annulus $|u|^2 < |x| < |u|^{-2}$, summing over $k = -K, \dots, K$ and letting $K \to \infty$ telescopes:
$$F_{\mathrm{NS}}(u, 1) = \lim_{K \to \infty} \sum_{k=-K}^{K} f_k(u) = -\frac{1 + u}{1 - u} f_0(u) \lim_{K \to \infty} \left(\frac{1}{1 + u^{-2K-1}} - \frac{1}{1 + u^{2K+1}}\right) = \frac{1 + u}{1 - u} f_0(u),$$
because $0 < |u| < 1$ implies $(1 + u^{-2K-1})^{-1} \to 0$ and $(1 + u^{2K+1})^{-1} \to 1$. Hence
$$f_0(u) = \frac{1 - u}{1 + u} F_{\mathrm{NS}}(u, 1), \qquad C_0(u) := F_{\mathrm{NS}}(u, 1) = \prod_{m \ge 1} \frac{(1 + u^{2m-1})^2}{(1 - u^{2m})^2},$$
and therefore, setting $h(n) := (1 + u^n)^{-1}$ for $n \in \mathbb{Z}$,
$$f_k(u) = -C_0(u)\,\big(h(2k - 1) - h(2k + 1)\big) \qquad (\forall\, k \in \mathbb{Z}). \tag{4}$$

For Step 1.2, the companion external script independently computes $f_k(u)$ up to $u^{24}$ for every integer $k$ with $|k| \le 14$ in four ways—direct Laurent expansion of $F_{\mathrm{NS}}(u, x)$, the $f_0$ normalization together with recurrence (2), direct series evaluation of the closed form (3), and direct evaluation of the $h$-difference formula (4) using $h(n) = (1 + u^n)^{-1}$ (with $h(-p) = u^p / (1 + u^p)$ for $p > 0$)—and verifies that all four agree identically.

### Step 1.3: Column Telescoping and Cauchy Determinant Evaluation

Substitute (4) into (1) for $0 < |u| < 1$. Let $L_a := 2l_a = 2(\lambda_a + r - a) + 1$ ($a = 1, \dots, r$), so $L_1 > L_2 > \dots > L_r \ge 1$ are odd integers. Reverse the column order via $c := r + 1 - b \in \{1, \dots, r\}$, which multiplies the determinant by $(-1)^{r(r-1)/2}$ and satisfies $2d_b = 2c - 1$. Pulling out $(-C_0(u))^r$ gives
$$M_D^{\mathrm{NS}}(\lambda; u) = (-1)^{r(r-1)/2} (-C_0(u))^r \det_{1 \le a, c \le r} \Big( \big[h(L_a - 2c) - h(L_a - 2c + 2)\big] - \big[h(L_a + 2c - 2) - h(L_a + 2c)\big] \Big).$$
Replace each column $c \in \{1, \dots, r\}$ by the cumulative sum $\sum_{j=1}^c \mathrm{Col}_j$ (a unitriangular column operation, leaving the determinant unchanged). The sum telescopes cleanly:
$$\sum_{j=1}^c \Big(\big[h(L_a - 2j) - h(L_a - 2j + 2)\big] + \big[h(L_a + 2j) - h(L_a + 2j - 2)\big]\Big) = h(L_a - 2c) + h(L_a + 2c) - 2h(L_a).$$
Setting $Y_a := u^{L_a}$ and $q := u^2$, direct algebra gives the rational identity
$$\frac{1}{1 + Y_a q^{-c}} + \frac{1}{1 + Y_a q^c} - \frac{2}{1 + Y_a} = \frac{Y_a(1 - Y_a)(2 - q^c - q^{-c})}{(1 + Y_a)(1 + Y_a q^{-c})(1 + Y_a q^c)} = -\frac{(1 - q^c)^2}{q^c} \cdot \frac{1 - Y_a}{1 + Y_a} \cdot \frac{1}{X_a + Z_c},$$
where $X_a := Y_a + Y_a^{-1} = u^{L_a} + u^{-L_a}$ and $Z_c := q^c + q^{-c} = u^{2c} + u^{-2c}$, using $(1 + Y_a q^{-c})(1 + Y_a q^c) = Y_a(X_a + Z_c)$.

Pulling $-\frac{(1 - q^c)^2}{q^c}$ out of column $c$ and $\frac{1 - Y_a}{1 + Y_a}$ out of row $a$ cancels $(-1)^r$ against $(-C_0(u))^r$ and reduces the remaining determinant to the classical Cauchy determinant:
$$\det_{1 \le a, c \le r}\left(\frac{1}{X_a + Z_c}\right) = \frac{\prod_{1 \le a < b \le r} (X_a - X_b) \prod_{1 \le c < d \le r} (Z_c - Z_d)}{\prod_{a=1}^r \prod_{c=1}^r (X_a + Z_c)}.$$
Now factor every term in powers of $u$. Because $L_a > L_b > 0$ for $a < b$, $2d > 2c > 0$ for $c < d$, and $L_a \ne 2c$ (odd vs. even):
- $X_a - X_b = u^{-L_a}(1 - u^{L_a - L_b})(1 - u^{L_a + L_b})$;
- $Z_c - Z_d = -u^{-2d}(1 - u^{2d - 2c})(1 - u^{2d + 2c})$ (the product of the $r(r-1)/2$ minus signs cancels the column-reversal sign $(-1)^{r(r-1)/2}$);
- $X_a + Z_c = u^{-\max(L_a, 2c)}(1 + u^{L_a + 2c})(1 + u^{|L_a - 2c|})$ (which is nonzero throughout $0 < |u| < 1$).

Collecting all factors yields the raw infinite product
$$M_D^{\mathrm{NS}}(\lambda; u) = u^{\widetilde{E}(r, \lambda)} \left(\prod_{a=1}^r (1 - u^{L_a})\right) \frac{\prod_{m \ge 1} (1 + u^{2m-1})^{\alpha_m(r, \lambda)}}{\prod_{k \ge 1} (1 - u^{2k})^{\beta_k(r, \lambda)}}, \tag{5}$$
where:
1. The leading $u$-exponent is
   $$\widetilde{E}(r, \lambda) = \sum_{a=1}^r \sum_{c=1}^r \max(L_a, 2c) - \sum_{c=1}^r 2c - \sum_{a=1}^r (r - a) L_a - \sum_{d=1}^r 2d(d - 1). \tag{6}$$
2. For each odd $M = 2m - 1 \ge 1$, the net exponent of $(1 + u^M)$ is
   $$\alpha_m(r, \lambda) = 2r - \sum_{a=1}^r \left(\mathbf{1}_{L_a = M} + \sum_{c=1}^r \mathbf{1}_{L_a + 2c = M} + \sum_{c=1}^r \mathbf{1}_{|L_a - 2c| = M}\right).$$
   For fixed $a$, the $2r + 1$ odd numbers $S_a := \{L_a + 2c : -r \le c \le r\} = [L_a - 2r, L_a + 2r] \cap (2\mathbb{Z} + 1)$ are consecutive odd integers, and the inner sum is $N_a(M) = \mathbf{1}_{M \in S_a} + \mathbf{1}_{-M \in S_a}$. Since $L_a \ge 1$ and $M \ge 1$, we have $-M \in S_a \iff L_a - 2r \le -M \iff L_a + M \le 2r$, in which case $M \in S_a$ holds automatically (since $-M < M < 2r < L_a + 2r$). Thus $N_a(M) = 2$ if $L_a + M \le 2r$, $N_a(M) = 1$ if $L_a + M > 2r$ and $|L_a - M| \le 2r$, and $N_a(M) = 0$ if $|L_a - M| > 2r$. Hence $\alpha_m(r, \lambda) = \sum_{a=1}^r (2 - N_a(M))$, matching the definition in `target.md`.
3. For each $k \ge 1$, the net exponent of $(1 - u^{2k})^{-1}$ is $\beta_k(r, \lambda) = 2r - C(r, k) - D_-(L, k) - D_+(L, k)$, where $C(r, k)$ is the exponent of $(1 - u^{2k})$ in $\prod_{c=1}^r (1 - u^{2c})^2 \prod_{1 \le c < d \le r} (1 - u^{2d-2c})(1 - u^{2d+2c})$. Explicitly:
   - $\prod_{c=1}^r (1 - u^{2c})^2$ contributes $2\cdot \mathbf{1}_{1 \le k \le r}$;
   - $d - c = k$ ($1 \le c < d \le r$) contributes $\max(0, r - k)$;
   - $c + d = k$ ($1 \le c < d \le r$) counts integers $c$ with $\max(1, k - r) \le c \le \lfloor (k - 1)/2 \rfloor$, which equals $\lfloor (k - 1)/2 \rfloor$ for $1 \le k \le r + 1$, equals $\lfloor (k - 1)/2 \rfloor - (k - r) + 1 = r - \lfloor k/2 \rfloor$ for $r + 1 \le k \le 2r - 1$, and equals $0$ for $k \ge 2r$.
   Using $k - \lfloor (k - 1)/2 \rfloor = \lfloor k/2 \rfloor + 1$, summing for $1 \le k \le r$ yields $2 + r - k + \lfloor (k - 1)/2 \rfloor = r + 1 - \lfloor k/2 \rfloor$. Thus $C(r, k)$ matches the formula in `target.md`.

Because both sides of (5) are holomorphic on the open unit disk $|u| < 1$ (once $\widetilde{E}(r, \lambda) \ge 0$ is established in Step 1.4 below) and agree on $0 < |u| < 1$, they have identical Taylor series at $u = 0$, so (5) holds as an identity in $\mathbb{Z}[[u]]$.

### Step 1.4: Evaluation of $\widetilde{E}(r, \lambda) = E(r, \lambda)$

Write $L_a = 2M_a + 1$ with $M_a := \lambda_a + r - a \ge r - a \ge 0$, and define $f(M) := \sum_{c=1}^r \max(2M + 1, 2c)$.
- If $0 \le M \le r$, then $\max(2M + 1, 2c)$ equals $2M + 1$ for $1 \le c \le M$ and $2c$ for $M + 1 \le c \le r$, so
  $$f(M) = M(2M + 1) + r(r + 1) - M(M + 1) = M^2 + r(r + 1).$$
- If $M \ge r$, then $2M + 1 > 2c$ for all $1 \le c \le r$, so $f(M) = r(2M + 1)$.

First, evaluate $\widetilde{E}(r, ())$, where $M_a = r - a \in \{0, 1, \dots, r - 1\}$:
$$\widetilde{E}(r, ()) = \sum_{m=0}^{r-1} \big(m^2 + r(r + 1)\big) - r(r + 1) - \sum_{m=0}^{r-1} m(2m + 1) - \sum_{d=1}^r 2d(d - 1).$$
Substituting $\sum_{m=0}^{r-1} m^2 = \frac{(r-1)r(2r-1)}{6}$, $\sum_{m=0}^{r-1} m = \frac{r(r-1)}{2}$, and $\sum_{d=1}^r 2d(d - 1) = \frac{2(r-1)r(r+1)}{3}$ gives
$$\widetilde{E}(r, ()) = \frac{r(r-1)}{6}\Big[-(2r - 1) - 3 + 6(r + 1) - 4(r + 1)\Big] = \frac{r(r-1)}{6}\big[2(r+1) - 2r - 2\big] = 0.$$

Second, because $\widetilde{E}(r, \lambda)$ is separable across rows $a = 1, \dots, r$, we have $\widetilde{E}(r, \lambda) = \sum_{a=1}^r \big(f(r - a + \lambda_a) - f(r - a) - 2(r - a)\lambda_a\big)$. Writing each row sum telescopically over $j = 1, \dots, \lambda_a$, the increment from cell $(a, j)$ is $\delta(a, j) := f(r - a + j) - f(r - a + j - 1) - 2(r - a)$. Using the first difference
$$f(M + 1) - f(M) = \begin{cases} 2M + 1 & 0 \le M < r, \\ 2r & M \ge r, \end{cases}$$
applied to $M = r - a + j - 1$:
- If $a \ge j$, then $M < r$, so $\delta(a, j) = (2(r - a + j - 1) + 1) - 2(r - a) = 2j - 1$.
- If $a < j$, then $M \ge r$, so $\delta(a, j) = 2r - 2(r - a) = 2a$.

Therefore $\widetilde{E}(r, \lambda) = E(r, \lambda) \ge 0$ for every $r \ge 1$ and every $\lambda$.

### Step 1.5: Positivity of $\tilde{\alpha}_m$ and $\tilde{\beta}_k$, Cancellation of $(1 - u^{L_a})$, and Special Values

**Lemma 1.1 ($\tilde{\alpha}_m \ge 0$).** *For all $r \ge 1$, all $\lambda$, and all $m \ge 1$: $\alpha_m(r, \lambda) \ge 0$, and $\alpha_m(r, \lambda) = 0$ if and only if $\lambda = ()$ and $m = 1$. Consequently, $\tilde{\alpha}_m(r, \lambda) \ge 0$ for all $m \ge 1$.*

*Proof.* Since $2 - N_a(M) \in \{0, 1, 2\}$ for every $a$, we have $\alpha_m(r, \lambda) \ge 0$, with equality if and only if $N_a(M) = 2$ (i.e., $L_a + M \le 2r$) for all $a = 1, \dots, r$. Because $L_1$ is the largest of the $L_a$ and $L_1 = 2r - 1 + 2\lambda_1$, this holds if and only if $2r - 1 + 2\lambda_1 + M \le 2r$, i.e., $2\lambda_1 + M \le 1$. Since $\lambda_1 \ge 0$ and $M = 2m - 1 \ge 1$, the unique solution is $\lambda_1 = 0$ (so $\lambda = ()$) and $M = 1$ ($m = 1$). Because $1 \notin \mathcal{L}^*$ when $\lambda = ()$, we have $\alpha_m(r, \lambda) \ge 1$ whenever $2m - 1 \in \mathcal{L}^*$, so $\tilde{\alpha}_m(r, \lambda) = \alpha_m(r, \lambda) - \mathbf{1}_{2m-1 \in \mathcal{L}^*} \ge 0$. $\square$

**Lemma 1.2 ($\beta_k \ge 0$, $\tilde{\beta}_k \ge 0$, $\tilde{\beta}_1 = d(\lambda) - 1$, and $\tilde{\beta}_2 \ge 1$).** *For all $r \ge 1$ and all $\lambda$:*
1. *$\beta_k(r, \lambda) \ge 0$ for every $k \ge 1$.*
2. *$\beta_k(r, \lambda) \ge 1$ for every $k \in \mathcal{L}^*$; hence $\tilde{\beta}_k(r, \lambda) \ge 0$ for all $k \ge 1$.*
3. *For $\lambda \ne ()$, $\tilde{\beta}_1(r, \lambda) = d(\lambda) - 1$.*
4. *$\tilde{\beta}_2(r, \lambda) = \beta_2(r, \lambda) \ge 1$ for every $\lambda$.*

*Proof.* For any $k \ge 1$, view the pairs $(a, b)$ with $L_a - L_b = 2k$ as directed edges $a \to b$ on $\{1, \dots, r\}$. Since the $L_a$ are strictly decreasing, this directed graph is acyclic and every vertex has in-degree $\le 1$ and out-degree $\le 1$; hence it is a disjoint union of directed paths and has at most $r - 1$ edges, so $D_-(L, k) \le r - 1$, with equality if and only if the graph is a single directed path $1 \to 2 \to \dots \to r$ (forced by $L_1 > \dots > L_r$), i.e., $L_a - L_{a+1} = 2k$ for all $1 \le a \le r - 1$ (equivalently, the reversed sequence $L_r, \dots, L_1$ is an arithmetic progression with common difference $2k$). Likewise, because $L_1 > \dots > L_r \ge 1$ are strictly decreasing positive odd integers, the map $\{a, b\} \mapsto \{L_a, L_b\}$ is a bijection between the index pairs $\{\{a, b\} : 1 \le a < b \le r,\; L_a + L_b = 2k\}$ and the collection of value pairs $\{\{L_a, L_b\} : 1 \le a < b \le r,\; L_a + L_b = 2k\}$, so both have cardinality $D_+(L, k)$. Each value pair $\{L_a, L_b\}$ consists of two distinct positive odd integers summing to $2k$, so its smaller member $L_b$ is a positive odd integer strictly less than $k$ (hence $L_b = 2j - 1$ for a unique integer $j$ with $1 \le j \le \lfloor k/2 \rfloor$, since $2j - 1 < k \iff 2j \le k$) and uniquely determines its complement $L_a = 2k - 2j + 1 > k$. Thus the collection of value pairs is a subset of the family $\{\{2j - 1, 2k - 2j + 1\} : 1 \le j \le \lfloor k/2 \rfloor\}$ (whose $\lfloor k/2 \rfloor$ pairs are pairwise distinct because each has unique minimum $2j - 1 < k$), giving $D_+(L, k) \le \lfloor k/2 \rfloor$. Moreover, for each vertex $a \in \{1, \dots, r\}$, at most one index $b \in \{1, \dots, r\} \setminus \{a\}$ satisfies $L_b = 2k - L_a$, so the corresponding index pairs $\{\{a, b\} : 1 \le a < b \le r,\; L_a + L_b = 2k\}$ form an undirected graph on $\{1, \dots, r\}$ of maximum degree at most $1$—that is, a matching on $\{1, \dots, r\}$—giving $D_+(L, k) \le \lfloor r/2 \rfloor$. Combining both bounds yields $D_+(L, k) \le \min(\lfloor k/2 \rfloor, \lfloor r/2 \rfloor)$.

For part (1):
- If $1 \le k \le 2r - 1$, then $C(r, k) \le r + 1 - \lfloor k/2 \rfloor$, so $C(r, k) + D_-(L, k) + D_+(L, k) \le (r + 1 - \lfloor k/2 \rfloor) + (r - 1) + \lfloor k/2 \rfloor = 2r$.
- If $k \ge 2r$, then $C(r, k) = 0$, so $C(r, k) + D_-(L, k) + D_+(L, k) \le (r - 1) + \lfloor r/2 \rfloor < 2r$.

Thus $\beta_k(r, \lambda) \ge 0$ for all $k \ge 1$.

For parts (2) and (4), suppose $\beta_k(r, \lambda) = 0$ for some $k \ge 2$. The bounds above force $2 \le k \le r$ (since $k \ge 2r$ gives $< 2r$, and $r + 1 \le k \le 2r - 1$ has $C(r, k) = r - \lfloor k/2 \rfloor$, giving sum $\le 2r - 1$), AND simultaneously $D_-(L, k) = r - 1$ and $D_+(L, k) = \lfloor k/2 \rfloor \ge 1$. However, $D_-(L, k) = r - 1$ forces $L_a - L_{a+1} = 2k$ for all $1 \le a \le r - 1$ (in particular $L_{r-1} = L_r + 2k$, since $r \ge k \ge 2$), whence for every $a < b$ we have $L_a + L_b \ge L_{r-1} + L_r = 2L_r + 2k \ge 2 + 2k > 2k$, giving $D_+(L, k) = 0 < \lfloor k/2 \rfloor$, a contradiction. Therefore $\beta_k(r, \lambda) \ge 1$ for **every** $k \ge 2$. In particular, since $2$ is even and every element of $\mathcal{L}^*$ is odd, $\tilde{\beta}_2(r, \lambda) = \beta_2(r, \lambda) \ge 1$, proving (4), and $\beta_k(r, \lambda) \ge 1$ for all $k \in \mathcal{L}^* \setminus \{1\}$.

For $k = 1$ (part (3) and the remaining case $1 \in \mathcal{L}^*$ of part (2)): we have $C(r, 1) = r + 1$, $D_+(L, 1) = 0$ (since $L_a + L_b \ge 4 > 2$), and $L_a - L_b = 2 \iff b = a + 1$ and $\lambda_a = \lambda_{a+1}$. Thus
$$\beta_1(r, \lambda) = 2r - (r + 1) - D_-(L, 1) = \#\{1 \le a \le r - 1 : \lambda_a > \lambda_{a+1}\}.$$
Now assume $\lambda \ne ()$ and let $\ell = \ell(\lambda) \in \{1, \dots, r\}$. Notice $1 \in \mathcal{L}^* \iff L_r = 1 \iff \lambda_r = 0 \iff \ell < r$.
- If $\ell = r$, then $\lambda_1 \ge \dots \ge \lambda_r \ge 1$ has exactly $d(\lambda) - 1$ strict descents and $1 \notin \mathcal{L}^*$, so $\tilde{\beta}_1 = \beta_1 = d(\lambda) - 1$.
- If $\ell < r$, then $(\lambda_1, \dots, \lambda_r)$ has $d(\lambda) - 1$ strict descents among its nonzero entries plus one additional strict descent $\lambda_\ell > \lambda_{\ell+1} = 0$, giving $\beta_1 = d(\lambda) \ge 1$; since $1 \in \mathcal{L}^*$, subtracting $1$ yields $\tilde{\beta}_1 = d(\lambda) - 1 \ge 0$.

This proves (2) and (3). $\square$

**Cancellation of $\prod_{L_a \in \mathcal{L}^*} (1 - u^{L_a})$:** In (5), for every $L_a \in \mathcal{L}^*$, Lemmas 1.1 and 1.2 guarantee $\alpha_{(L_a + 1)/2}(r, \lambda) \ge 1$ and $\beta_{L_a}(r, \lambda) \ge 1$, and the odd integers $L_a$ are pairwise distinct. Multiplying each $(1 - u^{L_a})$ ($L_a \in \mathcal{L}^*$) with one copy of $(1 + u^{L_a})$ in the numerator produces $(1 - u^{2L_a})$, which cancels one copy of $(1 - u^{2L_a})$ in the denominator. This reduces $\alpha_m$ to $\tilde{\alpha}_m \ge 0$ and $\beta_k$ to $\tilde{\beta}_k \ge 0$, establishing Part 1 of Theorem 1 for $\lambda \ne ()$ and leaving only the single factor $(1 - u^{L_r}) = (1 - u)$ for $\lambda = ()$.

### Step 1.6: Exact Scalar Exponents and Interlacing ($\lambda = ()$)

When $\lambda = ()$, we have $L = \{1, 3, \dots, 2r - 1\}$ and $\mathcal{L}^* = \{3, 5, \dots, 2r - 1\}$ (empty for $r = 1$).

1. For odd $M = 2m - 1 \ge 1$:
   - If $m = 1$ ($M = 1$): $L_a + 1 \le 2r$ for all $a$, so $\alpha_1 = \tilde{\alpha}_1 = 0$.
   - If $2 \le m \le r$ ($3 \le M \le 2r - 1$): $L_a + M > 2r \iff L_a \ge 2(r - m + 1) + 1$, which holds for exactly $m - 1$ values of $a$, and all of them have $|L_a - M| < 2r$. Thus $\alpha_m = m - 1$, and since $M \in \mathcal{L}^*$, $\tilde{\alpha}_m = m - 2$.
   - If $m \ge r + 1$ ($M \ge 2r + 1$): $L_a + M > 2r$ for all $a$, while $M - L_a > 2r \iff L_a \le M - 2r - 2 = 2(m - r - 1) - 1$, which holds for $\min(r, m - r - 1)$ values of $a$ (contributing $2$ each), with the remaining $r - \min(r, m - r - 1)$ values contributing $1$ each. Since $M \notin \mathcal{L}^*$, $\tilde{\alpha}_m = \alpha_m = r + \min(r, m - r - 1) = \min(2r, m - 1)$.

2. For $k \ge 1$: $D_-(L, k) = \max(0, r - k)$, and $D_+(L, k)$ counts unordered pairs $\{2j - 1, 2k - 2j + 1\} \subset \{1, 3, \dots, 2r - 1\}$ with $2j - 1 < k$, i.e., $\max(1, k - r + 1) \le j \le \lfloor k/2 \rfloor$:
   - For $1 \le k \le r$: $D_+(L, k) = \lfloor k/2 \rfloor$, so $C + D_- + D_+ = (r + 1 - \lfloor k/2 \rfloor) + (r - k) + \lfloor k/2 \rfloor = 2r + 1 - k$, giving $\beta_k = k - 1$. Subtracting $\mathbf{1}_{k \in \{3, 5, \dots, 2r-1\}}$ gives $\tilde{\beta}_1 = 0$ and $\tilde{\beta}_k = 2\lfloor k/2 \rfloor - 1$ for $2 \le k \le r$.
   - For $r + 1 \le k \le 2r - 1$: $D_- = 0$ and $D_+(L, k) = \lfloor k/2 \rfloor - (k - r) = r - \lceil k/2 \rceil$, so $C + D_- + D_+ = (r - \lfloor k/2 \rfloor) + (r - \lceil k/2 \rceil) = 2r - k$, giving $\beta_k = k$. Subtracting $\mathbf{1}_{k \in \{3, 5, \dots, 2r-1\}} = \mathbf{1}_{k \text{ odd}}$ gives $\tilde{\beta}_k = 2\lfloor k/2 \rfloor$.
   - For $k \ge 2r$: $C = D_- = D_+ = 0$ and $k \notin \mathcal{L}^*$, so $\tilde{\beta}_k = 2r$.

3. **Interlacing $\tilde{\alpha}_k(r, ()) \le \tilde{\beta}_k(r, ()) \le \tilde{\alpha}_{k+1}(r, ())$ for all $k \ge 2$:**
   - If $r = 1$: $\tilde{\alpha}_2 = 1 < \tilde{\beta}_2 = 2 = \tilde{\alpha}_3$, and for $k \ge 3$, $\tilde{\alpha}_k = \tilde{\beta}_k = \tilde{\alpha}_{k+1} = 2$.
   - If $r \ge 2$:
     - $2 \le k \le r - 1$: $k - 2 \le 2\lfloor k/2 \rfloor - 1 \le k - 1$ (since $2\lfloor k/2 \rfloor \in \{k - 1, k\}$);
     - $k = r$: $r - 2 \le 2\lfloor r/2 \rfloor - 1 < r = \min(2r, r)$;
     - $r + 1 \le k \le 2r - 1$: $k - 1 \le 2\lfloor k/2 \rfloor \le k = \min(2r, k)$;
     - $k \ge 2r$: $\min(2r, k - 1) \le 2r = \min(2r, k)$.

Finally, for $\lambda \ne ()$, Part 1 of Theorem 1 expresses $M_D^{\mathrm{NS}}(\lambda; u)$ as $u^{E(r, \lambda)}$ times a product of $(1 + u^{2m-1})$ and $(1 - u^{2k})^{-1}$ with nonnegative exponents; the product factor has nonnegative integer coefficients and constant term $1$, and multiplying a nonnegative formal power series by $u^{E(r, \lambda)}$ with $E(r, \lambda) \ge 0$ shifts its coefficients without introducing negative terms (with $c_D(\lambda, n) = 0$ for $0 \le n < E(r, \lambda)$), so $c_D(\lambda, n) \ge 0$ for all $n \ge 0$. For $\lambda = ()$, $c_D((), n) \ge 0$ for all $n \ge 2$ follows from Lemma 2.1 (Part 1) proved independently of Theorem 2 in Section 2.3 below (using only the formula and interlacing of Theorem 1(2) already proved above). This completes the proof of Theorem 1. $\square$

---

## 2. Proof of Theorem 2 (Complete Classification of NS Gap Sets)

Fix $r \ge 1$ ($D = 2r + 2$). By Theorem 1, every non-scalar multiplicity series $M_D^{\mathrm{NS}}(\lambda; u)$ is a product with **nonnegative** factor exponents, so $[u^n] M_D^{\mathrm{NS}}(\lambda; u) > 0$ if and only if $n - E(r, \lambda)$ can be written as a sum of even parts $2k$ (each usable arbitrarily often when $\tilde{\beta}_k \ge 1$) and odd parts $2m - 1$ (each usable at most $\tilde{\alpha}_m$ times). Furthermore, for sufficiently large $m$ (namely $2m - 1 > L_1 + 2r$), we have $\tilde{\alpha}_m(r, \lambda) = 2r > 0$, so $M_D^{\mathrm{NS}}(\lambda; u)$ always contains nonzero odd powers of $u$ and $N_0^{\mathrm{NS}}(\lambda) < \infty$.

### 2.1. Non-Rectangular Weights ($d(\lambda) \ge 2$)

By Theorem 1, $\tilde{\beta}_1(r, \lambda) = d(\lambda) - 1 \ge 1$, so $(1 - u^2)^{-1}$ is an explicit factor of $M_D^{\mathrm{NS}}(\lambda; u)$ with a power-series cofactor having all nonnegative coefficients. Comparing coefficients of $u^{2N+3}$ and $u^{2N+1}$ gives
$$m_D^{\mathrm{NS}}(\lambda, N + 1) \ge m_D^{\mathrm{NS}}(\lambda, N) \qquad (\forall\, N \ge 0).$$
Hence once $m_D^{\mathrm{NS}}(\lambda, N_0) > 0$, we have $m_D^{\mathrm{NS}}(\lambda, N) > 0$ for all $N \ge N_0$, so $G_D^{\mathrm{NS}}(\lambda) = \emptyset$.

### 2.2. Rectangular Weights $\lambda = (k^h)$ ($k \ge 1$, $1 \le h \le r$)

For a rectangle $\lambda = (k^h)$, we have $d(\lambda) = 1$, so $\tilde{\beta}_1 = 0$, while $\tilde{\beta}_2 \ge 1$ by Lemma 1.2(4). Hence $(1 - u^4)^{-1}$ divides $M_D^{\mathrm{NS}}((k^h); u)$ with a nonnegative cofactor, yielding the step-2 monotonicity
$$m_D^{\mathrm{NS}}((k^h), N + 2) \ge m_D^{\mathrm{NS}}((k^h), N) \qquad (\forall\, N \ge 0). \tag{7}$$

Let us evaluate $\tilde{\alpha}_1(r, (k^h))$ explicitly. Here $L_a = 2(k + r - a) + 1 = 2r + 1 + 2(k - a)$ for $1 \le a \le h$, and $L_a = 2(r - a) + 1 \le 2r - 1$ for $h < a \le r$. For $M = 1$:
- If $a > h$, $L_a + 1 \le 2r$, so $2 - N_a(1) = 0$.
- If $1 \le a \le h$: $L_a \ge 2r + 3$ (when $a < k$) gives $2 - N_a(1) = 2$; $L_a = 2r + 1$ (when $a = k$) gives $2 - N_a(1) = 1$; and $L_a \le 2r - 1$ (when $a > k$) gives $2 - N_a(1) = 0$.

Summing over $1 \le a \le h$ gives $\alpha_1 = 2h$ if $h < k$, and $\alpha_1 = 2(k - 1) + 1 = 2k - 1$ if $h \ge k$, i.e., $\alpha_1 = \min(2h, 2k - 1)$. Since $1 \in \mathcal{L}^* \iff h < r$, we obtain the exact formula
$$\tilde{\alpha}_1(r, (k^h)) = \min(2h, 2k - 1) - \mathbf{1}_{h < r}. \tag{8}$$

We now resolve all rectangular subcases.

**(a) Multi-row, multi-column rectangles ($h \ge 2$, $k \ge 2$).**
By (8), $\tilde{\alpha}_1 \ge \min(4, 3) - 1 = 2$.
- If $E := E(r, (k^h))$ is odd, then $[u^E] M = 1$ gives $N_0 = (E - 1)/2$, and the factor $(1 + u)^{\tilde{\alpha}_1}$ gives $[u^{E+2}] M \ge \binom{\tilde{\alpha}_1}{2} \ge 1$, so $m((k^h), N_0 + 1) \ge 1$.
- If $E$ is even, then $[u^{E+1}] M = \tilde{\alpha}_1 \ge 2$ gives $N_0 = E/2$. For $N_0 + 1$ (coefficient of $u^{E+3}$): if $\tilde{\alpha}_1 \ge 3$, then $[u^{E+3}] M \ge \binom{\tilde{\alpha}_1}{3} \ge 1$. If $\tilde{\alpha}_1 = 2$, then (8) forces $\min(2h, 2k - 1) = 3$ and $h < r$, i.e., $k = 2$ and $2 \le h < r$ (so $r \ge 3$). Then $L_1 = 2r + 3$ and $L_2 = 2r + 1$ satisfy $L_a + 3 > 2r$ and $|L_a - 3| \le 2r$ for $a = 1, 2$, so $\alpha_2 \ge 2$ and $\tilde{\alpha}_2 \ge 2 - 1 = 1$, giving $[u^{E+3}] M \ge \tilde{\alpha}_2 \ge 1$.

In both parities, $m((k^h), N_0) > 0$ and $m((k^h), N_0 + 1) > 0$; propagating both parities by (7) yields $m((k^h), N) > 0$ for all $N \ge N_0$, so $G_D^{\mathrm{NS}}((k^h)) = \emptyset$.

**(b) Even single columns ($k = 1$, $h = 2m$, $2 \le 2m \le r$).**
Here $E(r, (1^{2m})) = 2m$ is even, $L_1 = 2r + 1$, $L_2 = 2r - 1$, and by (8), $\tilde{\alpha}_1 = 1 - \mathbf{1}_{2m < r}$. Also, for $a \in \{1, 2\}$ we have $L_a + 3 > 2r$ and $|L_a - 3| \le 2r$, so $\alpha_2 \ge 2$ and hence $\tilde{\alpha}_2 \ge 2 - 1 = 1$.
- If $2m = r$, then $\tilde{\alpha}_1 = 1$, so $[u^{2m+1}] M = 1$ ($N_0 = m$) and $[u^{2m+3}] M \ge \tilde{\alpha}_2 \ge 1$ ($N_0 + 1 = m + 1$).
- If $2m < r$ (so $r \ge 3$), then $\tilde{\alpha}_1 = 0$, so $[u^{2m+1}] M = 0$. Next, $[u^{2m+3}] M = \tilde{\alpha}_2 \ge 1$ gives $N_0 = m + 1$. Moreover, since $r \ge 3$, both $L_1 = 2r + 1$ and $L_2 = 2r - 1$ satisfy $L_a + 5 > 2r$ and $|L_a - 5| \le 2r$, giving $\alpha_3 \ge 2$ and $\tilde{\alpha}_3 \ge 2 - 1 = 1$, whence $[u^{2m+5}] M \ge \tilde{\alpha}_3 \ge 1$ ($N_0 + 1 = m + 2$).

In both cases $m((1^{2m}), N_0) > 0$ and $m((1^{2m}), N_0 + 1) > 0$, so (7) yields $G_D^{\mathrm{NS}}((1^{2m})) = \emptyset$.

**(c) Single rows ($h = 1$, $k \ge 1$) and (d) Odd single columns ($k = 1$, $h = 2m + 1$, $3 \le 2m + 1 \le r$).**
In both families, $E$ is odd: $E(r, (k)) = 2k - 1$ (so $N_0 = k - 1$; note $N_0 = 0$ for $\lambda = (1)$ and $N_0 \ge 1$ for $k \ge 2$) and $E(r, (1^{2m+1})) = 2m + 1$ (so $N_0 = m \ge 1$), with $[u^E] M = 1$. Since $\tilde{\beta}_1 = 0$, the only way to form $+2$ from the nonnegative product is $2 = 1 + 1$, so
$$m_D^{\mathrm{NS}}(\lambda, N_0 + 1) = [u^{E+2}] M_D^{\mathrm{NS}}(\lambda; u) = \binom{\tilde{\alpha}_1}{2}.$$
By (8):
- For a single row $(k)$ in $D = 4$ ($r = 1$, so $\mathbf{1}_{h < r} = 0$): $\tilde{\alpha}_1 = \min(2, 2k - 1)$, which equals $1$ for $k = 1$ (so $m_4^{\mathrm{NS}}((1), 1) = 0$) and equals $2$ for $k \ge 2$ (so $m_4^{\mathrm{NS}}((k), k) = 1$, and by (7), $G_4^{\mathrm{NS}}((k)) = \emptyset$).
- For a single row $(k)$ with $r \ge 2$ ($D \ge 6$): $\tilde{\alpha}_1 = \min(2, 2k - 1) - 1 \in \{0, 1\}$, so $m_D^{\mathrm{NS}}((k), k) = 0$.
- For an odd single column $(1^{2m+1})$ ($3 \le 2m + 1 \le r$): $\tilde{\alpha}_1 = 1 - \mathbf{1}_{2m+1 < r} \in \{0, 1\}$, so $m_D^{\mathrm{NS}}((1^{2m+1}), m + 1) = 0$.

To show that $G_D^{\mathrm{NS}}(\lambda) = \{1\}$ (i.e., $m_D^{\mathrm{NS}}(\lambda, N) > 0$ for every $N \ge N_0 + 2$) in all remaining single-row and odd-column cases, we prove that $\tilde{\beta}_3(r, \lambda) \ge 1$:
- If $r = 1$, $\lambda = (1)$: $L = (3)$, $C(1, 3) = D_- = D_+ = 0$, so $\beta_3 = 2$ and $\tilde{\beta}_3 = 2 - 1 = 1$.
- If $r = 2$, $\lambda = (k)$: $L = (2k + 3, 1)$, $C(2, 3) = 1$, and $D_-(L, 3) + D_+(L, 3) \le 1$ (since $L_1 - 1 = 6$ and $L_1 + 1 = 6$ cannot both hold), while $3 \notin \{2k+3, 1\}$; hence $\tilde{\beta}_3 = \beta_3 \ge 4 - 1 - 1 = 2$.
- If $r = 3$, $\lambda = (k)$: $L = (2k + 5, 3, 1)$, $C(3, 3) = 3$, $D_+(L, 3) = 0$ (as $L_1 \ge 7$), and $D_-(L, 3) \le 1$; hence $\beta_3 \ge 6 - 3 - 1 = 2$ and $\tilde{\beta}_3 \ge 1$.
- If $r \ge 4$, $\lambda = (k)$: $L = (2r - 1 + 2k, 2r - 3, \dots, 1)$, $C(r, 3) = r$, $D_+(L, 3) \le 1$ (only $\{1, 5\}$ sums to $6$), and $D_-(L, 3) \le (r - 4) + 1 = r - 3$ (there are $r - 4$ pairs differing by $6$ among $\{1, 3, \dots, 2r - 3\}$, plus at most one pair involving $L_1$); hence $\beta_3 \ge 2r - r - (r - 3) - 1 = 2$ and $\tilde{\beta}_3 \ge 1$.
- If $r = 3$, $\lambda = (1^3)$: $L = (7, 5, 3)$, $C(3, 3) = 3$, $D_- = D_+ = 0$, so $\beta_3 = 3$ and $\tilde{\beta}_3 = 2$.
- If $r \ge 4$, $\lambda = (1^h)$ ($3 \le h \le r$): $L = \{1, 3, \dots, 2r + 1\} \setminus \{g\}$ with $g = 2(r - h) + 1 \le 2r - 5$. Among all $r + 1$ odd numbers $\{1, 3, \dots, 2r + 1\}$ there are $r - 2$ pairs differing by $6$, and since $g + 6 \le 2r + 1$, removing $g$ destroys the pair $(g + 6, g)$, leaving $D_-(L, 3) \le r - 3$. Together with $C(r, 3) = r$ and $D_+(L, 3) \le 1$, this gives $\beta_3 \ge 2$ and $\tilde{\beta}_3 \ge 1$.

Because both $\tilde{\beta}_2 \ge 1$ and $\tilde{\beta}_3 \ge 1$, Theorem 1(1) yields $M_D^{\mathrm{NS}}(\lambda; u) = u^E A(u) / \big((1 - u^4)(1 - u^6)\big)$, where $A(u) \in \mathbb{Z}_{\ge 0}[[u]]$ is coefficientwise nonnegative with constant term $A(0) = 1$ (so the cofactor $(1 - u^4)(1 - u^6) M_D^{\mathrm{NS}}(\lambda; u) = u^E A(u)$ has coefficient $1$ at $u^E$ and nonnegative coefficients at all powers of $u$). Every integer $s \ge 2$ can be written as $s = 2i + 3j$ with $i, j \in \mathbb{Z}_{\ge 0}$, so $[u^{E + 2s}] M_D^{\mathrm{NS}}(\lambda; u) = [u^{2s}] \big(A(u)/((1 - u^4)(1 - u^6))\big) \ge A(0) \cdot [u^{4i + 6j}] \big((1 - u^4)^{-1}(1 - u^6)^{-1}\big) \ge 1$ for every $s \ge 2$, i.e., $m_D^{\mathrm{NS}}(\lambda, N) \ge 1$ for every $N \ge N_0 + 2$. Thus $G_D^{\mathrm{NS}}(\lambda) = \{1\}$.

### 2.3. Standalone Lemma for the NS Scalar Representation $\lambda = ()$

We isolate the complete treatment of the scalar representation $\lambda = ()$ across all $r \ge 1$ ($D = 2r + 2 \ge 4$) in the following standalone lemma, clearly separating (i) the uniform nonnegativity injection for all $r \ge 1$ and $n \ge 2$, (ii) the finitely many low-level exact computations ($r = 1, 2, 3, 4$) from the uniform stabilized regime beyond the exact threshold $r \ge 5$, and (iii) the unconditional all-$N$ tail positivity proof for every $N \ge 5$ and every $r \ge 1$.

**Lemma 2.1 (Scalar NS Multiplicity Positivity and Gap Classification).** *For every $r \ge 1$ ($D = 2r + 2 \ge 4$), let $M_D^{\mathrm{NS}}((); u) = (1 - u) Q_r(u)$ be the scalar series of Theorem 1(2), with coefficients $c_D((), n) = [u^n] M_D^{\mathrm{NS}}((); u)$ and massive-level multiplicities $m_D^{\mathrm{NS}}((), N) = c_D((), 2N + 1)$ ($N \ge 1$).*
1. *(Nonnegativity)* $c_D((), 0) = 1$, $c_D((), 1) = -1$, and $c_D((), n) \ge 0$ for every integer $n \ge 2$ and every $r \ge 1$.
2. *(Low-level behavior $1 \le N \le 4$, threshold $r_0 = 5$)* On the massive levels $N = 1, 2, 3, 4$, the multiplicities stabilize for all $r \ge 5$ ($D \ge 12$) and take the exact values:
   - $r = 1$ ($D = 4$): $(m(1), m(2), m(3), m(4)) = (1, 0, 2, 1)$ ($N_0 = 1$, vanishes at $N_0 + 1 = 2$, positive at $N = 3, 4$);
   - $r = 2$ ($D = 6$): $(m(1), m(2), m(3), m(4)) = (0, 1, 1, 1)$ ($N_0 = 2$, positive at $N = 2, 3, 4$);
   - $r = 3$ ($D = 8$): $(m(1), m(2), m(3), m(4)) = (0, 0, 2, 0)$ ($N_0 = 3$, vanishes at $N_0 + 1 = 4$);
   - $r = 4$ ($D = 10$): $(m(1), m(2), m(3), m(4)) = (0, 0, 1, 1)$ ($N_0 = 3$, positive at $N = 3, 4$);
   - every $r \ge 5$ ($D = 12$, $D = 14$, and all $D \ge 16$): $(m(1), m(2), m(3), m(4)) = (0, 0, 1, 0)$ ($N_0 = 3$, vanishes at $N_0 + 1 = 4$).
3. *(Uniform all-$N$ tail positivity)* For every $r \ge 1$ and every integer $N \ge 5$, $m_D^{\mathrm{NS}}((), N) \ge 1$.
4. *(Scalar gap classification)* Consequently, $G_D^{\mathrm{NS}}(()) = \emptyset$ for $D \in \{6, 10\}$ ($r \in \{2, 4\}$), and $G_D^{\mathrm{NS}}(()) = \{1\}$ (gap $1$, immediately after first appearance) for $D \in \{4, 8, 12, 14\}$ and every even $D \ge 16$ (all $r \notin \{2, 4\}$).

*Proof of Lemma 2.1.*

**Part 1 (Colored-partition injection $\Phi$, uniform in $r \ge 1$ and $n \ge 2$).** Write
$$Q_r(u) := \frac{\prod_{m \ge 2} (1 + u^{2m - 1})^{\tilde{\alpha}_m(r, ())}}{\prod_{k \ge 2} (1 - u^{2k})^{\tilde{\beta}_k(r, ())}} = \sum_{n \ge 0} |\mathcal{C}_r(n)| u^n,$$
where $\mathcal{C}_r(n)$ is the finite set of **colored partitions** $\pi$ of $n$ into:
- even parts $(2k, c)$ ($k \ge 2$, $1 \le c \le \tilde{\beta}_k(r, ())$) with arbitrary multiplicity $\ge 0$, and
- odd parts $(2m - 1, c)$ ($m \ge 2$, $1 \le c \le \tilde{\alpha}_m(r, ())$) with multiplicity at most $1$ per pair $(2m - 1, c)$.

Note that $\mathcal{C}_r(0) = \{\emptyset\}$ and $\mathcal{C}_r(1) = \emptyset$ (every allowed part has size $\ge 3$), giving $c_D((), 0) = 1$ and $c_D((), 1) = |\mathcal{C}_r(1)| - |\mathcal{C}_r(0)| = -1$. By the closed formulas of Theorem 1(2) (proved in Step 1.6), the exponents satisfy:
- the interlacing inequalities $\tilde{\alpha}_k(r, ()) \le \tilde{\beta}_k(r, ()) \le \tilde{\alpha}_{k+1}(r, ())$ for all $k \ge 2$ and all $r \ge 1$;
- the lower bounds $\tilde{\beta}_k(r, ()) \ge 1$ for all $k \ge 2$ and $\tilde{\alpha}_m(r, ()) \ge 1$ for all $m \ge 3$, uniformly for all $r \ge 1$ (indeed, for $2 \le k \le r$, $2\lfloor k/2 \rfloor - 1 \ge 1$; for $r < k < 2r$, $2\lfloor k/2 \rfloor \ge 2$; for $k \ge 2r$, $2r \ge 2$; and for $3 \le m \le r$, $m - 2 \ge 1$; for $m \ge \max(3, r + 1)$, $\min(2r, m - 1) \ge 2$).

Order pairs $(s, c)$ lexicographically (by size $s$ first, then color $c$). For every integer $n \ge 2$, define a map $\Phi: \mathcal{C}_r(n - 1) \to \mathcal{C}_r(n)$ as follows (when $n = 2$, $\mathcal{C}_r(1) = \emptyset$, so $\Phi$ is the empty map, vacuously injective). For $n \ge 3$ and any $\pi \in \mathcal{C}_r(n - 1)$, $\pi$ is nonempty; let $(s, c)$ be its lexicographically largest pair ($s = \max(\pi) \ge 3$, and $c$ is the largest color occurring with size $s$). Define $\Phi(\pi)$ by removing one copy of $(s, c)$ from $\pi$ and inserting one copy of $(s + 1, c)$:
- *Case 1 ($s = 2k$ even, $k \ge 2$):* Since $1 \le c \le \tilde{\beta}_k \le \tilde{\alpha}_{k+1}$, $(2k + 1, c)$ is a valid odd part; since $2k = \max(\pi) < 2k + 1$, $(2k + 1, c)$ did not occur in $\pi$. Thus $\Phi(\pi) \in \mathcal{C}_r(n)$, its unique part of maximum size is $(2k + 1, c)$ (odd), $c \le \tilde{\beta}_k$, and every copy of size $2k$ in $\Phi(\pi)$ has color $\le c$.
- *Case 2 ($s = 2k - 1$ odd, $k \ge 2$):* Since $1 \le c \le \tilde{\alpha}_k \le \tilde{\beta}_k$, $(2k, c)$ is a valid even part; since $2k - 1 = \max(\pi) < 2k$, no part of size $2k$ occurred in $\pi$. Thus $\Phi(\pi) \in \mathcal{C}_r(n)$, its unique part of maximum size is $(2k, c)$ (even), $c \le \tilde{\alpha}_k$, and $(2k - 1, c) \notin \Phi(\pi)$ (since the odd part $(2k - 1, c)$ had multiplicity $1$ in $\pi$ and was removed).

In both cases, $(s + 1, c)$ is the **unique** part of maximum size in $\pi' = \Phi(\pi)$, so $(s, c)$ is uniquely determined by $\pi'$, and replacing $(s + 1, c)$ by $(s, c)$ uniquely recovers $\pi$. Hence $\Phi$ is injective for every $n \ge 2$ and every $r \ge 1$, giving
$$c_D((), n) = |\mathcal{C}_r(n)| - |\mathcal{C}_r(n - 1)| = \big|\mathcal{C}_r(n) \setminus \operatorname{im}(\Phi)\big| \ge 0 \qquad (\forall\, n \ge 2,\; \forall\, r \ge 1). \tag{9}$$
Moreover, every $\pi' \in \operatorname{im}(\Phi)$ satisfies the three necessary conditions:
- (I1) $\pi'$ has a unique part of maximum size, say $(t, c)$ ($t \ge 4$);
- (I2) if $t = 2k + 1$ is odd ($k \ge 2$), then $c \le \tilde{\beta}_k$ and every part of size $2k$ in $\pi'$ has color $\le c$;
- (I3) if $t = 2k$ is even ($k \ge 2$), then $c \le \tilde{\alpha}_k$ and $(2k - 1, c) \notin \pi'$.

**Part 2 (Low levels $1 \le N \le 4$: four finite ranks $r = 1, 2, 3, 4$ and stabilized regime $r \ge 5$).** The coefficients $c_D((), n)$ for $0 \le n \le 10$ (which determine $m_D^{\mathrm{NS}}((), N)$ for $N = 1, 2, 3, 4$ via $n = 3, 5, 7, 9$) depend only on $Q_r(u) \bmod u^{11}$, hence solely on the eight exponents $(\tilde{\alpha}_2, \tilde{\alpha}_3, \tilde{\alpha}_4, \tilde{\alpha}_5)$ and $(\tilde{\beta}_2, \tilde{\beta}_3, \tilde{\beta}_4, \tilde{\beta}_5)$. By Theorem 1(2), whenever **$r \ge 5$** (exact threshold $r_0 = 5$, covering $D = 12$ ($r = 5$), $D = 14$ ($r = 6$), and every even $D \ge 16$ ($r \ge 7$)), all four indices $2, 3, 4, 5$ satisfy $\le r$, so the exponents are strictly independent of $r$:
$$(\tilde{\alpha}_2, \tilde{\alpha}_3, \tilde{\alpha}_4, \tilde{\alpha}_5) = (0, 1, 2, 3), \qquad (\tilde{\beta}_2, \tilde{\beta}_3, \tilde{\beta}_4, \tilde{\beta}_5) = (1, 1, 3, 3) \qquad (\forall\, r \ge 5).$$
Computing $(1 - u) Q_r(u) \bmod u^{11}$ explicitly in the four finite ranks $r = 1, 2, 3, 4$ and in the uniform stabilized regime $r \ge 5$:
- **Stabilized regime $r \ge 5$ ($D = 12, 14$ and all $D \ge 16$):**
  $$Q_r(u) \equiv \frac{(1+u^5)(1+u^7)^2(1+u^9)^3}{(1-u^4)(1-u^6)(1-u^8)^3(1-u^{10})^3} \equiv (1+u^5+2u^7+3u^9)(1+u^4+u^6+4u^8+4u^{10})$$
  $$\equiv 1 + u^4 + u^5 + u^6 + 2u^7 + 4u^8 + 4u^9 + 4u^{10} \pmod{u^{11}},$$
  so $(1 - u)Q_r(u) \equiv 1 - u + u^4 + u^7 + 2u^8 \pmod{u^{11}}$, giving $(m(1), m(2), m(3), m(4)) = (0, 0, 1, 0)$ for every $r \ge 5$.
- **$r = 4$ ($D = 10$):** $(\tilde{\alpha}_2,\dots,\tilde{\alpha}_5) = (0, 1, 2, 4)$ and $(\tilde{\beta}_2,\dots,\tilde{\beta}_5) = (1, 1, 3, 4)$, which differ from $r \ge 5$ modulo $u^{11}$ solely by $+u^9 + u^{10}$ in $Q_4(u)$. Hence
  $$(1 - u)Q_4(u) \equiv 1 - u + u^4 + u^7 + 2u^8 + u^9 \pmod{u^{11}},$$
  giving $(m(1), m(2), m(3), m(4)) = (0, 0, 1, 1)$.
- **$r = 3$ ($D = 8$):** $(\tilde{\alpha}_2,\dots,\tilde{\alpha}_5) = (0, 1, 3, 4)$ and $(\tilde{\beta}_2,\dots,\tilde{\beta}_5) = (1, 1, 4, 4)$, so
  $$Q_3(u) \equiv (1+u^5+3u^7+4u^9)(1+u^4+u^6+5u^8+5u^{10}) \equiv 1+u^4+u^5+u^6+3u^7+5u^8+5u^9+5u^{10} \pmod{u^{11}},$$
  whence $(1 - u)Q_3(u) \equiv 1 - u + u^4 + 2u^7 + 2u^8 \pmod{u^{11}}$, giving $(m(1), m(2), m(3), m(4)) = (0, 0, 2, 0)$.
- **$r = 2$ ($D = 6$):** $(\tilde{\alpha}_2,\dots,\tilde{\alpha}_5) = (0, 2, 3, 4)$ and $(\tilde{\beta}_2,\dots,\tilde{\beta}_5) = (1, 2, 4, 4)$, so
  $$Q_2(u) \equiv (1+2u^5+3u^7+4u^9+u^{10})(1+u^4+2u^6+5u^8+6u^{10}) \equiv 1+u^4+2u^5+2u^6+3u^7+5u^8+6u^9+7u^{10} \pmod{u^{11}},$$
  whence $(1 - u)Q_2(u) \equiv 1 - u + u^4 + u^5 + u^7 + 2u^8 + u^9 + u^{10} \pmod{u^{11}}$, giving $(m(1), m(2), m(3), m(4)) = (0, 1, 1, 1)$.
- **$r = 1$ ($D = 4$):** $(\tilde{\alpha}_2,\dots,\tilde{\alpha}_5) = (1, 2, 2, 2)$ and $(\tilde{\beta}_2,\dots,\tilde{\beta}_5) = (2, 2, 2, 2)$, so
  $$Q_1(u) \equiv (1+u^3+2u^5+2u^7+2u^8+2u^9+3u^{10})(1+2u^4+2u^6+5u^8+6u^{10}) \equiv 1+u^3+2u^4+2u^5+2u^6+4u^7+7u^8+8u^9+9u^{10} \pmod{u^{11}},$$
  whence $(1 - u)Q_1(u) \equiv 1 - u + u^3 + u^4 + 2u^7 + 3u^8 + u^9 + u^{10} \pmod{u^{11}}$, giving $(m(1), m(2), m(3), m(4)) = (1, 0, 2, 1)$.

**Part 3 (Unconditional tail positivity for all $N \ge 5$ and all $r \ge 1$).** By (9), to prove $m_D^{\mathrm{NS}}((), N) \ge 1$ for every $r \ge 1$ and every $N \ge 5$, it suffices to exhibit an explicit colored partition $\pi' \in \mathcal{C}_r(n) \setminus \operatorname{im}(\Phi)$ for every odd integer $n = 2N + 1 \ge 11$ and every $r \ge 1$. Recall $\tilde{\beta}_k(r, ()) \ge 1$ for all $k \ge 2$ and $\tilde{\alpha}_m(r, ()) \ge 1$ for all $m \ge 3$, uniformly in $r \ge 1$. Every odd integer $n \ge 11$ falls into one of three exhaustive cases:
- **Case A: $n = 4a + 3 \ge 11$ ($a \ge 2$, i.e., all odd $N = 2a + 1 \ge 5$).** Set $\pi' = \{(2a + 2, 1), (2a + 1, 1)\}$. Since $a + 1 \ge 3$, both $\tilde{\beta}_{a+1} \ge 1$ and $\tilde{\alpha}_{a+1} \ge 1$, so $\pi' \in \mathcal{C}_r(n)$ for every $r \ge 1$. Its unique maximum part $(2a + 2, 1)$ is even, yet $(2a + 1, 1) \in \pi'$, violating condition (I3). Hence $\pi' \notin \operatorname{im}(\Phi)$.
- **Case B: $n = 4a + 1 \ge 17$ ($a \ge 4$, i.e., all even $N = 2a \ge 8$).** Set $\pi' = \{(6, 1), (6, 1), (5, 1), (4, 1)^{a-4}\}$ (with $a - 4 \ge 0$ copies of $(4, 1)$). Since $\tilde{\beta}_3, \tilde{\alpha}_3, \tilde{\beta}_2 \ge 1$ and even parts admit arbitrary multiplicity, $\pi' \in \mathcal{C}_r(n)$ for every $r \ge 1$. Its maximum part size $6$ occurs with multiplicity $2$, violating condition (I1). Hence $\pi' \notin \operatorname{im}(\Phi)$.
- **Case C: $n = 13$ ($N = 6$, the unique remaining odd $n \ge 11$).**
  - For $r = 1$: $\tilde{\alpha}_2 = 1$, $\tilde{\alpha}_3 = 2$. Set $\pi' = \{(5, 2), (5, 1), (3, 1)\} \in \mathcal{C}_1(13)$. Its maximum part size $5$ occurs twice (with distinct colors $1, 2$), violating (I1).
  - For $r = 2$: $\tilde{\alpha}_4 = 3$, $\tilde{\beta}_3 = 2$. Set $\pi' = \{(7, 1), (6, 2)\} \in \mathcal{C}_2(13)$. Its odd maximum part $(7, 1)$ has color $1$, while $(6, 2) \in \pi'$ has color $2 > 1$, violating (I2).
  - For every $r \ge 3$: $\tilde{\alpha}_4 = 3$ (if $r = 3$) or $2$ (if $r \ge 4$), so $\tilde{\alpha}_4 \ge 2$, while $\tilde{\beta}_3 = 2\lfloor 3/2 \rfloor - 1 = 1$. Set $\pi' = \{(7, 2), (6, 1)\} \in \mathcal{C}_r(13)$. Its odd maximum part $(7, 2)$ has color $2 > 1 = \tilde{\beta}_3$, violating (I2).

Thus $\mathcal{C}_r(2N + 1) \setminus \operatorname{im}(\Phi)$ is nonempty for every $r \ge 1$ and every $N \ge 5$, proving $m_D^{\mathrm{NS}}((), N) \ge 1$ for all $N \ge 5$ and all $r \ge 1$.

**Part 4** follows immediately by combining Parts 2 and 3 across every $r \ge 1$: for $r = 2$ ($D = 6$) and $r = 4$ ($D = 10$), $m_D^{\mathrm{NS}}((), N) > 0$ for all $N \ge N_0$ ($N_0 = 2$ and $N_0 = 3$, respectively), so $G_D^{\mathrm{NS}}(()) = \emptyset$; for $r = 1$ ($D = 4$), $r = 3$ ($D = 8$), and all $r \ge 5$ ($D = 12, 14$ and all $D \ge 16$), $m_D^{\mathrm{NS}}((), N_0) > 0$, $m_D^{\mathrm{NS}}((), N_0 + 1) = 0$, and $m_D^{\mathrm{NS}}((), N) > 0$ for every $N \ge N_0 + 2$, so $G_D^{\mathrm{NS}}(()) = \{1\}$. $\square$

Combining Sections 2.1, 2.2, and Lemma 2.1 completes the proof of Theorem 2. $\square$

---

## 3. Proof of Theorem 3 (Ramond Sector Monotonicity and Absence of Gaps)

Fix $r \ge 1$ ($D = 2r + 2$). Let $\pi : \mathrm{Spin}(2r + 1) \to \mathrm{SO}(2r + 1)$ be the double cover, and let $\tilde{g}$ be a generic element of a maximal torus of $\mathrm{Spin}(2r + 1)$ represented by torus angles $(\theta_1, \dots, \theta_r) \in \mathbb{R}^r$ (determined modulo $2\pi\mathbb{Z}^r$ with even coordinate sum, so that $\Delta(\tilde{g}) = \prod_{a=1}^r (e^{i\theta_a/2} + e^{-i\theta_a/2})$ and all half-integer weight characters are well-defined functions of $\tilde{g}$). Its $\mathrm{SO}(2r + 1)$ projection $g = \pi(\tilde{g})$ in the defining $(2r + 1)$-dimensional representation has eigenvalues $1, x_1, x_1^{-1}, \dots, x_r, x_r^{-1}$, where $x_a = e^{i\theta_a}$ and $x_a^{1/2} = e^{i\theta_a/2}$. Canceling the eigenvalue-$1$ factor $(1 + q^m)/(1 - q^m)$ in $Z_{\mathrm{R}}^+(q, \tilde{g})$ gives
$$Z_{\mathrm{R}}^+(q, \tilde{g}) = \frac{1}{2} \Delta(\tilde{g}) \prod_{m \ge 1} \prod_{a=1}^r \frac{(1 + q^m x_a)(1 + q^m x_a^{-1})}{(1 - q^m x_a)(1 - q^m x_a^{-1})}. \tag{10}$$

### Step 3.1: Identification of $\mathrm{Spin}(2r + 1)$ Spinor Multiplicities with $\mathrm{Sp}(2r)$ Multiplicities

Let $\lambda = (\lambda_1 \ge \dots \ge \lambda_r \ge 0)$ be a dominant integral weight of $\mathrm{SO}(2r + 1)$. In Cartan type $B_r$ ($\mathrm{Spin}(2r + 1)$), the shifted weight of $\mu = \lambda + (\tfrac{1}{2}, \dots, \tfrac{1}{2})$ is $\mu_b + (r - b + \tfrac{1}{2}) = \lambda_b + r - b + 1$, which coincides with the shifted weight of $\lambda$ in Cartan type $C_r$ ($\mathrm{Sp}(2r)$). Moreover, using the torus angles $(\theta_1, \dots, \theta_r)$ representing $\tilde{g}$ (with $x_a^{1/2} = e^{i\theta_a/2}$), both $\Delta_{B_r}(\tilde{g}) = \det_{a,b}(x_a^{r-b+1/2} - x_a^{-(r-b+1/2)})$ and $\Delta(\tilde{g}) = \prod_{a=1}^r (x_a^{1/2} + x_a^{-1/2})$ are well-defined on the maximal torus of $\mathrm{Spin}(2r + 1)$ (both flip sign under the deck transformation $\tilde{g} \mapsto -\tilde{g}$), and the Weyl denominators of $B_r$ and $C_r$ satisfy
$$\Delta_{B_r}(\tilde{g}) \cdot \Delta(\tilde{g}) = \prod_{a=1}^r (x_a^{1/2} - x_a^{-1/2})(x_a^{1/2} + x_a^{-1/2}) \prod_{1 \le a < b \le r} (x_a + x_a^{-1} - x_b - x_b^{-1}) = \prod_{a=1}^r (x_a - x_a^{-1}) \prod_{1 \le a < b \le r} (x_a + x_a^{-1} - x_b - x_b^{-1}) = \Delta_{C_r}(x),$$
where $\Delta_{C_r}(x) = \det_{a,b}(x_a^{r-b+1} - x_a^{-(r-b+1)})$ depends only on $x_a = e^{i\theta_a}$. Consequently, by the Weyl character formula,
$$\chi_{\lambda + (\frac{1}{2}, \dots, \frac{1}{2})}^{\mathrm{Spin}(2r+1)}(\tilde{g}) = \frac{\det_{a,b}\big(x_a^{\lambda_b + r - b + 1} - x_a^{-(\lambda_b + r - b + 1)}\big)}{\Delta_{B_r}(\tilde{g})} = \Delta(\tilde{g}) \cdot \chi_\lambda^{\mathrm{Sp}(2r)}(x), \tag{11}$$
holding for every dominant weight $\lambda$ (in particular, for $\lambda = ()$, $\chi_{(1/2, \dots, 1/2)}^{\mathrm{Spin}(2r+1)}(\tilde{g}) = \Delta(\tilde{g}) \cdot 1 = \Delta(\tilde{g})$).

Now let $V = \mathbb{C}^{2r}$ be the defining representation of $\mathrm{Sp}(2r)$, with symplectic basis $e_1, \dots, e_r, f_1, \dots, f_r$ ($\omega(e_a, f_b) = \delta_{ab}$, $\omega(e_a, e_b) = \omega(f_a, f_b) = 0$) on which the maximal torus acts with weights $\varepsilon_a$ on $e_a$ (eigenvalue $x_a$) and $-\varepsilon_a$ on $f_a$ (eigenvalue $x_a^{-1}$). Let $\mathcal{F}_{\mathrm{R}} = \bigoplus_{N \ge 0} \mathcal{F}_{\mathrm{R}, N}$ be the graded free graded-commutative $\mathbb{C}$-superalgebra generated by:
- even generators $\{a_{-m}^i : m \ge 1,\; 1 \le i \le 2r\}$ of $q$-degree $m$, and
- odd (anticommuting) generators $\{b_{-m}^i : m \ge 1,\; 1 \le i \le 2r\}$ of $q$-degree $m$,

where for each mode $m \ge 1$, both $A_m := \mathrm{span}_{\mathbb{C}}\{a_{-m}^i\}_{i=1}^{2r} \cong V$ and $B_m := \mathrm{span}_{\mathbb{C}}\{b_{-m}^i\}_{i=1}^{2r} \cong V$ as $\mathrm{Sp}(2r)$-representations via fixed basis isomorphisms. The graded $\mathrm{Sp}(2r)$-character of $\mathcal{F}_{\mathrm{R}}$ is
$$\sum_{N \ge 0} q^N \mathrm{ch}_{\mathrm{Sp}(2r)}(\mathcal{F}_{\mathrm{R}, N})(x) = \prod_{m \ge 1} \frac{\det_V(1 + q^m g_V)}{\det_V(1 - q^m g_V)} = \prod_{m \ge 1} \prod_{a=1}^r \frac{(1 + q^m x_a)(1 + q^m x_a^{-1})}{(1 - q^m x_a)(1 - q^m x_a^{-1})}.$$
Comparing (10) and (11), for every massive level $N \ge 1$ and every dominant weight $\lambda$ (including $\lambda = ()$):
$$m_D^{\mathrm{R}}(\lambda, N) = \frac{1}{2} \dim_{\mathbb{C}} \mathrm{Hom}_{\mathrm{Sp}(2r)}\!\big(V_\lambda^{\mathrm{Sp}(2r)},\, \mathcal{F}_{\mathrm{R}, N}\big). \tag{12}$$

**Integrality and finiteness of $N_0^{\mathrm{R}}(\lambda)$.** Because $\frac{1+z}{1-z} = 1 + 2\sum_{k \ge 1} z^k \equiv 1 \pmod 2$ in $\mathbb{Z}[[z]]$, the product $\prod_{m,a} \frac{(1+q^m x_a)(1+q^m x_a^{-1})}{(1-q^m x_a)(1-q^m x_a^{-1})}$ is congruent to $1$ modulo $2$ in $\mathbb{Z}[x_1^{\pm 1}, \dots, x_r^{\pm 1}][[q]]$. Hence for every $N \ge 1$, every coefficient of $\mathrm{ch}_{\mathrm{Sp}(2r)}(\mathcal{F}_{\mathrm{R}, N})(x)$—and therefore every $\mathrm{Sp}(2r)$ multiplicity $\dim_{\mathbb{C}} \mathrm{Hom}_{\mathrm{Sp}(2r)}(V_\lambda^{\mathrm{Sp}(2r)}, \mathcal{F}_{\mathrm{R}, N})$—is an even nonnegative integer, so $m_D^{\mathrm{R}}(\lambda, N) \in \mathbb{Z}_{\ge 0}$. (In particular, whenever $\dim_{\mathbb{C}} \mathrm{Hom}_{\mathrm{Sp}(2r)}(V_\lambda^{\mathrm{Sp}(2r)}, \mathcal{F}_{\mathrm{R}, N}) \ge 1$ for some $N \ge 1$, parity forces it to be at least $2$, so $m_D^{\mathrm{R}}(\lambda, N) \ge 1$.)

We verify $N_0^{\mathrm{R}}(\lambda) < \infty$ in both cases:
- **Basic spinor $\lambda = ()$:** At $N = 1$, $\mathcal{F}_{\mathrm{R}, 1} = A_1 \oplus B_1 \cong V \oplus V$ contains no $\mathrm{Sp}(2r)$-invariants, so $m_D^{\mathrm{R}}((), 1) = 0$. At $N = 2$, the invariant symplectic form $\omega$ on $V$ produces a nonzero $\mathrm{Sp}(2r)$-invariant element in $\Lambda^2(B_1) \subset \mathcal{F}_{\mathrm{R}, 2}$ (and a second linearly independent invariant in $A_1 \otimes B_1 \subset \mathcal{F}_{\mathrm{R}, 2}$, while $\mathrm{Sym}^2(A_1), A_2, B_2$ contain no invariants), giving $\dim_{\mathbb{C}} \mathrm{Hom}_{\mathrm{Sp}(2r)}(V_{()}^{\mathrm{Sp}(2r)}, \mathcal{F}_{\mathrm{R}, 2}) = 2$, hence $m_D^{\mathrm{R}}((), 2) = 1$ and $N_0^{\mathrm{R}}(()) = 2$ for every $r \ge 1$.
- **Nonzero dominant weight $\lambda \ne ()$:** Let $n = |\lambda| \ge 1$, and let $\lambda' = (\lambda'_1, \dots, \lambda'_{\lambda_1})$ be the conjugate partition (the column lengths of $\lambda$), so $1 \le \lambda'_j \le r$ for every $j = 1, \dots, \lambda_1$ and $\sum_{j=1}^{\lambda_1} \lambda'_j = n$. Choose the standard Borel subalgebra $\mathfrak{b} = \mathfrak{h} \oplus \mathfrak{n}_+ \subset \mathfrak{sp}(2r, \mathbb{C})$ with positive roots $\Phi^+ = \{\varepsilon_a - \varepsilon_b : 1 \le a < b \le r\} \cup \{\varepsilon_a + \varepsilon_b : 1 \le a \le b \le r\}$. For each $h \in \{1, \dots, r\}$, the vector $v_h := e_1 \wedge \dots \wedge e_h \in \Lambda^h V$ is nonzero, has weight $\varepsilon_1 + \dots + \varepsilon_h = \omega_h$, and is killed by every raising operator $E_\alpha \in \mathfrak{n}_+$: indeed, $E_{\varepsilon_a + \varepsilon_b}(e_c) = 0$ for all $1 \le c \le r$, while $E_{\varepsilon_a - \varepsilon_b}$ ($a < b$) sends $e_b \mapsto e_a$ and kills all other $e_c$, so $E_{\varepsilon_a - \varepsilon_b}(v_h) = 0$ if $b > h$ and vanishes by repetition of $e_a$ in the exterior product if $a < b \le h$. Embedding each exterior power $\mathrm{Sp}(2r)$-equivariantly into $V^{\otimes h}$ via antisymmetrization (valid over $\mathbb{C}$), the tensor product vector
  $$v_\lambda := \bigotimes_{j=1}^{\lambda_1} (e_1 \wedge \dots \wedge e_{\lambda'_j}) \in \bigotimes_{j=1}^{\lambda_1} \Lambda^{\lambda'_j} V \hookrightarrow \bigotimes_{j=1}^{\lambda_1} V^{\otimes \lambda'_j} = V^{\otimes n}$$
  is nonzero, is annihilated by $\mathfrak{n}_+$ (by the Leibniz rule), and has weight $\sum_{j=1}^{\lambda_1} \omega_{\lambda'_j} = \lambda$. By complete reducibility of finite-dimensional $\mathrm{Sp}(2r)$-representations, the cyclic submodule generated by $v_\lambda$ inside $V^{\otimes n}$ is isomorphic to $V_\lambda^{\mathrm{Sp}(2r)}$ (namely, $V_\lambda^{\mathrm{Sp}(2r)}$ is the Cartan component of $\bigotimes_{j=1}^{\lambda_1} V_{\omega_{\lambda'_j}}^{\mathrm{Sp}(2r)} \subset \bigotimes_{j=1}^{\lambda_1} \Lambda^{\lambda'_j} V \hookrightarrow V^{\otimes n}$). *(Sanity example: for $\mathrm{Sp}(4)$, $r = 2$, and $\lambda = (1, 1)$, we have $V \otimes V \cong V_{(2)} \oplus V_{(1,1)} \oplus V_{()}$; the Cartan component of $V^{\otimes 2}$ is $V_{(2)}$, whereas $V_{(1,1)}$ is generated inside $\Lambda^2 V \hookrightarrow V^{\otimes 2}$ by the highest-weight vector $e_1 \wedge e_2 \mapsto e_1 \otimes e_2 - e_2 \otimes e_1$ of weight $\varepsilon_1 + \varepsilon_2 = (1, 1)$.)*

  Now, the commuting bosonic mode subspaces $A_1, \dots, A_n$ generate inside $\mathcal{F}_{\mathrm{R}, n(n+1)/2}$ the $\mathrm{Sp}(2r)$-submodule $A_1 \cdots A_n \cong V^{\otimes n}$ (of total $q$-degree $1 + 2 + \dots + n = n(n+1)/2$). Using only the containment $V_\lambda^{\mathrm{Sp}(2r)} \hookrightarrow V^{\otimes n} \hookrightarrow \mathcal{F}_{\mathrm{R}, n(n+1)/2}$, we obtain $\dim_{\mathbb{C}} \mathrm{Hom}_{\mathrm{Sp}(2r)}(V_\lambda^{\mathrm{Sp}(2r)}, \mathcal{F}_{\mathrm{R}, n(n+1)/2}) \ge 1$. By the parity property established above, this multiplicity is at least $2$, hence $m_D^{\mathrm{R}}(\lambda, n(n+1)/2) \ge 1$ and $N_0^{\mathrm{R}}(\lambda) \le n(n+1)/2 < \infty$.

### Step 3.2: $\mathrm{Sp}(2r)$-Equivariant Derivation on $\mathcal{F}_{\mathrm{R}}$, Injective in Positive Degree $N \ge 1$ (All $\lambda$, Including the Basic Spinor $\lambda = ()$)

Define the unique even $\mathbb{C}$-linear derivation $\partial: \mathcal{F}_{\mathrm{R}} \to \mathcal{F}_{\mathrm{R}}$ of $q$-degree $+1$ on generators by
$$\partial(a_{-m}^i) = m\, a_{-(m+1)}^i, \qquad \partial(b_{-m}^i) = m\, b_{-(m+1)}^i \qquad (m \ge 1,\; 1 \le i \le 2r),$$
extended to all of $\mathcal{F}_{\mathrm{R}}$ by the Leibniz rule $\partial(xy) = \partial(x)y + x\partial(y)$. This is well-defined on the free graded-commutative algebra $\mathcal{F}_{\mathrm{R}}$ because $\partial$ preserves parity (even generators map to even generators and odd generators map to odd generators, so $\partial(b b' + b' b) = (\partial(b) b' + b' \partial(b)) + (b \partial(b') + \partial(b') b) = 0$ and $\partial(b^2) = \partial(b)b + b\partial(b) = 0$). Since $\partial$ acts on each mode space $A_m$ (resp. $B_m$) as $m$ times the canonical $\mathrm{Sp}(2r)$-isomorphism $A_m \xrightarrow{\sim} A_{m+1}$ (resp. $B_m \xrightarrow{\sim} B_{m+1}$), $\partial$ is $\mathrm{Sp}(2r)$-equivariant and maps $\mathcal{F}_{\mathrm{R}, N}$ into $\mathcal{F}_{\mathrm{R}, N+1}$ for every $N \ge 0$.

**Lemma 3.1.** *For every $r \ge 1$, $\ker(\partial) = \mathcal{F}_{\mathrm{R}, 0} = \mathbb{C}$. In particular, $\partial|_{\mathcal{F}_{\mathrm{R}, N}}: \mathcal{F}_{\mathrm{R}, N} \hookrightarrow \mathcal{F}_{\mathrm{R}, N+1}$ is injective for every massive level $N \ge 1$.*

*Proof.* Clearly $\partial(\mathcal{F}_{\mathrm{R}, 0}) = \partial(\mathbb{C}) = \{0\}$. Conversely, let $f \in \mathcal{F}_{\mathrm{R}, N}$ be nonzero with $N \ge 1$. Since $f$ is a finite polynomial in the generators $\{a_{-m}^i, b_{-m}^i\}$ and $N \ge 1$, there is a largest mode index $M \ge 1$ such that at least one generator of mode $M$ appears in $f$. Fix one generator $z \in \{a_{-M}^i, b_{-M}^i\}$ occurring in $f$, and let $z' \in \{a_{-(M+1)}^i, b_{-(M+1)}^i\}$ be its mode-shifted partner ($\partial(z) = M z'$). By maximality of $M$, $z'$ does not appear in $f$, and no generator of $\mathcal{F}_{\mathrm{R}}$ other than $z$ has derivative involving $z'$. Let $\mathcal{F}' \subset \mathcal{F}_{\mathrm{R}}$ be the subalgebra generated by all generators except $z$ and $z'$.
- If $z = a_{-M}^i$ is even, write $f = \sum_{j=0}^d f_j z^j$ with $d \ge 1$, $f_j \in \mathcal{F}'$, and $f_d \ne 0$. Since $\partial(\mathcal{F}')$ is independent of $z'$, the coefficient of $(z')^1$ in $\partial(f) = \sum_{j=0}^d \partial(f_j) z^j + \left(\sum_{j=1}^d j M f_j z^{j-1}\right) z'$ is a polynomial in $z$ over $\mathcal{F}'$ of leading term $d M f_d z^{d-1} \ne 0$ (as $d, M \ge 1$ and $\operatorname{char}(\mathbb{C}) = 0$). Hence $\partial(f) \ne 0$.
- If $z = b_{-M}^i$ is odd, write $f = f_0 + f_1 z$ with $f_0, f_1 \in \mathcal{F}'$ and $f_1 \ne 0$. Since $\partial$ is an even derivation, $\partial(f) = \partial(f_0) + \partial(f_1) z + M f_1 z'$. Neither $\partial(f_0)$ nor $\partial(f_1) z$ involves $z'$, and $\mathcal{F}_{\mathrm{R}}$ is free over the subalgebra without $z'$ with basis $\{1, z'\}$. Since $M f_1 \ne 0$, we conclude $\partial(f) \ne 0$.

In both cases $\partial(f) \ne 0$. Hence $\ker(\partial) = \mathcal{F}_{\mathrm{R}, 0}$. $\square$

**Deduction of Theorem 3 (including the Ramond basic spinor $\lambda = ()$).** By Lemma 3.1, for every $r \ge 1$ and every massive level $N \ge 1$, $\partial(\mathcal{F}_{\mathrm{R}, N}) \subset \mathcal{F}_{\mathrm{R}, N+1}$ is an $\mathrm{Sp}(2r)$-submodule isomorphic to $\mathcal{F}_{\mathrm{R}, N}$. By complete reducibility of finite-dimensional $\mathrm{Sp}(2r)$-representations and (12), for **every** dominant weight $\lambda$ of $\mathrm{SO}(2r + 1)$ — **explicitly including the basic spinor $\lambda = ()$** (whose formal $N = 0$ term $\tfrac{1}{2}$ sits in $\mathcal{F}_{\mathrm{R}, 0} = \ker(\partial)$ and is excluded from the massive levels $N \ge 1$, while on all massive levels $N \ge 1$ the map $\partial|_{\mathcal{F}_{\mathrm{R}, N}}$ is uniformly injective for all $r \ge 1$) — we have
$$m_D^{\mathrm{R}}(\lambda, N + 1) = \frac{1}{2} \dim_{\mathbb{C}} \mathrm{Hom}_{\mathrm{Sp}(2r)}\!\big(V_\lambda^{\mathrm{Sp}(2r)},\, \mathcal{F}_{\mathrm{R}, N+1}\big) \ge \frac{1}{2} \dim_{\mathbb{C}} \mathrm{Hom}_{\mathrm{Sp}(2r)}\!\big(V_\lambda^{\mathrm{Sp}(2r)},\, \mathcal{F}_{\mathrm{R}, N}\big) = m_D^{\mathrm{R}}(\lambda, N)$$
for every $N \ge 1$. Since $N_0^{\mathrm{R}}(\lambda) < \infty$ (with $N_0^{\mathrm{R}}(()) = 2$), it follows immediately that $m_D^{\mathrm{R}}(\lambda, N) \ge m_D^{\mathrm{R}}(\lambda, N_0^{\mathrm{R}}(\lambda)) \ge 1$ for all $N \ge N_0^{\mathrm{R}}(\lambda)$, so $G_D^{\mathrm{R}}(\lambda) = \emptyset$. This completes the proof of Theorem 3. $\square$

---

## 4. Proof of Corollary 1 ($D = 10$ Specialization)

**Physical identification at $D = 10$ ($r = 4$).** In light-cone quantization of the critical $D = 10$ open superstring, the $D - 2 = 8$ transverse coordinates carry the vector representation $V_8$ of the transverse rotation group $\mathrm{SO}(8) \subset \mathrm{SO}(9)$ (with double cover $\mathrm{Spin}(8) \subset \mathrm{Spin}(9)$). Because $\mathrm{Spin}(8)$ and $\mathrm{Spin}(9)$ share a common maximal torus $\widetilde{T}$ of rank $4$, any $\tilde{g} \in \widetilde{T}$ represented by angles $(\theta_1, \dots, \theta_4)$ projects to $g = \pi(\tilde{g}) \in \mathrm{SO}(8) \subset \mathrm{SO}(9)$ acting on $V_9 = V_8 \oplus \mathbb{R}$ with eigenvalues $x_a^{\pm 1} = e^{\pm i\theta_a}$ on $V_8$ and eigenvalue $1$ on $\mathbb{R}$, so $\det_{V_8}(1 \pm t g) = \det_{V_9}(1 \pm t g)/(1 \pm t)$. By Lorentz invariance of the $D = 10$ light-cone open superstring, every massive level $N \ge 1$ carries a representation of the massive little group $\mathrm{SO}(9)$ (in the NS sector) or $\mathrm{Spin}(9)$ (in the R sector), whose character is uniquely determined by its restriction to $\widetilde{T}$.

- *GSO-projected NS light-cone trace.* The light-cone NS Fock space $\mathcal{H}_{\mathrm{NS}}$ is generated from the $\mathrm{SO}(8)$-invariant vacuum $|0\rangle_{\mathrm{NS}}$ by commuting bosonic oscillators $\alpha_{-m}^i \in V_8$ ($m \ge 1$, contributing $u^{2m}$ to $u^{2L_0^{\perp}}$ and $0$ to the worldsheet fermion number $F_{\mathrm{NS}}$) and anticommuting half-integer fermionic oscillators $b_{-(m-1/2)}^i \in V_8$ ($m \ge 1$, contributing $u^{2m-1}$ to $u^{2L_0^{\perp}}$ and $+1$ to $F_{\mathrm{NS}}$), with mass level $N = L_0^{\perp} - \tfrac{1}{2}$ (so $2L_0^{\perp} = 2N + 1$). Thus
  $$\operatorname{Tr}_{\mathcal{H}_{\mathrm{NS}}}\!\big(u^{2L_0^{\perp}} g\big) = \prod_{m \ge 1} \frac{\det_{V_8}(1 + u^{2m-1} g)}{\det_{V_8}(1 - u^{2m} g)} = Z_{\mathrm{NS}}^+(u, g), \qquad \operatorname{Tr}_{\mathcal{H}_{\mathrm{NS}}}\!\big((-1)^{F_{\mathrm{NS}}} u^{2L_0^{\perp}} g\big) = Z_{\mathrm{NS}}^+(-u, g).$$
  Applying the NS GSO projector $P_{\mathrm{GSO}}^{\mathrm{NS}} = \tfrac{1}{2}(1 - (-1)^{F_{\mathrm{NS}}})$ (which removes the tachyon and retains odd fermion number) yields $\operatorname{Tr}_{\mathcal{H}_{\mathrm{NS}}}(P_{\mathrm{GSO}}^{\mathrm{NS}} u^{2L_0^{\perp}} g) = \tfrac{1}{2}(Z_{\mathrm{NS}}^+(u, g) - Z_{\mathrm{NS}}^+(-u, g)) = \sum_{N \ge 0} H_N^{\mathrm{NS}}(g)\, u^{2N+1}$, matching the odd powers of $u$ in $Z_{\mathrm{NS}}^+(u, g)$.
- *GSO-projected Ramond light-cone trace.* The light-cone Ramond Fock space factorizes as $\mathcal{H}_{\mathrm{R}} = S \otimes \mathcal{F}_{\mathrm{R}}^{\perp}$, where $S = S_+ \oplus S_-$ is the $16$-dimensional $\mathrm{Cl}(8)$ Dirac spinor generated by the fermionic zero modes $d_0^i$ ($i = 1, \dots, 8$), split by the chirality operator $\bar{\Gamma}$ ($\bar{\Gamma}|_{S_\pm} = \pm 1$), and $\mathcal{F}_{\mathrm{R}}^{\perp}$ is generated by commuting bosonic oscillators $\alpha_{-m}^i \in V_8$ and anticommuting integer-moded fermionic oscillators $d_{-m}^i \in V_8$ ($m \ge 1$), each of level $q$-degree $m$, with oscillator fermion number $F_{\mathrm{osc}}$ counting the $d_{-m}^i$. On $\widetilde{T}$, $\operatorname{Tr}_S(\tilde{g}) = \prod_{a=1}^4 (x_a^{1/2} + x_a^{-1/2}) = \Delta(\tilde{g})$ and $\operatorname{Tr}_S(\bar{\Gamma}\tilde{g}) = \prod_{a=1}^4 (x_a^{1/2} - x_a^{-1/2})$. For the positive-mode oscillators, the unweighted trace is $\operatorname{Tr}_{\mathcal{F}_{\mathrm{R}}^{\perp}}(q^{L_0^{\perp}} g) = \prod_{m \ge 1} \det_{V_8}(1 + q^m g) / \det_{V_8}(1 - q^m g)$, whereas the signed trace cancels identically mode by mode because each $d_{-m}^i$ has the same $q$-degree $m$ and $\mathrm{SO}(8)$-representation $V_8$ as $\alpha_{-m}^i$:
  $$\operatorname{Tr}_{\mathcal{F}_{\mathrm{R}}^{\perp}}\!\big((-1)^{F_{\mathrm{osc}}} q^{L_0^{\perp}} g\big) = \prod_{m \ge 1} \frac{\det_{V_8}(1 - q^m g)}{\det_{V_8}(1 - q^m g)} = 1.$$
  Applying the Ramond GSO projector $P_{\mathrm{GSO}}^{\mathrm{R}} = \tfrac{1}{2}(1 + \epsilon \bar{\Gamma}(-1)^{F_{\mathrm{osc}}})$ (for either chirality choice $\epsilon \in \{+1, -1\}$) therefore gives
  $$\operatorname{Tr}_{\mathcal{H}_{\mathrm{R}}}\!\big(P_{\mathrm{GSO}}^{\mathrm{R}} q^{L_0^{\perp}} \tilde{g}\big) = \frac{1}{2}\Delta(\tilde{g}) \prod_{m \ge 1} \frac{1 - q^m}{1 + q^m} \cdot \frac{\det_{V_9}(1 + q^m g)}{\det_{V_9}(1 - q^m g)} + \frac{\epsilon}{2}\prod_{a=1}^4 (x_a^{1/2} - x_a^{-1/2}) = Z_{\mathrm{R}}^+(q, \tilde{g}) + \frac{\epsilon}{2}\prod_{a=1}^4 (x_a^{1/2} - x_a^{-1/2}).$$
  The chirality-dependent term is confined purely to grade $q^0$ (where it combines with $\tfrac{1}{2}\Delta(\tilde{g})$ to yield the $8$-dimensional massless $\mathrm{Spin}(8)$ Weyl spinor character $\chi_{S_\epsilon}^{\mathrm{Spin}(8)}(\tilde{g})$). At every massive level $N \ge 1$, the $[q^N]$ coefficient of the GSO-projected Ramond trace is therefore exactly $[q^N] Z_{\mathrm{R}}^+(q, \tilde{g}) = H_N^{\mathrm{R}}(\tilde{g})$, explaining the prefactor $\tfrac{1}{2}$ for all positive levels independently of $\epsilon$.

**Specialization of Theorems 2 and 3.** Set $r = 4$ ($D = 2r + 2 = 10$). By Theorem 2(2), the dominant weights $\lambda$ of $\mathrm{SO}(9)$ with nonempty NS gap set are precisely:
- single rows $(k)$ ($k \ge 1$), since $r = 4 \ge 2$;
- odd single columns $(1^h)$ with $3 \le h \le 4$, which forces $h = 3$, i.e., the 3-form $\lambda = (1, 1, 1)$ (for which $E(4, (1^3)) = 3$, so $N_0^{\mathrm{NS}}((1^3)) = 1$, $m_{10}^{\mathrm{NS}}((1^3), 2) = 0$, and $m_{10}^{\mathrm{NS}}((1^3), N) \ge 1$ for all $N \ge 3$).

For the scalar $()$, we have $G_{10}^{\mathrm{NS}}(()) = \emptyset$ since $r = 4 \in \{2, 4\}$, with $N_0^{\mathrm{NS}}(()) = 3$ and $m_{10}^{\mathrm{NS}}((), 3) = m_{10}^{\mathrm{NS}}((), 4) = 1$ by Lemma 2.1(2). All other dominant weights of $\mathrm{SO}(9)$ (even columns $(1^2), (1^4)$, multi-row multi-column rectangles $(k^h)$ with $2 \le h \le 4, k \ge 2$, and all non-rectangular weights) likewise have $G_{10}^{\mathrm{NS}}(\lambda) = \emptyset$. Part 2 is the $r = 4$ case of Theorem 3. $\square$
