# How the Lean proof follows the written proof

`proof.md` holds the written proof. All 14 compared theorems are proved in the library, and none assumes a
cited result. This file says where the Lean argument takes another route. It then names, for each step of the
text, the Lean theorem that proves it or stands in its place.

Names below have the prefix `OpenSuperstringRowOddColumnGap.`, and files lie in the folder
`OpenSuperstringRowOddColumnGap/`. Throughout, `r ≥ 1` and `λ` is weakly decreasing (`Antitone lam`), unless
a row says otherwise. The results on the Fock superalgebra hold for every `r`.

## Notation

- `T r` is the ring of Laurent polynomials in `x_a^(1/2)`, and `A1` the ring of Laurent polynomials in one
  variable. `ev t g` is the coefficient of `x^t` in a power series `g` over `A1`, itself a power series in `X`.
- `F1 b s` is `∏_{m ≥ 1} (1 + X^(b+s(m-1)) x)(1 + X^(b+s(m-1)) x⁻¹) / ((1 - X^(sm) x)(1 - X^(sm) x⁻¹))`. For
  `b = 1`, `s = 2` it is `F_NS(u, x)` with `X = u`. For `b = s = 1` it is one factor of equation (10), with
  `X = q`. `tot` is the value at `x = 1`.
- `ell r λ` lists `L_1, ..., L_r` in increasing order, and `shifted 2 λ` lists the numbers
  `2(λ_a + r - a + 1)` in increasing order.
- `Dm a k` and `Dp a k` count the pairs `i < j` with `a_j - a_i = 2k` and with `a_i + a_j = 2k`.
- `alphaT = 2r - Asum` and `betaT = 2r - Bsum`, so a bound `Asum ≤ 2r` says that `α̃ ≥ 0`.
- The Weyl denominator enters as `e^ρ` times `weylDen r`, which is a determinant (`weylDen_eq_det`).
- `gprod A B` is `∏_{m ≥ 1} (1 + X^m)^(A m) / (1 - X^m)^(B m)`.

## Where the Lean proof differs

1. **Formal power series only.** The text works with convergent series for `0 < |u| < 1` and returns to formal
   series at the end. Lean works with formal power series from the start. The shift `x ↦ u² x`, which has no
   meaning for formal series over Laurent polynomials, is replaced by the relation `Sh` between two series, and
   the limit at `x = 1` by congruences modulo powers of `X`. Quotients are compared in the fraction field `KK`
   of the power series ring.
2. **Both sectors at once.** The one-variable factor, the column operations, the Cauchy determinant and the
   counts are proved for the two sectors together, with a parity `o` that is `1` in the Neveu-Schwarz sector
   and `0` in the Ramond sector after `q = X²`.
3. **Column operations.** Lean does not add up columns of (1). It writes the Weyl denominator from the start as
   a determinant whose columns are already added up. This is possible because Vandermonde's determinant holds
   for every family of monic polynomials.
4. **No injection of colored partitions.** For Lemma 2.1 the text injects `C_r(n-1)` into `C_r(n)` and gives
   partitions outside the image. Lean proves a statement about coefficients: if `A 1 + B 1 = 0` and `A m + B m`
   is weakly increasing for `m ≥ 1`, then the coefficients of `gprod A B` are weakly increasing from degree
   `1` on (`coeff_growth`). The difference of two neighbouring coefficients is a sum of nonnegative terms, one
   for each size `m`, and a positive term gives positivity (`coeff_growth_gain`). The sum of the two exponents
   at a size is the number of colors in the text, and the interlacing inequalities say that it increases.
5. **Two proofs of the growth in the Ramond sector.** The text compares `Spin(2r+1)` with `Sp(2r)` and derives
   growth from injectivity in positive degree and complete reducibility, which Mathlib lacks for `Sp(2r)`. Lean proves
   the growth in two independent ways.
   - `ramond_growth_by_derivation` follows the text, with highest weight vectors in place of irreducible
     subrepresentations. The Ramond multiplicity is half of the dimension of `highestWeightSpace r λ N`, the
     space of the highest weight vectors of degree `N` and weight `λ` for the Lie algebra `sp(2r)`. The
     derivation maps this space for `N ≥ 1` injectively into the one for `N + 1`. Item 7 says how the dimension
     is found.
   - `mR_growth`, which `ramond_law` and `open_superstring_gap_law` use, evaluates the Ramond determinant like the
     Neveu-Schwarz one. For `λ ≠ 0`, twice the multiplicity series is `2^(r-z) q^e gprod (rA r λ) (rB r λ)` for
     some `e`, where `z` is the number of the `λ_a + r - a + 1` that are at most `r`. For `λ = 0` it is
     `gprod (zA r) (zB r)`. Growth follows from the exponents. The same formula gives the occurrence of every
     weight.
6. **The kernel of the derivation.** The text looks at the largest mode that occurs in an element. Lean uses a
   lowering derivation `E` with `E D - D E = 2 · degree`, as for `sl₂`.
7. **The dimension of a space of highest weight vectors.** For equation (12) the text uses Weyl's character
   formula and complete reducibility for `Sp(2r)`. Lean uses neither. The Casimir operator of `sp(2r)` commutes
   with the raising and lowering operators (`casimir_comm`). On a vector of weight `μ` it is `μ·μ + 2ρ·μ` plus
   twice the sum of the products of a lowering and a raising operator over the positive roots (`casimir_wt`).
   Traces over the generalized eigenspaces of this operator turn each part of the character, times
   `e^ρ ∏ (1 - e^(-α))`, into an eigenvector of the Laplace operator (`lap_rootNum_mul`). For a dominant `λ` this
   leaves the coefficient of `e^λ` in the character times `∏ (1 - e^(-α))`, without the factor `e^ρ`, as the
   dimension of the space of highest weight vectors (`finrank_hw`). The hypothesis on the
   denominator is `lap_spDen`, which follows from the determinant formula `spDen_det`.

## Setup

| Written proof | Lean | Relation |
|---|---|---|
| The infinite products are well defined | `Unip.coeff_prod`, `partial_products_stable` | proved |
| `c_D(λ, n)` is the coefficient of the character of `λ` | `expansion_NS`, `expansion_R`, `character_expansion`, for every `r` | proved, with `weylNum r μ / weylDen r` for the irreducible character; Weyl's character formula itself is not formalized |
| Weyl's denominator formula for `B_r` | `weylNum_zero`; as a determinant `weylDen_eq_det` | proved |

## Section 1: the product formula

| Written proof | Lean | Relation |
|---|---|---|
| Step 1.1, the factors of the eigenvalue `1` cancel | `factor_eq` | proved, for both sectors |
| Step 1.1, `Z_NS = ∏_a F_NS(u, x_a)` | `ZNS_eq` | proved |
| Step 1.1, Laurent expansion on an annulus | `ev`, `coeff_ev` | replaced by coefficients of formal series |
| Step 1.1, `f_(-k) = f_k` | `ev_neg_F1` | proved |
| Step 1.1, `x^l` occurs in the numerator of `μ` only for `μ = λ`, with coefficient `1` | `weylNum_coeff` | proved, for weakly decreasing vectors of nonnegative integers |
| Step 1.1, equation (1) | `evT_mul_det`, `evT_den`, `MNS_eq_det` | replaced: Lean proves the determinant formula with the columns already added up |
| Step 1.2, the quotient `F_NS(u, u² x) / F_NS(u, x)` away from `x = -u⁻¹` and extension after clearing denominators | `sh_products` | replaced by a relation between two products of the half products of `F` |
| Step 1.2, equation (2) | `F1_relations` | replaced: two relations with an auxiliary sequence, from which the proof of `ns_closed` derives (2) for `k ≥ 1` |
| Step 1.2, equation (3) | `ns_closed` | proved for the indices `k ≥ 1`; `k = 0` is trivial, and `ev_neg_F1` gives the negative indices |
| Step 1.2, the telescoping sum and its limit | `ns_partial_sum`, `exists_tail`, `ns_const` | proved, with congruences modulo powers of `X` for the limit |
| Step 1.2, `C_0(u)` as a product | `tot_F1` | proved |
| Step 1.2, equation (4) | `gNS_closed` | proved for every integer `k` |
| Step 1.3, cumulative sums of columns | `det_monic`, `spoly_monic`, `rowOf_spoly`, `psi_eq`, `telescope` | proved, through the choice of the monic polynomials |
| Step 1.3, the rational identity with `X_a` and `Z_c` | `closed_step`, `psi_gNS` | proved, multiplied out |
| Step 1.3, Cauchy's determinant | `det_cauchy` | proved over any field, for distinct `z_c` and nonzero `x_a + z_c` |
| Step 1.3, the factors `X_a - X_b`, `Z_c - Z_d`, `X_a + Z_c` | `uu_pair`, `uu_max` | proved |
| Step 1.3, equation (5) and the exponent (6) | `det_product`, `det_infProd` | proved, multiplied out; (6) enters as the hypothesis `hE`, which `exponent_NS` supplies |
| Step 1.3, item 2, the exponents `α_m` | `Ncount_count`, `cross_row`, `crossProd_eq` | proved |
| Step 1.3, item 3, the exponents `β_k` and `C(r, k)` | `pairProd_eq`, `Dm_col`, `Dp_col`, `Ccount_count`, `column_eq` | proved |
| Step 1.3, both sides of (5) are holomorphic | none needed | replaced: all identities are between formal series |
| Step 1.4, `Ẽ(r, λ) = E(r, λ)` | `exponent_NS`, from `exponent_split` and `row_sum` | proved, row by row with the increments of the text; the case `λ = 0` is not separated |
| Lemma 1.1 | `alpha_raw`, `Asum_le` | proved: `α_m ≥ 0`, with equality exactly for `λ = 0` and `m = 1`, and `α̃_m ≥ 0`, all for `m ≥ 1` |
| Lemma 1.2, bound for `D_-` | `Dm_succ_le`, `Dm_add_card` | proved; the case of equality is replaced by a sharper bound when some indices are not the upper end of a pair |
| Lemma 1.2, bound for `D_+` | `Dp_le_half`, `Dp_le` | the bound `⌊k/2⌋` is proved; `⌊r/2⌋` is replaced by the weaker `r`, which is enough |
| Lemma 1.2, parts 1 and 2 | `beta_raw`, `total_lt`, `Bsum_le` | proved: `β_k ≥ 0` for `k ≥ 1`, `β_k ≥ 1` for `k ≥ 2` and for `k ∈ 𝓛*`, and `β̃_k ≥ 0` for `k ≥ 1` |
| Lemma 1.2, part 3 | `parts_count`, `Dp_one`, `Bsum_one`, `betaT_one` | proved, for `λ ≠ 0` |
| Lemma 1.2, part 4 | `betaT_two` | proved |
| Step 1.5, cancellation of `1 - u^(L_a)` | `star_prod` | proved |
| Theorem 1, both formulas | `MNS_eq`, `ns_factorization`, `ns_scalar_factorization` | proved |
| Step 1.6, item 1 | `Asum_zero`, `alphaT_zero_one`, `alphaT_zero_small`, `alphaT_zero_large` | proved |
| Step 1.6, item 2 | `Dm_ell_zero`, `Dp_ell_zero`, `Bsum_zero`, `betaT_zero_one`, `betaT_zero_small`, `betaT_zero_middle`, `betaT_zero_large` | proved |
| Step 1.6, item 3, interlacing | `interlacing` | proved, for `k ≥ 2` |
| End of Section 1, the shift by `u^E` for `λ ≠ 0` | `cNS_eq`, `pc_zero` | proved, with zero coefficients below degree `E` and coefficient `1` at degree `E` |
| End of Section 1, `c_D(λ, n) ≥ 0` | `nonneg_c`, `cNS_zero_nonneg`, `ns_nonneg` | proved, for `n ≥ 0` if `λ ≠ 0` and for `n ≥ 2` if `λ = 0` |

## Section 2: the Neveu-Schwarz gap sets

| Written proof | Lean | Relation |
|---|---|---|
| For `λ ≠ 0`, `c_D(λ, n)` is positive exactly if `n - E` is a sum of allowed parts | `choose_le_gprod`, `part_le_gprod`, `two_sizes_le_gprod`, `coeff_gprod_le_two` | replaced by lower bounds for the parts that are used, and by the exact coefficients of degree at most `2` if no part has size `2` |
| `N_0(λ) < ∞`, since `α̃_m = 2r` for large `m` | `alphaT_large`, `occurs` | replaced: some `m ≥ 1` has `α̃_m ≥ 1`, which is enough; `occurs` is for `λ ≠ 0` |
| Section 2.1 | `growth_one`, `gapSet_growth`, `gap_two_parts` | proved |
| Equation (7) | `growth_two` | proved for every `λ ≠ 0`, not only for rectangles |
| Equation (8) | `alphaT_rect` | proved, for `k ≥ 1` and `1 ≤ h ≤ r` |
| Case (a) | `gap_rect`, with `alphaT_rect_two` | proved |
| Case (b), `E = 2m` | `leadExp_col` | proved for every `h ≤ r` |
| Case (b) | `gap_even_col`, with `alphaT_rect_two` | proved |
| Cases (c) and (d), the first level and the vanishing | `leadExp_row`, `leadExp_col`, `pc_low`, `gap_one` | proved |
| Cases (c) and (d), rows with `r = 1` and `k ≥ 2` | `gap_row_one` | proved: the gap set is empty |
| Cases (c) and (d), `β̃_3 ≥ 1` in six cases | `betaT_three`, `betaT_three_row`, `betaT_three_col` | proved, with one criterion for all ranks; the sharper values that the text finds in some cases are not stated |
| Cases (c) and (d), the cofactor `u^E A(u)` with `A(0) = 1` and positivity at `E + 2s` for `s ≥ 2` | `pc_even`, `mNS_odd`, `gap_one` | replaced by a direct lower bound of `1` at degree `2s` in the product before the shift, using `s = 2i + 3j` and `β̃₂, β̃₃ ≥ 1` |
| Cases (c) and (d), conclusion | `gap_row`, `gap_odd_col_full` | proved |
| Lemma 2.1, part 1, the injection `Φ`, equation (9) and the conditions (I1) to (I3) | `sizes_one`, `sizes_mono`, `coeff_growth` | replaced, see item 4 above |
| Lemma 2.1, part 1, the values and the inequality | `cNS_zero_zero`, `cNS_zero_one`, `cNS_zero_nonneg` | proved |
| Lemma 2.1, part 2 | `cNS_low`, `low_one` to `low_five`, `levels_one` to `levels_five` | proved; Lean computes the series up to degree `9`, the text up to degree `10` |
| Lemma 2.1, part 3, case A | `gain_pair` in `scalar_tail` | replaced: the gain at the sizes `2a + 1` and `2a + 2` |
| Lemma 2.1, part 3, case B | `gain_two` in `scalar_tail` | replaced: the gain from two parts of size `6` |
| Lemma 2.1, part 3, case C | `gain_two` for `r = 1`, `gain_step` for `r ≥ 2`, in `scalar_tail` | replaced: two parts of size `5`, and more colors at size `7` than at size `6` |
| Lemma 2.1, part 4 | `scalar_gap` | proved, with the first level `min(r, 3)` |
| The case list is exhaustive | `trichotomy` | proved |
| The massless level (from `target.md`) | `level_zero`, `vector_massive`, `massive_same` | proved |

## Section 3: the Ramond sector

| Written proof | Lean | Relation |
|---|---|---|
| Equation (10) | `ZR2_eq` | proved, for `2 Z_R` |
| Step 3.1, the denominators of `B_r` and `C_r` | `spinor_weylDen`, `spDen_det` | proved: the first theorem is the identity between the products over the positive roots, up to a monomial; the second writes `e^ρ` times the product for `C_r` as a determinant |
| Step 3.1, equation (11) | `mR2_eq_coeff` | replaced: twice the Ramond multiplicity is the coefficient of `e^λ` in the character of degree `N` times the product of `1 - e^(-α)` over the positive roots of `sp(2r)` |
| Step 3.1, the graded character of the Fock superalgebra | `coeff_ramond`, `finrank_wt` | proved: the coefficient of `q^N` in the product is the sum of `e^μ` over the weights `μ` of the basis vectors of degree `N`, and the dimension of a weight space is the number of basis vectors in it |
| Step 3.1, equation (12) | `mR_eq_finrank`, from `finrank_hw`, `casimir_comm`, `casimir_wt` and `lap_spDen` | replaced: for every `N ≥ 0`, with the dimension of the space of highest weight vectors in place of that of `Hom`, see item 7 above |
| No counterpart in the text | `ramond_det`, `ramond_formula`, `ramond_zero_formula` | the product formula of item 5 above |
| Step 3.1, the multiplicities are even | `even_coeff`, `even_mR2` | proved, for `N ≥ 1` |
| Step 3.1, `m_R(λ, N)` is a natural number | `mR2_nonneg`, `mR_nat` | proved, for `N ≥ 1` |
| Step 3.1, the basic spinor | `ramond_zero` | replaced: twice the multiplicity is `0` at level `1` and positive at level `2`; the text finds that the multiplicity at level `2` is `1` |
| Step 3.1, the highest weight vector `v_λ` in a tensor power | `ramond_nonzero`, `mR_occurs` | replaced: the product formula shows that the weight occurs; the bound `n(n+1)/2` for the first level is not stated in Lean |
| Step 3.2, the derivation exists | `isModeShift_modeShift` | proved |
| Step 3.2, it is unique | `Leib.ext`, `ramond_derivation` | proved |
| Step 3.2, it raises the degree by one | `deg_comm` | proved, as a commutator with the degree operator |
| Step 3.2, it commutes with `Sp(2r)` | `ramond_derivation`; for the Lie algebra `shift_act` | proved for every matrix that acts on the upper indices, the same for all modes and both kinds of generators |
| Lemma 3.1 | `eq_zero_of_deg`, `kernel_modeShift`, `degPart_zero` | proved, by the argument of item 6 above |
| Deduction of growth from the derivation | `shift_highestWeightSpace`, `shift_injOn`, `growth_of_shift`, `ramond_growth_by_derivation` | proved, for `N ≥ 1`, with highest weight vectors and so without complete reducibility |
| No counterpart in the text | `ramond_gprod_growth`, `z_mono`, `coeff_growth`, `mR_growth` | the second proof of the growth, from the product formula |
| No gaps | `gapSet_growth`, `ramond_law` | proved |

## Section 4: `D = 10`

| Written proof | Lean | Relation |
|---|---|---|
| Physical identification on the common torus | `nsFactor_eq`, `rFactor_eq`, `ZNS_eq`, `ZR2_eq` | replaced by formal cancellation of the eigenvalue `1` and separation of the four torus variables at `r = 4` |
| GSO projection of the two light-cone traces | `mNS`, `mR` (definitions) | Lean takes the odd degrees `2N+1` in the Neveu-Schwarz sector and halves the doubled Ramond multiplicities, using `N ≥ 1` for the Ramond gap law. The physical projectors and the chirality correction at `q^0` are outside the formalization. |
| Corollary 1, specialization of Theorems 2 and 3 | `critical_dimension_law` | proved, from `open_superstring_gap_law`, `gap_odd_col_full`, `scalar_gap` and `levels_four` |
