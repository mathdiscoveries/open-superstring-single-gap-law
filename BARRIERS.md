# Formalization status

**Compared theorems still open: 0 of 14. External hypotheses: 0.**

All 14 compared theorems are proved in the library without `sorry` and without `native_decide`. The axioms used
are among `propext`, `Classical.choice` and `Quot.sound`. The `sorry` placeholders in `Challenge.lean` are the
statements for the comparison.

| Compared theorem | Status | Module |
|---|---|---|
| `open_superstring_gap_law` | proved | `Main.lean`, from `NSGaps.lean` and `RamondLaw.lean` |
| `ns_factorization` | proved | `Main.lean`, from `NSFormula.lean` and `NSWeights.lean` |
| `ns_scalar_factorization` | proved | `Main.lean`, from `NSFormula.lean` and `ScalarExp.lean` |
| `ns_nonneg` | proved | `Main.lean`, from `Scalar.lean` and `NSWeights.lean` |
| `ns_massless_level` | proved | `Main.lean`, from `NSGaps.lean` |
| `ns_gap_classification` | proved | `Main.lean`, from `NSGaps.lean` |
| `ns_growth` | proved | `Main.lean`, from `NSGaps.lean` |
| `ns_scalar_levels` | proved | `Main.lean`, from `Scalar.lean` |
| `ramond_law` | proved | `Main.lean`, from `RamondLaw.lean` |
| `ramond_derivation` | proved | `ModeKernel.lean`, from `ModeShift.lean` |
| `ramond_growth_by_derivation` | proved | `HighestWeightSpace.lean`, from `HighestWeight.lean` and `FockCharacter.lean` and `ModeKernel.lean` |
| `critical_dimension_law` | proved | `Main.lean`, from `NSGaps.lean` and `RamondLaw.lean` |
| `character_expansion` | proved | `Main.lean`, from `Expansion.lean` |
| `partial_products_stable` | proved | `Main.lean`, from `Products.lean` and `SeriesDet.lean` |

## Not formalized

- **Weyl's character formula.** Mathlib does not have it. No theorem here assumes it. It is needed to read the
  quotient of the Weyl numerator for a weight by the Weyl denominator as the character of an irreducible
  representation. The Lean proves that the numerator for the weight 0 is the denominator, and that the
  multiplicities are the coefficients of the expansion in these numerators.
- **Complete reducibility for Sp(2r).** No theorem here assumes it. For a weakly decreasing λ the Lean proves
  that the Ramond multiplicity is half of the dimension of the space of highest weight vectors of weight λ for
  the Lie algebra sp(2r). That this dimension is the multiplicity of an irreducible representation of Sp(2r) is
  not formalized.
- **The bound n(n+1)/2** with n = |λ| for the first Ramond level of λ ≠ 0. The Lean proof derives the occurrence
  of every weight from a product formula for the Ramond multiplicities instead.
- **The injection of colored partitions** in Lemma 2.1 of the written proof. The Lean proof uses a growth lemma
  for the coefficients of a product instead.
- **Convergence of the series** for complex numbers u and q. All identities are between formal power series.
- **The physical reading.** That for D = 10 the two series, after the projection and at the massive levels, count
  the states of the open superstring is background and not a formal statement.
- **The comparison with earlier work.** All the following comparisons lie outside the formal proof.
  In ten dimensions Basile and Markou (§4.3) exclude depth one for rows and forms before the NS projection.
  In the projected series the gap remains for rows and the three-form. Georgoudis et al. (§6.1) give an
  empirical support rule for SO(9) at levels n ≥ 3 with the symmetric tensor (n) as the exception at n.
  Curtright's review (§III) describes the signed sums from work with Thorn and with Ghandour and Thorn.
  Their leading terms are products. For the scalar the review identifies the product as the large-D limit.
  At rank one Lüst et al. give signed double sums for integer spins of SO(3) before the NS projection
  (2.28) and for half-integer spins of Spin(3) with twice the Ramond multiplicities (2.45).
  See the [full source list](README.md#prior-work-and-antecedents) and [search log](sources/litsearch.md).

`sources/lean-proof.md` lists the steps of the written proof with the Lean theorems that prove or replace them.
