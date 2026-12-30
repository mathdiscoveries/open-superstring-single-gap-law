# Open Superstring Single-Gap Law (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

This package proves in Lean 4 which irreducible characters are missing at some level after their first
appearance in the light-cone character series of the open superstring.

## The setting

Let D = 2r + 2 with r ≥ 1. The Neveu-Schwarz series is a power series in u whose coefficients are integer
combinations of characters of SO(2r+1), and level N ≥ 0 is the coefficient of u^(2N+1). The Ramond series is
a power series in q. Its massive levels are the N ≥ 1, where the coefficients are characters of Spin(2r+1).
Its excluded constant coefficient is half of the Spin(2r+1) spinor character Δ. A weight λ is a weakly
decreasing vector of r natural numbers. It stands for the irreducible character of highest weight λ in the
Neveu-Schwarz sector and of highest weight λ + (1/2, ..., 1/2) in the Ramond sector. If N₀ is the first level
with positive multiplicity, the gap set is the set of all d ≥ 0 for which the multiplicity at level N₀ + d is
zero.

The Neveu-Schwarz series is taken before the GSO projection, so it also has even powers of u. The projection
keeps the odd powers, and only these enter the levels. For D = 10 the odd powers of u in the Neveu-Schwarz
series and, at the massive levels N ≥ 1, the Ramond series are the character series of the open superstring after
the projection. For the other D they are a formal family of characters, and nothing is claimed about a consistent string theory.

## Scope and Verified Claims

The library proves all **14 of 14** compared theorems, without `native_decide` and without an external
hypothesis. The library proofs contain no `sorry` and use only the axioms `propext`, `Classical.choice` and
`Quot.sound`. `Challenge.lean` holds the same statements with placeholders for the proofs.

1. `open_superstring_gap_law`: For r ≥ 1, D = 2r + 2 and a weakly decreasing λ of r natural numbers: in the Neveu-Schwarz sector (levels N ≥ 0) λ occurs, and its gap set is empty or {1}. It is {1} exactly if λ is a row (k) with k ≥ 1 (and k = 1 if r = 1), a column (1^h) with h odd and 3 ≤ h ≤ r, or the scalar with r not 2 or 4. In the Ramond sector (levels N ≥ 1) the weight λ + (1/2, ..., 1/2) occurs, its multiplicity is weakly increasing, and its gap set is empty.
2. `ns_factorization`: For r ≥ 1, D = 2r + 2 and a weakly decreasing λ of r natural numbers that is not zero: the Neveu-Schwarz multiplicity series is u^E(r,λ) times the product over m ≥ 1 of (1 + u^(2m-1))^(α̃_m) divided by the product over k ≥ 1 of (1 - u^(2k))^(β̃_k). All these exponents are nonnegative, β̃_1 = d(λ) - 1 with d(λ) the number of distinct nonzero parts, and β̃_2 ≥ 1.
3. `ns_scalar_factorization`: For r ≥ 1 the Neveu-Schwarz multiplicity series of the scalar is (1 - u) times the product over m ≥ 1 of (1 + u^(2m-1))^(α̃_m) divided by the product over k ≥ 1 of (1 - u^(2k))^(β̃_k), with the exponents for λ = 0. They are given in closed form, are nonnegative, satisfy α̃_1 = β̃_1 = 0, and satisfy α̃_k ≤ β̃_k ≤ α̃_(k+1) for k ≥ 2.
4. `ns_nonneg`: For r ≥ 1, D = 2r + 2 and a weakly decreasing λ of r natural numbers: the coefficient of u^n in the Neveu-Schwarz multiplicity series is nonnegative for n ≥ 2, and for every n ≥ 0 if λ is not zero. So the multiplicities at the levels N ≥ 1 are nonnegative.
5. `ns_massless_level`: For r ≥ 1, D = 2r + 2 and a weakly decreasing λ of r natural numbers: the Neveu-Schwarz multiplicity at level 0 is -1 for the scalar, 1 for the vector (1) and 0 for every other λ. If only the levels N ≥ 1 count, the vector first occurs at level 2 and has no gap, and for every other λ the first level and the gap set do not change.
6. `ns_gap_classification`: For r ≥ 1: every weakly decreasing λ is zero, a rectangle (k^h) with k ≥ 1 and 1 ≤ h ≤ r, or has at least two distinct nonzero parts. The theorem gives the Neveu-Schwarz gap set in each case, and the first level min(r, 3) of the scalar. The gap set is empty for rectangles with k ≥ 2 and 2 ≤ h ≤ r and for every λ with at least two distinct nonzero parts.
7. `ns_growth`: For r ≥ 1, D = 2r + 2 and a weakly decreasing λ of r natural numbers: if λ has at least two distinct nonzero parts, the Neveu-Schwarz multiplicity is weakly increasing in the level N ≥ 0. If λ is not zero, the multiplicity at level N + 2 is at least that at level N, for every N ≥ 0.
8. `ns_scalar_levels`: For r ≥ 1 and the scalar: the coefficients of u^0 and u^1 in the Neveu-Schwarz multiplicity series are 1 and -1, and those of u^n with n ≥ 2 are nonnegative. The theorem gives the multiplicities at the levels 1 to 4 for r = 1, 2, 3, 4 and for all r ≥ 5, and says that they are at least 1 at every level N ≥ 5.
9. `ramond_law`: For r ≥ 1, D = 2r + 2 and a weakly decreasing λ of r natural numbers: the Ramond multiplicity of λ + (1/2, ..., 1/2) is a natural number at every level N ≥ 1 and weakly increasing in N ≥ 1. The weight occurs at some level N ≥ 1, the first one is 2 if λ = 0, and the gap set is empty.
10. `ramond_derivation`: For every r ≥ 0: the free graded-commutative algebra over the complex numbers on even generators a and odd generators b, with modes n ≥ 1 and 2r upper indices, has exactly one linear map D with the Leibniz rule that sends each generator of mode n to n times the generator of mode n + 1 with the same index. Its kernel is the constants. It commutes with every algebra endomorphism that acts on the upper indices by one matrix, the same for all modes and both kinds of generators.
11. `ramond_growth_by_derivation`: For every r ≥ 0 and a weakly decreasing λ of r natural numbers: at every level N ≥ 0 the highest weight vectors of degree N and weight λ for the Lie algebra sp(2r), in the same graded-commutative algebra, form a finite-dimensional space, and the Ramond multiplicity of λ + (1/2, ..., 1/2) is half of its dimension. A linear map D as in the previous entry exists, and every such D maps this space for N ≥ 1 injectively into the one for N + 1. Therefore the Ramond multiplicity is weakly increasing in N ≥ 1.
12. `critical_dimension_law`: For D = 10 and a weakly decreasing λ of 4 natural numbers: the Neveu-Schwarz gap set (levels N ≥ 0) is empty or {1}, and it is {1} exactly for the rows (k) with k ≥ 1 and for (1,1,1). The theorem gives the first levels of (1,1,1) and of the scalar, which are 1 and 3. The Ramond multiplicity is weakly increasing over the levels N ≥ 1, and its gap set is empty.
13. `character_expansion`: For every r ≥ 0: the Weyl numerator for the weight 0 is the Weyl denominator of B_r. In the numerator of a weakly decreasing nonnegative weight μ, a weakly decreasing nonnegative weight ν has the coefficient 1 if ν = μ and 0 otherwise. After multiplication by the denominator, the degree coefficients of the Neveu-Schwarz series and twice the Ramond series are finite sums of numerators with coefficients cNS and mR2 (= 2 mR), respectively.
14. `partial_products_stable`: For every r ≥ 0, every vector λ of r natural numbers, in any order, and K ≥ n: the coefficient of degree n of the product over 1 ≤ m ≤ K equals that of the infinite product. This holds for the Neveu-Schwarz series, for twice the Ramond series, whose products carry the spinor character as a fixed factor, and for the two products over m ≥ 1 of (1 + u^(2m-1))^max(α̃_m, 0) and of (1 - u^(2m))^max(β̃_m, 0). For r ≥ 1 and weakly decreasing λ no exponent is negative, and these two are the numerator and the denominator of the product formula.

## Files

- `Challenge.lean`: the definitions and the 14 statements, with placeholders for the proofs. `Solution.lean` exports the proofs, and `comparator.json` lists the compared theorems.
- `OpenSuperstringRowOddColumnGap/Defs.lean`: the definitions, the same as in `Challenge.lean`.
- `Products.lean`, `LowCoeff.lean`: rules for formal infinite products, and the coefficients of degree 0 and 1.
- `OneVar.lean`, `OneVarClosed.lean`: the one-variable factor of both series, the recurrence for its coefficients and their closed form.
- `Separate.lean`, `SeriesDet.lean`: the separation of the variables and the determinant formulas for the multiplicity series.
- `Cauchy.lean`, `DetProduct.lean`, `Counts.lean`, `ExponentSum.lean`: Cauchy's determinant and the determinant as a product with counted exponents.
- `Bounds.lean`, `NSFormula.lean`, `ScalarExp.lean`: the bounds for the exponents, the Neveu-Schwarz product formula, and the exponents of the scalar.
- `Growth.lean`, `GradedProduct.lean`: growth and lower bounds for the coefficients of products with nonnegative exponents.
- `NSWeights.lean`, `Scalar.lean`, `NSGaps.lean`: the Neveu-Schwarz gap sets, case by case.
- `RamondDet.lean`, `RamondExp.lean`, `RamondFormula.lean`, `RamondLaw.lean`: the Ramond product formula, integrality and growth.
- `ModeShift.lean`, `ModeKernel.lean`: the mode-shifting derivation and its kernel.
- `Expansion.lean`: the expansion of the two series in Weyl numerators.
- `Laplace.lean`, `HighestWeight.lean`: the dimension of a space of highest weight vectors from a character, with a Casimir operator and traces.
- `FockAct.lean`, `SpAction.lean`, `SpCasimir.lean`, `SpDenominator.lean`: the action of the Lie algebra sp(2r) on the graded-commutative algebra, its Casimir operator and its Weyl denominator.
- `FockBasis.lean`, `FockCharacter.lean`: the monomial basis of this algebra and the character of each degree.
- `HighestWeightSpace.lean`: the compared theorem `ramond_growth_by_derivation`.
- `Main.lean`: twelve of the compared theorems; `ramond_derivation` is in `ModeKernel.lean`, and `ramond_growth_by_derivation` in `HighestWeightSpace.lean`.
- `WrittenLemmas.lean`: three lemmas of the written proof in their own form.
- `RankOne.lean`, `Sanity.lean`: explicit values for D = 4, and 106 checks: 14 give values that satisfy the hypotheses of the compared theorems, and 92 test the 46 definitions of `Challenge.lean`, one that holds and one that fails for each.
- `Verify.lean`: prints the axioms of the 791 public theorems of the library, the 106 checks included.
- `sources/target.md`, `sources/proof.md`: the statement and the written proof. `sources/lean-proof.md` shows step by step which Lean theorem proves or replaces each part of the written proof. `sources/litsearch.md` is the literature search.

To build: `lake exe cache get`, then `lake build`. To print the axioms: `lake build OpenSuperstringRowOddColumnGap.Verify`.

## Limits

The multiplicity of an irreducible character is defined through Weyl numerators and the Weyl denominator of
B_r. That the quotient of the two is the character of an irreducible representation is Weyl's character
formula, which is not formalized here. See `BARRIERS.md`.

In the Neveu-Schwarz sector the multiplicities need not grow from one level to the next. Weak growth in steps
of one level is proved only for weights with at least two distinct nonzero parts, and in the Ramond sector for
the levels N ≥ 1.

## Prior Work and Antecedents

Part of the pattern for D = 10 was known, as the first two entries say. The search in `sources/litsearch.md`
found no earlier proof of the product formula for a fixed D, of the classification for all weights and all even D ≥ 4, or of
the growth in the Ramond sector. That is the outcome of a search and does not prove that none exists.

- Thomas Basile, Chrysoula Markou, *On the deep superstring spectrum*. [arXiv:2405.18467](https://arxiv.org/abs/2405.18467). Section 4.3 rules out depth w = 1 for one-row diagrams and p-forms in the D = 10 Neveu-Schwarz sector. In the projected series, the resulting vanishing one level after first appearance was already known for rows and odd columns. Even columns have no such gap. The theorem critical_dimension_law recovers the projected exclusions for rows and the three-form by a product argument and classifies all remaining gaps at D = 10.
- Alessandro Georgoudis, Joseph A. Minahan, Gustav Ström, Athanasios Zoumis, *The growth of SO(9) super-representations in Type II string theory*. [arXiv:2609.04107](https://arxiv.org/abs/2609.04107). Rule (6.1) says, from computed data for D = 10 and levels n ≥ 3, which representations of SO(9) are present. Its only stated exception is the symmetric tensor [n,0,0,0] at level n, which agrees with the gaps of the single rows. The rule is empirical. The single-row case of critical_dimension_law extends this exception to every n ≥ 1 in the D = 10 Neveu-Schwarz sector. In the product proof of gap_row, applying gap_one with leadExp_row gives first level n − 1 and zero multiplicity at level n. The rest of Rule (6.1) is not formalized.
- Thomas L. Curtright, Charles B. Thorn, *Symmetry patterns in the mass spectra of dual string models*. [doi:10.1016/0550-3213(86)90525-0](https://doi.org/10.1016/0550-3213%2886%2990525-0). Exact generating functions for the multiplicity of a representation at every mass level, and empirical rules. The full text was not opened; the account follows the abstract and Curtright's review, which gives such formulas as lattice sums with alternating signs.
- Thomas L. Curtright, G. I. Ghandour, Charles B. Thorn, *Spin content of string models*. [doi:10.1016/0370-2693(86)91076-2](https://doi.org/10.1016/0370-2693%2886%2991076-2). Expands the counting functions of the spinning string in supergroup characters. The full text was not opened; the account follows the abstract and Curtright's review.
- Thomas L. Curtright, Charles B. Thorn, J. Goldstone, *Spin content of the bosonic string*. [doi:10.1016/0370-2693(86)90329-1](https://doi.org/10.1016/0370-2693%2886%2990329-1). The generating function for the bosonic string, without worldsheet fermions. Only the abstract was read.
- Thomas L. Curtright, *Counting symmetry patterns in the spectra of strings*. [full text](https://web.archive.org/web/20200214100242id_/http://inspirehep.net/record/234762/files/CountingStringStates.pdf). Open review of the results of 1986. It writes the Neveu-Schwarz and Ramond distributions for SO(2N+1) and Spin(2N+1), respectively, as a prefactor times a signed sum. The leading term of each sum is a product, and for the scalar the review gives it as the distribution in the limit of large D. So a product for a single representation was known in that limit. For a fixed D the review states no product and no result about zeros, positivity or growth.
- R. J. Farmer, R. C. King, B. G. Wybourne, *Spectrum-generating functions for strings and superstrings*. [doi:10.1088/0305-4470/21/21/009](https://doi.org/10.1088/0305-4470/21/21/009). Multiplicities from series of Schur functions with modification rules for SO(D-1), and tables up to level 6. The full text was not opened; the account follows the abstract and the zbMATH review.
- J. Van der Jeugt, *Review of Spectrum-generating functions for strings and superstrings*. [Zbl 0657.17015](https://zbmath.org/4073237). The review of the paper by Farmer, King and Wybourne that the account above follows.
- Marcin Daszkiewicz, Zbigniew Hasiewicz, Zbigniew Jaskolski, *Light-cone formulation and spin spectrum of non-critical fermionic string*. [arXiv:hep-th/9902109](https://arxiv.org/abs/hep-th/9902109). A non-critical fermionic string with additional longitudinal excitations. Its multiplicities for d = 4 are an alternating double sum, without a statement about gaps. As printed, the Neveu-Schwarz sums over l and m start at 1. When both start at 0, the formula reproduces the integer spins in Fig. 1 of that paper, and for the spins 0 to 6 and through degree 30 in u it equals the Neveu-Schwarz series of this package for r = 1 times the factor of the longitudinal excitations. The published version is doi:10.1016/S0370-2693(99)00338-X.
- Marcin Daszkiewicz, Zbigniew Jaskolski, *Light-cone formulation and spin spectra of massive strings*. [arXiv:hep-th/0005097](https://arxiv.org/abs/hep-th/0005097). The light-cone formulation of a discrete series of non-critical fermionic strings. In its Section 3 the Neveu-Schwarz multiplicities for d = 4 are the alternating double sum of arXiv:hep-th/9902109 times a power of the variable and the character of a unitary representation of the super-Virasoro algebra, without a statement about gaps. In the printed NS formula the spin j and the two indices r and k start at 1. Taking j and r from 0 and k from 1, the double sum times p(t)^3 with t = u^2 agrees with the unprojected rank-one Neveu-Schwarz series for spins 0 to 6 through degree 30 in u. The published version is doi:10.1016/S0370-2693(00)00666-3.
- Davide Forcella, Amihay Hanany, Jan Troost, *The covariant perturbative string spectrum*. [arXiv:1007.2622](https://arxiv.org/abs/1007.2622). The generating function for D = 10 in terms of SO(9) characters. It calls the positivity of the coefficients plausible and a challenge to prove. The published version is doi:10.1016/j.nuclphysb.2011.01.002.
- Dieter Lüst, Noppadol Mekareeya, Oliver Schlotterer, Andrew Thomson, *Refined Partition Functions for Open Superstrings with 4, 8 and 16 Supercharges*. [arXiv:1211.1018](https://arxiv.org/abs/1211.1018). Mainly counts supermultiplets, with tables up to level 25 and empirical first levels. For d = 4 the signed double sums give the Neveu-Schwarz series for integer spins of SO(3) in equation (2.28) and the Ramond series with doubled multiplicities for half-integer spins of Spin(3) in equation (2.45). They are the series of this package for r = 1, the Neveu-Schwarz series before the projection and the series of ZR2, twice the Ramond series. This was checked for seven weights through degree 30. No product for a fixed spin and no statement about gaps was found in those sections. The published version is doi:10.1016/j.nuclphysb.2013.08.003.
- Bruno Bucciotti, Felipe Figueroa, Guilherme L. Pimentel, *Unraveling the Spectrum of the Open String*. [arXiv:2511.07524](https://arxiv.org/abs/2511.07524). Oscillator realizations of states and of Regge trajectories of the bosonic open string. The documented comparison for arXiv:2511.07524 used only the abstract, as recorded in the bfp row of the companion paper’s references-checked.md. The “long arXiv papers” entry under “Not searched” in sources/litsearch.md does not establish a full-text check of this work.
- Chrysoula Markou, Evgeny Skvortsov, *An excursion into the string spectrum*. [arXiv:2309.15988](https://arxiv.org/abs/2309.15988). Trajectories of the bosonic string one level above their first appearance, counted by the number of rows.
- Athanasios Zoumis, *Growth of so(9) massive representations in string theory*. [full text](https://www.diva-portal.org/smash/get/diva2:2084246/FULLTEXT01.pdf). Zoumis computes the decomposition of the left-moving spectrum of type II strings and reports an empirical rule.
- Shun-Jen Cheng, R. B. Zhang, *Howe duality and combinatorial character formula for orthosymplectic Lie superalgebras*. [arXiv:math/0206036](https://arxiv.org/abs/math/0206036). The orthosymplectic character formulas from Howe duality multiply signed sums of hook Schur polynomials by a weight monomial and a rational product. The authors do not specialize these formulas to the oscillator degrees of a string.
- OEIS Foundation, *Representation degeneracies for Neveu-Schwarz strings*. [OEIS A005295](https://oeis.org/A005295). A finite table of numbers taken from the paper by Curtright and Thorn.
- Ronald C. King, *String and Superstring Spectra*. [doi:10.1007/978-1-4613-0787-7_36](https://doi.org/10.1007/978-1-4613-0787-7_36). This chapter could not be opened, so its content was not compared.
- Ronald C. King, *Generating functions for some series of characters of classical Lie groups*. [arXiv:2303.00576](https://arxiv.org/abs/2303.00576). Finite products over the torus variables, expanded in characters of the classical groups. The introduction, the parts on characters and dual pairs, and the conclusion were read, and the rest was searched. No product over string oscillators and no statement on gaps or growth was found.
- Thomas L. Curtright, Thomas S. Van Kortryk, Cosmas K. Zachos, *Spin multiplicities*. [arXiv:1607.05849](https://arxiv.org/abs/1607.05849). The number of times spin s occurs in the n-fold tensor power of spin j, with asymptotics. It concerns tensor powers of one representation of SU(2) and not the oscillator series of a string. The published version is doi:10.1016/j.physleta.2016.12.006.

## License

Apache-2.0, see `LICENSE`.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
