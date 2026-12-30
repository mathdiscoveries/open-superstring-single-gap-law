/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Mul
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The gap law for the open superstring character family: the statements

Throughout, `D = 2r + 2` is an even dimension and `SO(2r+1)` and `Spin(2r+1)` are the massive
little groups. The two series below are the Neveu-Schwarz and Ramond light-cone character series. The
Neveu-Schwarz series `ZNS` is the full product before the GSO projection: its constant coefficient is `1`,
and it has even powers of `u`. The projection keeps the odd powers of `u`. It is made in `mNS`, where
level `N` is the coefficient of `u^(2N+1)`. For `D = 10` the odd powers of `u` in `ZNS` and, at the
massive levels `N ≥ 1`, the Ramond series with its factor `1/2` are the projected series of the open
superstring. For the other `D` the series are a formal family of characters, and nothing is claimed about a
consistent string theory in that dimension.

Sections 1 to 6 are the definitions. Section 7 states the gap law. Section 8 states the product formula
in the Neveu-Schwarz sector and the detailed classification, Section 9 the Ramond sector, Section 10 the
case `D = 10`, and Section 11 the facts that justify the definitions of multiplicity and of infinite
product.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

noncomputable section

/-! ## 1. Laurent polynomials and formal infinite products -/

/-- Formal Laurent polynomials with integer coefficients in the independent half-powers of the torus
variables. The exponent vector `w` represents `w / 2`. It gives a weight of `Spin(2r+1)` when all
coordinates of `w` have the same parity. For angles `θ_a` representing a torus element `g̃` of
`Spin(2r+1)`, set `x_a = exp(i θ_a)` and `x_a^(1/2) = exp(i θ_a/2)`. The monomial `∏ x_a ^ (w_a / 2)`
for such a weight is unchanged by shifts `θ ↦ θ + 2π n` with `n ∈ ℤ^r` of even coordinate sum. -/
abbrev T (r : ℕ) : Type := AddMonoidAlgebra ℤ (Fin r → ℤ)

/-- The monomial with exponent vector `w`, that is, with weight `w / 2`. -/
def e {r : ℕ} (w : Fin r → ℤ) : T r := AddMonoidAlgebra.single w 1

/-- The inverse of a power series whose constant coefficient is `1`. It is only used for such
series. -/
def inv1.{u} {R : Type u} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.invOfUnit f 1

/-- The infinite product `∏_{m ≥ 1} f m` of power series, read coefficient by coefficient: the
coefficient of degree `n` is that of the finite product over `1 ≤ m ≤ n`. In every use below
`f m - 1` is divisible by `X ^ m`, so the factors with `m > n` do not change this coefficient; see
`partial_products_stable`. -/
def infProd.{u} {R : Type u} [CommRing R] (f : ℕ → PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => PowerSeries.coeff n (∏ m ∈ Finset.Icc 1 n, f m)

/-! ## 2. The two character series -/

/-- The `2r+1` weights of the vector representation of `SO(2r+1)`, doubled: `0`, `2 ε_a` and
`-2 ε_a`. They stand for the eigenvalues `1`, `x_a` and `x_a⁻¹` of a torus element `g`. -/
def vw (r : ℕ) : Option (Fin r × Bool) → (Fin r → ℤ)
  | none => 0
  | some (i, true) => Pi.single i 2
  | some (i, false) => Pi.single i (-2)

/-- The determinant `det(1 + c X^k g)` for `g` in the maximal torus of `SO(2r+1)`, as the product
over the `2r+1` eigenvalues of `g`. -/
def vdet (r k : ℕ) (c : ℤ) : PowerSeries (T r) :=
  ∏ w : Option (Fin r × Bool), (1 + PowerSeries.monomial k (c • e (vw r w)))

/-- The `m`-th factor of the Neveu-Schwarz series in the variable `u`, used for `m ≥ 1`:
`(1 - u^(2m)) / det(1 - u^(2m) g) * det(1 + u^(2m-1) g) / (1 + u^(2m-1))`. -/
def nsFactor (r m : ℕ) : PowerSeries (T r) :=
  (1 - PowerSeries.X ^ (2 * m)) * inv1 (vdet r (2 * m) (-1)) *
    (vdet r (2 * m - 1) 1 * inv1 (1 + PowerSeries.X ^ (2 * m - 1)))

/-- The Neveu-Schwarz light-cone character series `Z_NS(u, g)`, the product of `nsFactor r m` over
`m ≥ 1`. This is the full product before the GSO projection: its constant coefficient is `1`, and it has
even powers of `u`. The projection keeps the odd powers of `u`. It is not made here but in `mNS`, which
reads level `N` from the coefficient of `u^(2N+1)`. The series `MNS` and the product formulas for it
belong to the full product. -/
def ZNS (r : ℕ) : PowerSeries (T r) := infProd (nsFactor r)

/-- The `m`-th factor of the Ramond series in the variable `q`, used for `m ≥ 1`:
`(1 - q^m) / (1 + q^m) * det(1 + q^m g) / det(1 - q^m g)`. -/
def rFactor (r m : ℕ) : PowerSeries (T r) :=
  (1 - PowerSeries.X ^ m) * inv1 (1 + PowerSeries.X ^ m) *
    (vdet r m 1 * inv1 (vdet r m (-1)))

/-- The character `∏_a (x_a^(1/2) + x_a^(-1/2))` of the spinor representation of `Spin(2r+1)`. -/
def spinor (r : ℕ) : T r := ∏ i : Fin r, (e (Pi.single i 1) + e (Pi.single i (-1)))

/-- Twice the Ramond light-cone character series `2 Z_R(q, g̃)` is the spinor character at
`g̃ ∈ Spin(2r+1)` times the product of `rFactor r m` over `m ≥ 1`. The determinants use its projection
`g ∈ SO(2r+1)`. The factor `1/2` of `Z_R` is restored in `mR`. -/
def ZR2 (r : ℕ) : PowerSeries (T r) := PowerSeries.C (spinor r) * infProd (rFactor r)

/-! ## 3. Multiplicities of irreducible characters -/

/-- The product of `1 - exp(-α)` over the positive roots `ε_i`, `ε_i - ε_j` and `ε_i + ε_j`
(`i < j`) of the root system `B_r`. -/
def weylDen (r : ℕ) : T r :=
  (∏ i : Fin r, (1 - e (Pi.single i (-2)))) *
    ∏ i : Fin r, ∏ j ∈ Finset.univ.filter (fun j => i < j),
      ((1 - e (Pi.single i (-2) + Pi.single j 2)) *
        (1 - e (Pi.single i (-2) + Pi.single j (-2))))

/-- Twice the half sum `ρ` of the positive roots of `B_r`: the vector `(2r-1, 2r-3, ..., 1)`. -/
def rho2 (r : ℕ) (i : Fin r) : ℤ := 2 * ((r : ℤ) - 1 - (i.val : ℤ)) + 1

/-- The numerator of Weyl's character formula for the highest weight `μ / 2`: the sum of
`sgn(w) exp(w(μ/2 + ρ) - ρ)` over the Weyl group of `B_r`, whose elements are the permutations of the
coordinates followed by sign changes. By Weyl's formula the irreducible character with highest weight
`μ / 2` is `weylNum r μ / weylDen r`. -/
def weylNum (r : ℕ) (μ : Fin r → ℤ) : T r :=
  ∑ σ : Equiv.Perm (Fin r), ∑ s : Fin r → ℤˣ,
    ((Equiv.Perm.sign σ * ∏ i, s i : ℤˣ) : ℤ) •
      e (fun i => (s i : ℤ) * (μ (σ i) + rho2 r (σ i)) - rho2 r i)

/-- The multiplicity of the irreducible character with highest weight `μ / 2` in a character `H`
of `Spin(2r+1)`: the coefficient of `exp(μ / 2)` in `H` times the Weyl denominator. That this is the
coefficient of the irreducible character in the expansion of `H`, for the characters used here, is
`character_expansion`. -/
def mult (r : ℕ) (H : T r) (μ : Fin r → ℤ) : ℤ := (H * weylDen r).coeff μ

/-- The coefficient `c_D(λ, n)` of the irreducible `SO(2r+1)` character with highest weight `λ` in
the coefficient of `u^n` of the Neveu-Schwarz series, where `D = 2r + 2`. -/
def cNS (r : ℕ) (lam : Fin r → ℕ) (n : ℕ) : ℤ :=
  mult r (PowerSeries.coeff n (ZNS r)) (fun i => 2 * (lam i : ℤ))

/-- The multiplicity series `M(λ; u) = ∑_n c_D(λ, n) u^n`. -/
def MNS (r : ℕ) (lam : Fin r → ℕ) : PowerSeries ℤ := PowerSeries.mk (cNS r lam)

/-- The Neveu-Schwarz multiplicity of the highest weight `λ` at level `N`. The projection keeps the
odd powers of `u`, and level `N` is the coefficient of `u^(2N+1)`. -/
def mNS (r : ℕ) (lam : Fin r → ℕ) (N : ℕ) : ℤ := cNS r lam (2 * N + 1)

/-- The coefficient of the irreducible `Spin(2r+1)` character with highest weight
`λ + (1/2, ..., 1/2)` in the coefficient of `q^N` of `2 Z_R`. -/
def mR2 (r : ℕ) (lam : Fin r → ℕ) (N : ℕ) : ℤ :=
  mult r (PowerSeries.coeff N (ZR2 r)) (fun i => 2 * (lam i : ℤ) + 1)

/-- The Ramond multiplicity of the highest weight `λ + (1/2, ..., 1/2)` at level `N`: its
coefficient in the coefficient of `q^N` of `Z_R`, which contains the factor `1/2`. The massive levels
are `N ≥ 1`. -/
def mR (r : ℕ) (lam : Fin r → ℕ) (N : ℕ) : ℚ := (mR2 r lam N : ℚ) / 2

/-! ## 4. First levels, gap sets and special weights -/

/-- `N0` is the first level `N ≥ start` at which the multiplicity `m N` is positive. -/
def IsFirstLevel.{u} {α : Type u} [Zero α] [LT α] (start : ℕ) (m : ℕ → α) (N0 : ℕ) : Prop :=
  IsLeast {N | start ≤ N ∧ 0 < m N} N0

/-- The gap set: all offsets `d = N - N0` of levels `N ≥ N0` with multiplicity zero, where `N0` is
the first level `N ≥ start` with positive multiplicity. It is empty if there is no such first level.
The Neveu-Schwarz sector uses `start = 0`, the Ramond sector `start = 1`. -/
def gapSet.{u} {α : Type u} [Zero α] [LT α] (start : ℕ) (m : ℕ → α) : Set ℕ :=
  {d | ∃ N0, IsFirstLevel start m N0 ∧ m (N0 + d) = 0}

/-- The rectangle `(k^h)`: the first `h` entries are `k` and the others are `0`. -/
def rect (r k h : ℕ) : Fin r → ℕ := fun i => if i.val < h then k else 0

/-- The single row `(k)`, that is, `(k, 0, ..., 0)`. -/
def row (r k : ℕ) : Fin r → ℕ := rect r k 1

/-- The single column `(1^h)`, used for `h ≤ r`. -/
def col (r h : ℕ) : Fin r → ℕ := rect r 1 h

/-- The number `d(λ)` of distinct nonzero parts of `λ`. -/
def numParts {r : ℕ} (lam : Fin r → ℕ) : ℕ := ((Finset.univ.image lam).erase 0).card

/-! ## 5. The exponents of the Neveu-Schwarz product -/

/-- The odd positive integer `L_a = 2 (λ_a + r - a) + 1`. The index `i` counts from `0`, so
`a = i + 1`, and `i < r` makes the subtraction of natural numbers exact. -/
def Lval (r : ℕ) (lam : Fin r → ℕ) (i : Fin r) : ℕ := 2 * (lam i + (r - 1 - i.val)) + 1

/-- The set `𝓛*`: all of `L_1, ..., L_r` if `λ ≠ 0`, and only `L_1, ..., L_(r-1)` if `λ = 0`. -/
def Lstar (r : ℕ) (lam : Fin r → ℕ) : Finset ℕ :=
  (Finset.univ.filter fun i : Fin r => lam = 0 → i.val + 1 < r).image (Lval r lam)

/-- The leading exponent `E(r, λ)`: the sum over the cells `(a, j)` of the Young diagram of `λ` of
`2j - 1` if `a ≥ j` and of `2a` if `a < j`. Here `a = i + 1`, and the summation index is `j - 1`. -/
def leadExp (r : ℕ) (lam : Fin r → ℕ) : ℕ :=
  ∑ i : Fin r, ∑ j ∈ Finset.range (lam i), if j ≤ i.val then 2 * j + 1 else 2 * (i.val + 1)

/-- The number `N_a(M)` for `L = L_a`: it is `2` if `L + M ≤ 2r`, it is `1` if `L + M > 2r` and
`|L - M| ≤ 2r`, and it is `0` if `|L - M| > 2r`. -/
def Ncount (r L M : ℕ) : ℕ :=
  if L + M ≤ 2 * r then 2 else if |(L : ℤ) - (M : ℤ)| ≤ 2 * (r : ℤ) then 1 else 0

/-- The exponent `α̃_m(r, λ)` of `1 + u^(2m-1)`: the sum of `2 - N_a(2m-1)` over `a`, minus `1` if
`2m - 1` lies in `𝓛*`. It is used for `m ≥ 1`. -/
def alphaT (r : ℕ) (lam : Fin r → ℕ) (m : ℕ) : ℤ :=
  (∑ i : Fin r, (2 - (Ncount r (Lval r lam i) (2 * m - 1) : ℤ))) -
    if 2 * m - 1 ∈ Lstar r lam then 1 else 0

/-- The number `C(r, k)`, used for `r ≥ 1` and `k ≥ 1`: it is `r + 1 - ⌊k/2⌋` for `k ≤ r`, it is
`r - ⌊k/2⌋` for `r + 1 ≤ k ≤ 2r - 1`, and it is `0` for `k ≥ 2r`. -/
def Ccount (r k : ℕ) : ℕ :=
  if k ≤ r then r + 1 - k / 2 else if k ≤ 2 * r - 1 then r - k / 2 else 0

/-- The number `D_-(L, k)` of pairs `a < b` with `L_a - L_b = 2k`. -/
def Dminus (r : ℕ) (lam : Fin r → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin r × Fin r =>
    p.1 < p.2 ∧ Lval r lam p.1 = Lval r lam p.2 + 2 * k).card

/-- The number `D_+(L, k)` of pairs `a < b` with `L_a + L_b = 2k`. -/
def Dplus (r : ℕ) (lam : Fin r → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin r × Fin r =>
    p.1 < p.2 ∧ Lval r lam p.1 + Lval r lam p.2 = 2 * k).card

/-- The exponent `β̃_k(r, λ)` of `1 / (1 - u^(2k))`: the number
`2r - C(r, k) - D_-(L, k) - D_+(L, k)`, minus `1` if `k` lies in `𝓛*`. It is used for `k ≥ 1`. -/
def betaT (r : ℕ) (lam : Fin r → ℕ) (k : ℕ) : ℤ :=
  2 * (r : ℤ) - (Ccount r k : ℤ) - (Dminus r lam k : ℤ) - (Dplus r lam k : ℤ) -
    if k ∈ Lstar r lam then 1 else 0

/-- The infinite product
`∏_{m ≥ 1} (1 + u^(2m-1))^(α̃_m) / ∏_{k ≥ 1} (1 - u^(2k))^(β̃_k)`. The exponents
are integers, turned into natural numbers by `Int.toNat`. For `r ≥ 1` and `λ` weakly decreasing,
`ns_factorization` and `ns_scalar_factorization` state that they are nonnegative, so nothing is cut
off. -/
def nsProduct (r : ℕ) (lam : Fin r → ℕ) : PowerSeries ℤ :=
  infProd (fun m => (1 + PowerSeries.X ^ (2 * m - 1)) ^ (alphaT r lam m).toNat) *
    inv1 (infProd fun k => (1 - PowerSeries.X ^ (2 * k)) ^ (betaT r lam k).toNat)

/-! ## 6. The Ramond Fock superalgebra -/

/-- The free graded-commutative algebra over `ℂ` on even generators `a_{-n}^i` and odd generators
`b_{-n}^i` with modes `n ≥ 1` and `1 ≤ i ≤ 2r`: the polynomial algebra on the even generators tensor
the exterior algebra on the span of the odd generators. The pair `(m, i)` stands for the mode
`n = m + 1`. -/
abbrev Fock (r : ℕ) : Type :=
  TensorProduct ℂ (MvPolynomial (ℕ × Fin (2 * r)) ℂ)
    (ExteriorAlgebra ℂ ((ℕ × Fin (2 * r)) →₀ ℂ))

/-- The even generator `a_{-(m+1)}^i`. -/
def bos (r m : ℕ) (i : Fin (2 * r)) : Fock r := TensorProduct.tmul ℂ (MvPolynomial.X (m, i)) 1

/-- The odd generator `b_{-(m+1)}^i`. -/
def fer (r m : ℕ) (i : Fin (2 * r)) : Fock r :=
  TensorProduct.tmul ℂ 1 (ExteriorAlgebra.ι ℂ (Finsupp.single (m, i) 1))

/-- `D` is the mode-shifting derivation: it is linear, satisfies the Leibniz rule
`D(x y) = D(x) y + x D(y)`, and sends `a_{-n}^i` to `n a_{-(n+1)}^i` and `b_{-n}^i` to
`n b_{-(n+1)}^i` for every mode `n = m + 1 ≥ 1`. -/
def IsModeShift (r : ℕ) (D : Fock r →ₗ[ℂ] Fock r) : Prop :=
  (∀ x y, D (x * y) = D x * y + x * D y) ∧
    (∀ m i, D (bos r m i) = ((m : ℂ) + 1) • bos r (m + 1) i) ∧
    ∀ m i, D (fer r m i) = ((m : ℂ) + 1) • fer r (m + 1) i

/-- `E` is the action of the matrix `A` on the Fock superalgebra: it is linear, satisfies the Leibniz
rule, and sends each generator with upper index `i` to `∑_j A j i` times the generator of the same kind
and mode with upper index `j`. There is exactly one such map for every `A`. -/
def IsMatrixAction (r : ℕ) (A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) (E : Fock r →ₗ[ℂ] Fock r) :
    Prop :=
  (∀ x y, E (x * y) = E x * y + x * E y) ∧
    (∀ m i, E (bos r m i) = ∑ j, A j i • bos r m j) ∧
    ∀ m i, E (fer r m i) = ∑ j, A j i • fer r m j

/-- `E` is the degree operator of the Fock superalgebra: it is linear, satisfies the Leibniz rule, and
multiplies each generator of mode `n = m + 1` by `n`. Its eigenspace for the eigenvalue `N` is the part of
degree `N`. -/
def IsDegree (r : ℕ) (E : Fock r →ₗ[ℂ] Fock r) : Prop :=
  (∀ x y, E (x * y) = E x * y + x * E y) ∧
    (∀ m i, E (bos r m i) = ((m : ℂ) + 1) • bos r m i) ∧
    ∀ m i, E (fer r m i) = ((m : ℂ) + 1) • fer r m i

/-- The matrix of the symplectic form on `ℂ^(2r)` with the basis `e_1, ..., e_r, f_1, ..., f_r`:
`ω(e_a, f_a) = 1`, `ω(f_a, e_a) = -1`, and `0` for all other pairs. Counted from `0`, the index `i < r`
belongs to `e_(i+1)` and the index `i + r` to `f_(i+1)`. -/
def symplecticForm (r : ℕ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ := fun i j =>
  if i.val + r = j.val then 1 else if j.val + r = i.val then -1 else 0

/-- The matrix of the element of the Cartan subalgebra of `sp(2r)` with the coordinates `t`: it multiplies
`e_a` by `t_a` and `f_a` by `-t_a`. -/
def cartanMatrix (r : ℕ) (t : Fin r → ℂ) : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ := fun i j =>
  if i = j then ∑ a : Fin r, (if i.val = a.val then t a else if i.val = a.val + r then -t a else 0)
  else 0

/-- The matrix `A` lies in the nilpotent radical `n_+` of the standard Borel subalgebra of `sp(2r)`: it
satisfies `Aᵀ J + J A = 0` for the symplectic form `J`, and it is strictly upper triangular in the ordered
basis `e_1, ..., e_r, f_r, ..., f_1`. In this order the index `i` has the position `i` if `i < r` and
`3r - 1 - i` otherwise. -/
def IsRaising (r : ℕ) (A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) : Prop :=
  A.transpose * symplecticForm r + symplecticForm r * A = 0 ∧
    ∀ i j, A i j ≠ 0 →
      (if i.val < r then i.val else 3 * r - 1 - i.val) < if j.val < r then j.val else 3 * r - 1 - j.val

/-- The highest weight vectors of degree `N` and weight `λ` for `sp(2r)` in the Fock superalgebra, together
with `0`: the vectors of degree `N` on which every element of the Cartan subalgebra with coordinates `t`
acts by `∑_a t_a λ_a`, and which `n_+` kills. For a weakly decreasing `λ` this is the highest
weight space that counts copies of the irreducible representation of `Sp(2r)` with highest weight `λ`.
By complete reducibility, which is not formalized and not used here, its dimension is the multiplicity
in the part of degree `N`. -/
def highestWeightSpace (r : ℕ) (lam : Fin r → ℕ) (N : ℕ) : Submodule ℂ (Fock r) :=
  (⨅ (E : Fock r →ₗ[ℂ] Fock r) (_ : IsDegree r E), Module.End.eigenspace E (N : ℂ)) ⊓
    (⨅ (t : Fin r → ℂ) (E : Fock r →ₗ[ℂ] Fock r) (_ : IsMatrixAction r (cartanMatrix r t) E),
      Module.End.eigenspace E (∑ a, t a * (lam a : ℂ))) ⊓
    ⨅ (A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) (_ : IsRaising r A) (E : Fock r →ₗ[ℂ] Fock r)
      (_ : IsMatrixAction r A E), LinearMap.ker E

/-! ## 7. The gap law -/

/-- **The gap law for the open superstring character family.** Let `D = 2r + 2` with `r ≥ 1`, so
that `D = 4, 6, 10` are `r = 1, 2, 4`, and let `λ` be a dominant weight of `SO(2r+1)`, that is, a
weakly decreasing vector of `r` natural numbers.

Neveu-Schwarz sector, levels `N ≥ 0`: the weight `λ` occurs. Its gap set is empty or `{1}`, and it is
`{1}` exactly for the single rows `(k)` with `k ≥ 1` (only `k = 1` if `D = 4`), the odd columns `(1^h)`
with `3 ≤ h ≤ r`, and the scalar `λ = 0` if `D` is neither `6` nor `10`.

Ramond sector, massive levels `N ≥ 1`: the weight `λ + (1/2, ..., 1/2)` occurs, its multiplicity is
weakly increasing in `N`, and its gap set is empty. -/
theorem open_superstring_gap_law (r : ℕ) (hr : 1 ≤ r) (lam : Fin r → ℕ) (hlam : Antitone lam) :
    (∃ N, 0 < mNS r lam N) ∧
    (gapSet 0 (mNS r lam) = ∅ ∨ gapSet 0 (mNS r lam) = {1}) ∧
    (gapSet 0 (mNS r lam) = {1} ↔
      (∃ k, 1 ≤ k ∧ (r = 1 → k = 1) ∧ lam = row r k) ∨
      (∃ h, Odd h ∧ 3 ≤ h ∧ h ≤ r ∧ lam = col r h) ∨
      (lam = 0 ∧ r ≠ 2 ∧ r ≠ 4)) ∧
    (∃ N, 1 ≤ N ∧ 0 < mR r lam N) ∧
    (∀ N, 1 ≤ N → mR r lam N ≤ mR r lam (N + 1)) ∧
    gapSet 1 (mR r lam) = ∅ := by
  sorry

/-! ## 8. The Neveu-Schwarz product and its consequences -/

/-- **The product formula for `λ ≠ 0`.** For `r ≥ 1` and every weakly decreasing `λ ≠ 0`, all
exponents `α̃_m` (`m ≥ 1`) and `β̃_k` (`k ≥ 1`) are nonnegative, and
`M(λ; u) = u^E ∏_{m ≥ 1} (1 + u^(2m-1))^(α̃_m) / ∏_{k ≥ 1} (1 - u^(2k))^(β̃_k)` with `E = E(r, λ)`.
Moreover `β̃_1 = d(λ) - 1` and `β̃_2 ≥ 1`. -/
theorem ns_factorization (r : ℕ) (hr : 1 ≤ r) (lam : Fin r → ℕ) (hlam : Antitone lam)
    (hne : lam ≠ 0) :
    (∀ m, 1 ≤ m → 0 ≤ alphaT r lam m) ∧ (∀ k, 1 ≤ k → 0 ≤ betaT r lam k) ∧
    MNS r lam = PowerSeries.X ^ leadExp r lam * nsProduct r lam ∧
    betaT r lam 1 = (numParts lam : ℤ) - 1 ∧ 1 ≤ betaT r lam 2 := by
  sorry

/-- **The product formula for the scalar `λ = 0`.** For `r ≥ 1`,
`M(0; u) = (1 - u) ∏_m (1 + u^(2m-1))^(α̃_m) / ∏_k (1 - u^(2k))^(β̃_k)`. Here `α̃_1 = β̃_1 = 0`, so both
products effectively start at `2`. The other exponents are `α̃_m = m - 2` for `2 ≤ m ≤ r` and
`α̃_m = min(2r, m - 1)` for `m ≥ r + 1`; `β̃_k = 2⌊k/2⌋ - 1` for `2 ≤ k ≤ r`, `β̃_k = 2⌊k/2⌋` for
`r + 1 ≤ k ≤ 2r - 1` with `k ≥ 2`, and `β̃_k = 2r` for `k ≥ 2r`. They interlace:
`α̃_k ≤ β̃_k ≤ α̃_(k+1)` for all `k ≥ 2`. All of them are nonnegative. -/
theorem ns_scalar_factorization (r : ℕ) (hr : 1 ≤ r) :
    MNS r 0 = (1 - PowerSeries.X) * nsProduct r 0 ∧
    (∀ m, 1 ≤ m → 0 ≤ alphaT r 0 m) ∧ (∀ k, 1 ≤ k → 0 ≤ betaT r 0 k) ∧
    alphaT r 0 1 = 0 ∧ (∀ m : ℕ, 2 ≤ m → m ≤ r → alphaT r 0 m = (m : ℤ) - 2) ∧
    (∀ m : ℕ, r + 1 ≤ m → alphaT r 0 m = min (2 * (r : ℤ)) ((m : ℤ) - 1)) ∧
    betaT r 0 1 = 0 ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ r → betaT r 0 k = 2 * ((k / 2 : ℕ) : ℤ) - 1) ∧
    (∀ k : ℕ, 2 ≤ k → r + 1 ≤ k → k ≤ 2 * r - 1 → betaT r 0 k = 2 * ((k / 2 : ℕ) : ℤ)) ∧
    (∀ k : ℕ, 2 * r ≤ k → betaT r 0 k = 2 * (r : ℤ)) ∧
    ∀ k : ℕ, 2 ≤ k → alphaT r 0 k ≤ betaT r 0 k ∧ betaT r 0 k ≤ alphaT r 0 (k + 1) := by
  sorry

/-- **Nonnegativity.** For `r ≥ 1` and `λ` weakly decreasing, `c_D(λ, n) ≥ 0` for every `n ≥ 2`, and
for every `n ≥ 0` if `λ ≠ 0`. In particular every multiplicity at a massive level `N ≥ 1` is
nonnegative. -/
theorem ns_nonneg (r : ℕ) (hr : 1 ≤ r) (lam : Fin r → ℕ) (hlam : Antitone lam) :
    (∀ n, 2 ≤ n → 0 ≤ cNS r lam n) ∧ (lam ≠ 0 → ∀ n, 0 ≤ cNS r lam n) ∧
    ∀ N, 1 ≤ N → 0 ≤ mNS r lam N := by
  sorry

/-- **The massless level.** Let `r ≥ 1` and let `λ` be weakly decreasing. At level `N = 0` the
multiplicity is `-1` for the scalar, `1` for the vector `(1)`, and `0` for every other weight. If only
the massive levels `N ≥ 1` are counted, the vector first occurs at level `2` and has no gap, while the
first level and the gap set of every other weight are unchanged. -/
theorem ns_massless_level (r : ℕ) (hr : 1 ≤ r) (lam : Fin r → ℕ) (hlam : Antitone lam) :
    mNS r lam 0 = (if lam = 0 then -1 else if lam = row r 1 then 1 else 0) ∧
    (lam = row r 1 → IsFirstLevel 1 (mNS r lam) 2 ∧ gapSet 1 (mNS r lam) = ∅) ∧
    (lam ≠ row r 1 → (∀ N0, IsFirstLevel 1 (mNS r lam) N0 ↔ IsFirstLevel 0 (mNS r lam) N0) ∧
      gapSet 1 (mNS r lam) = gapSet 0 (mNS r lam)) := by
  sorry

/-- **Classification of the Neveu-Schwarz gap sets, case by case.** Let `r ≥ 1`.

* Every weakly decreasing `λ` is `0`, a rectangle `(k^h)` with `k ≥ 1` and `1 ≤ h ≤ r`, or has at
  least two distinct nonzero parts.
* The scalar first occurs at level `1` if `r = 1`, at level `2` if `r = 2` and at level `3` if
  `r ≥ 3`. Its gap set is empty for `r = 2` and `r = 4` and is `{1}` for every other `r`.
* The row `(k)`, `k ≥ 1`, has gap set `{1}` if `r ≥ 2`. If `r = 1`, the gap set is `{1}` for `k = 1`
  and empty for `k ≥ 2`.
* The column `(1^h)`, `2 ≤ h ≤ r`, has gap set `{1}` if `h` is odd and no gap if `h` is even.
* The rectangle `(k^h)` with `k ≥ 2` and `2 ≤ h ≤ r` has no gap.
* A weakly decreasing `λ` with at least two distinct nonzero parts has no gap. -/
theorem ns_gap_classification (r : ℕ) (hr : 1 ≤ r) :
    (∀ lam : Fin r → ℕ, Antitone lam →
      lam = 0 ∨ (∃ k h, 1 ≤ k ∧ 1 ≤ h ∧ h ≤ r ∧ lam = rect r k h) ∨ 2 ≤ numParts lam) ∧
    IsFirstLevel 0 (mNS r 0) (min r 3) ∧
    gapSet 0 (mNS r 0) = (if r = 2 ∨ r = 4 then ∅ else {1}) ∧
    (2 ≤ r → ∀ k, 1 ≤ k → gapSet 0 (mNS r (row r k)) = {1}) ∧
    (r = 1 → gapSet 0 (mNS r (row r 1)) = {1} ∧
      ∀ k, 2 ≤ k → gapSet 0 (mNS r (row r k)) = ∅) ∧
    (∀ h, 2 ≤ h → h ≤ r → (Odd h → gapSet 0 (mNS r (col r h)) = {1}) ∧
      (Even h → gapSet 0 (mNS r (col r h)) = ∅)) ∧
    (∀ k h, 2 ≤ k → 2 ≤ h → h ≤ r → gapSet 0 (mNS r (rect r k h)) = ∅) ∧
    ∀ lam : Fin r → ℕ, Antitone lam → 2 ≤ numParts lam → gapSet 0 (mNS r lam) = ∅ := by
  sorry

/-- **Growth in the Neveu-Schwarz sector.** Let `r ≥ 1` and let `λ` be weakly decreasing. If `λ` has
at least two distinct nonzero parts, its multiplicity is weakly increasing in the level `N ≥ 0`. If
`λ ≠ 0`, the multiplicity at level `N + 2` is at least that at level `N`, for every `N ≥ 0`. -/
theorem ns_growth (r : ℕ) (hr : 1 ≤ r) (lam : Fin r → ℕ) (hlam : Antitone lam) :
    (2 ≤ numParts lam → ∀ N, mNS r lam N ≤ mNS r lam (N + 1)) ∧
    (lam ≠ 0 → ∀ N, mNS r lam N ≤ mNS r lam (N + 2)) := by
  sorry

/-- **The scalar.** For `r ≥ 1`: `c_D(0, 0) = 1`, `c_D(0, 1) = -1` and `c_D(0, n) ≥ 0` for `n ≥ 2`.
The multiplicities at the levels `1, 2, 3, 4` are `1, 0, 2, 1` for `r = 1`, `0, 1, 1, 1` for `r = 2`,
`0, 0, 2, 0` for `r = 3`, `0, 0, 1, 1` for `r = 4` and `0, 0, 1, 0` for every `r ≥ 5`. At every level
`N ≥ 5` the multiplicity is at least `1`. -/
theorem ns_scalar_levels (r : ℕ) (hr : 1 ≤ r) :
    cNS r 0 0 = 1 ∧ cNS r 0 1 = -1 ∧ (∀ n, 2 ≤ n → 0 ≤ cNS r 0 n) ∧
    (r = 1 → mNS r 0 1 = 1 ∧ mNS r 0 2 = 0 ∧ mNS r 0 3 = 2 ∧ mNS r 0 4 = 1) ∧
    (r = 2 → mNS r 0 1 = 0 ∧ mNS r 0 2 = 1 ∧ mNS r 0 3 = 1 ∧ mNS r 0 4 = 1) ∧
    (r = 3 → mNS r 0 1 = 0 ∧ mNS r 0 2 = 0 ∧ mNS r 0 3 = 2 ∧ mNS r 0 4 = 0) ∧
    (r = 4 → mNS r 0 1 = 0 ∧ mNS r 0 2 = 0 ∧ mNS r 0 3 = 1 ∧ mNS r 0 4 = 1) ∧
    (5 ≤ r → mNS r 0 1 = 0 ∧ mNS r 0 2 = 0 ∧ mNS r 0 3 = 1 ∧ mNS r 0 4 = 0) ∧
    ∀ N, 5 ≤ N → 1 ≤ mNS r 0 N := by
  sorry

/-! ## 9. The Ramond sector -/

/-- **The Ramond sector.** Let `r ≥ 1` and let `λ` be weakly decreasing. At every massive level
`N ≥ 1` the multiplicity of the highest weight `λ + (1/2, ..., 1/2)` is a natural number, and it is
weakly increasing in `N ≥ 1`. The weight occurs at some massive level; for the basic spinor, `λ = 0`,
the first one is `N = 2`. The gap set is empty. -/
theorem ramond_law (r : ℕ) (hr : 1 ≤ r) (lam : Fin r → ℕ) (hlam : Antitone lam) :
    (∀ N, 1 ≤ N → ∃ n : ℕ, mR r lam N = n) ∧
    (∃ N0, IsFirstLevel 1 (mR r lam) N0) ∧
    (lam = 0 → IsFirstLevel 1 (mR r lam) 2) ∧
    (∀ N, 1 ≤ N → mR r lam N ≤ mR r lam (N + 1)) ∧
    gapSet 1 (mR r lam) = ∅ := by
  sorry

/-- **The mode-shifting derivation is injective in positive degree.** On the Ramond Fock superalgebra
there is exactly one mode-shifting derivation `D`. Its kernel consists of the constants, which are the
part of degree `0`. It commutes with every algebra endomorphism `g` that acts on the upper indices of
all generators by one matrix `A`, the same for every mode and for both kinds of generators; these
include the action of the symplectic group `Sp(2r)`. -/
theorem ramond_derivation (r : ℕ) :
    (∃! D : Fock r →ₗ[ℂ] Fock r, IsModeShift r D) ∧
    ∀ D : Fock r →ₗ[ℂ] Fock r, IsModeShift r D →
      (∀ x, D x = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ (Fock r) c) ∧
      ∀ (A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) (g : Fock r →ₐ[ℂ] Fock r),
        (∀ m i, g (bos r m i) = ∑ j, A j i • bos r m j) →
        (∀ m i, g (fer r m i) = ∑ j, A j i • fer r m j) →
        ∀ x, D (g x) = g (D x) := by
  sorry

/-- **Injectivity of the derivation in positive degree gives Ramond growth.** Let `λ` be weakly decreasing.

* At every level `N`, the highest weight vectors of degree `N` and weight `λ` for `sp(2r)` in the Ramond Fock
  superalgebra form a finite-dimensional space, and the Ramond multiplicity of `λ + (1/2, ..., 1/2)` at level
  `N` is half of its dimension.
* There is a mode-shifting derivation. Every mode-shifting derivation maps the highest weight vectors of
  degree `N ≥ 1` and weight `λ` injectively into those of degree `N + 1` and weight `λ`.
* Therefore the Ramond multiplicity is weakly increasing over the massive levels `N ≥ 1`. -/
theorem ramond_growth_by_derivation (r : ℕ) (lam : Fin r → ℕ) (hlam : Antitone lam) :
    (∀ N, FiniteDimensional ℂ (highestWeightSpace r lam N) ∧
      mR r lam N = (Module.finrank ℂ (highestWeightSpace r lam N) : ℚ) / 2) ∧
    (∃ D : Fock r →ₗ[ℂ] Fock r, IsModeShift r D) ∧
    (∀ D : Fock r →ₗ[ℂ] Fock r, IsModeShift r D → ∀ N, 1 ≤ N →
      (∀ x ∈ highestWeightSpace r lam N, D x ∈ highestWeightSpace r lam (N + 1)) ∧
      Set.InjOn D (highestWeightSpace r lam N)) ∧
    ∀ N, 1 ≤ N → mR r lam N ≤ mR r lam (N + 1) := by
  sorry

/-! ## 10. The critical dimension `D = 10` -/

/-- **The critical dimension `D = 10`, `r = 4`.** Let `λ` be a dominant weight of `SO(9)`. In the
Neveu-Schwarz sector its gap set is empty or `{1}`, and it is `{1}` exactly if `λ` is a single row `(k)`
with `k ≥ 1` or the 3-form `(1, 1, 1)`. The 3-form first occurs at level `1`, is absent at level `2` and
occurs at every level `N ≥ 3`. The scalar first occurs at level `3`, has multiplicity `1` at the levels
`3` and `4`, and has no gap. In the Ramond sector the multiplicity of `λ + (1/2, 1/2, 1/2, 1/2)` is
weakly increasing over the massive levels `N ≥ 1`, and its gap set is empty. -/
theorem critical_dimension_law (lam : Fin 4 → ℕ) (hlam : Antitone lam) :
    (gapSet 0 (mNS 4 lam) = ∅ ∨ gapSet 0 (mNS 4 lam) = {1}) ∧
    (gapSet 0 (mNS 4 lam) = {1} ↔ (∃ k, 1 ≤ k ∧ lam = row 4 k) ∨ lam = col 4 3) ∧
    (IsFirstLevel 0 (mNS 4 (col 4 3)) 1 ∧ mNS 4 (col 4 3) 2 = 0 ∧
      ∀ N, 3 ≤ N → 0 < mNS 4 (col 4 3) N) ∧
    (IsFirstLevel 0 (mNS 4 0) 3 ∧ mNS 4 0 3 = 1 ∧ mNS 4 0 4 = 1 ∧ gapSet 0 (mNS 4 0) = ∅) ∧
    (∀ N, 1 ≤ N → mR 4 lam N ≤ mR 4 lam (N + 1)) ∧
    gapSet 1 (mR 4 lam) = ∅ := by
  sorry

/-! ## 11. The definitions mean what they say -/

/-- **The multiplicities are the coefficients of the expansion in irreducible characters.** By Weyl's
character formula the irreducible character of `Spin(2r+1)` with highest weight `μ / 2` is
`weylNum r μ / weylDen r`.

* The numerator for the weight `0` is the denominator (Weyl's denominator formula).
* For weakly decreasing vectors `μ` and `ν` of nonnegative integers, the coefficient of `exp(ν / 2)` in
  `weylNum r μ` is `1` if `μ = ν` and `0` otherwise, so an expansion determines its coefficients.
* For every `n`, the coefficient of `u^n` in the Neveu-Schwarz series times the denominator is the
  finite sum of `cNS r λ n` times the numerator for `λ`, over weakly decreasing `λ`.
* For every `N`, the coefficient of `q^N` in twice the Ramond series times the denominator is the finite
  sum of `mR2 r λ N` times the numerator for `λ + (1/2, ..., 1/2)`, over weakly decreasing `λ`.

In the last two items `S` contains every weakly decreasing `λ` with a nonzero coefficient. -/
theorem character_expansion (r : ℕ) :
    weylNum r 0 = weylDen r ∧
    (∀ μ ν : Fin r → ℤ, Antitone μ → Antitone ν → 0 ≤ μ → 0 ≤ ν →
      (weylNum r μ).coeff ν = if μ = ν then 1 else 0) ∧
    (∀ n, ∃ S : Finset (Fin r → ℕ), (∀ lam ∈ S, Antitone lam) ∧
      (∀ lam, Antitone lam → lam ∉ S → cNS r lam n = 0) ∧
      PowerSeries.coeff n (ZNS r) * weylDen r =
        ∑ lam ∈ S, cNS r lam n • weylNum r (fun i => 2 * (lam i : ℤ))) ∧
    ∀ N, ∃ S : Finset (Fin r → ℕ), (∀ lam ∈ S, Antitone lam) ∧
      (∀ lam, Antitone lam → lam ∉ S → mR2 r lam N = 0) ∧
      PowerSeries.coeff N (ZR2 r) * weylDen r =
        ∑ lam ∈ S, mR2 r lam N • weylNum r (fun i => 2 * (lam i : ℤ) + 1) := by
  sorry

/-- **The infinite products are limits of their partial products.** For `K ≥ n`, the coefficient of
degree `n` of the product over `1 ≤ m ≤ K` is that of the infinite product. This holds for the
Neveu-Schwarz series, for twice the Ramond series, and for the two products in `nsProduct`. -/
theorem partial_products_stable (r : ℕ) (lam : Fin r → ℕ) (n K : ℕ) (hK : n ≤ K) :
    PowerSeries.coeff n (∏ m ∈ Finset.Icc 1 K, nsFactor r m) = PowerSeries.coeff n (ZNS r) ∧
    PowerSeries.coeff n (PowerSeries.C (spinor r) * ∏ m ∈ Finset.Icc 1 K, rFactor r m) =
      PowerSeries.coeff n (ZR2 r) ∧
    PowerSeries.coeff n (∏ m ∈ Finset.Icc 1 K,
        (1 + PowerSeries.X ^ (2 * m - 1) : PowerSeries ℤ) ^ (alphaT r lam m).toNat) =
      PowerSeries.coeff n
        (infProd fun m => (1 + PowerSeries.X ^ (2 * m - 1) : PowerSeries ℤ) ^
          (alphaT r lam m).toNat) ∧
    PowerSeries.coeff n (∏ k ∈ Finset.Icc 1 K,
        (1 - PowerSeries.X ^ (2 * k) : PowerSeries ℤ) ^ (betaT r lam k).toNat) =
      PowerSeries.coeff n
        (infProd fun k => (1 - PowerSeries.X ^ (2 * k) : PowerSeries ℤ) ^
          (betaT r lam k).toNat) := by
  sorry

end

end OpenSuperstringRowOddColumnGap
