/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.HighestWeightSpace
public import OpenSuperstringRowOddColumnGap.Main
public import OpenSuperstringRowOddColumnGap.ModeShift
public import OpenSuperstringRowOddColumnGap.RankOne
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Witnesses and tests

For each compared theorem, data that meet all of its hypotheses. For each definition of
`Challenge.lean`, a statement that holds and one that fails.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap.Sanity

open OpenSuperstringRowOddColumnGap
open PowerSeries (coeff X)

noncomputable section

/-! ## Witnesses for the hypotheses -/

/-- `r = 2` and the weight `(2, 1)`. -/
theorem open_superstring_gap_law_nonvacuous :
    ∃ (r : ℕ) (_ : 1 ≤ r) (lam : Fin r → ℕ) (_ : Antitone lam), True :=
  ⟨2, by decide, ![2, 1], by decide, trivial⟩

/-- `r = 2` and the weight `(2, 1)`. -/
theorem ns_factorization_nonvacuous :
    ∃ (r : ℕ) (_ : 1 ≤ r) (lam : Fin r → ℕ) (_ : Antitone lam) (_ : lam ≠ 0), True :=
  ⟨2, by decide, ![2, 1], by decide, by decide, trivial⟩

/-- `r = 4`. -/
theorem ns_scalar_factorization_nonvacuous : ∃ (r : ℕ) (_ : 1 ≤ r), True :=
  ⟨4, by decide, trivial⟩

/-- `r = 2` and the weight `(2, 1)`. -/
theorem ns_nonneg_nonvacuous :
    ∃ (r : ℕ) (_ : 1 ≤ r) (lam : Fin r → ℕ) (_ : Antitone lam), True :=
  ⟨2, by decide, ![2, 1], by decide, trivial⟩

/-- `r = 2` and the vector weight `(1, 0)`. -/
theorem ns_massless_level_nonvacuous :
    ∃ (r : ℕ) (_ : 1 ≤ r) (lam : Fin r → ℕ) (_ : Antitone lam), True :=
  ⟨2, by decide, ![1, 0], by decide, trivial⟩

/-- `r = 4`. -/
theorem ns_gap_classification_nonvacuous : ∃ (r : ℕ) (_ : 1 ≤ r), True :=
  ⟨4, by decide, trivial⟩

/-- `r = 2` and the weight `(2, 1)`. -/
theorem ns_growth_nonvacuous :
    ∃ (r : ℕ) (_ : 1 ≤ r) (lam : Fin r → ℕ) (_ : Antitone lam), True :=
  ⟨2, by decide, ![2, 1], by decide, trivial⟩

/-- `r = 4`. -/
theorem ns_scalar_levels_nonvacuous : ∃ (r : ℕ) (_ : 1 ≤ r), True :=
  ⟨4, by decide, trivial⟩

/-- `r = 2` and the weight `(2, 1)`. -/
theorem ramond_law_nonvacuous :
    ∃ (r : ℕ) (_ : 1 ≤ r) (lam : Fin r → ℕ) (_ : Antitone lam), True :=
  ⟨2, by decide, ![2, 1], by decide, trivial⟩

/-- `r = 1`. -/
theorem ramond_derivation_nonvacuous : ∃ (_ : ℕ), True := ⟨1, trivial⟩

/-- `r = 2` and the weight `(2, 1)`. -/
theorem ramond_growth_by_derivation_nonvacuous :
    ∃ (r : ℕ) (lam : Fin r → ℕ) (_ : Antitone lam), True :=
  ⟨2, ![2, 1], by decide, trivial⟩

/-- The 3-form of `SO(9)`. -/
theorem critical_dimension_law_nonvacuous : ∃ (lam : Fin 4 → ℕ) (_ : Antitone lam), True :=
  ⟨![1, 1, 1, 0], by decide, trivial⟩

/-- `r = 2`. -/
theorem character_expansion_nonvacuous : ∃ (_ : ℕ), True := ⟨2, trivial⟩

/-- `r = 2`, the weight `(2, 1)` and the truncation of the degree `3` coefficient at `5`. -/
theorem partial_products_stable_nonvacuous :
    ∃ (r : ℕ) (_ : Fin r → ℕ) (n : ℕ) (K : ℕ) (_ : n ≤ K), True :=
  ⟨2, ![2, 1], 3, 5, by decide, trivial⟩

/-! ## Monomials, inverses and infinite products -/

theorem T_holds : ∃ x : T 1, x * e (fun _ => 1) = 1 :=
  ⟨e (fun _ => -1), by rw [e_mul]; exact e_zero⟩

theorem T_fails : ¬ ∀ x y : T 1, x = y := fun h => by
  have := congrArg (fun x : T 1 => x.coeff 0) (h (e 0) 0)
  simp [coeff_e] at this

theorem e_holds : e (![1, 2] : Fin 2 → ℤ) * e ![0, -2] = e ![1, 0] := by
  rw [e_mul]; congr 1; decide

theorem e_fails : ¬ e (![1, 0] : Fin 2 → ℤ) = e ![0, 1] := fun h => by
  have := congrArg (fun x : T 2 => x.coeff ![1, 0]) h
  simp only [coeff_e] at this
  revert this; decide

theorem inv1_holds : inv1 (1 - X : PowerSeries ℤ) * (1 - X) = 1 := inv1_mul_self (by simp)

theorem inv1_fails : ¬ inv1 (1 - X : PowerSeries ℤ) = 1 := fun h => by
  have := congrArg (coeff 1) h
  rw [coeff_one_inv1 (by simp)] at this
  simp [PowerSeries.coeff_one] at this

/-- In `(1 + X)(1 + X²)(1 + X³)` both `X · X²` and `X³` have degree `3`. -/
theorem infProd_holds : coeff 3 (infProd fun m => (1 + X ^ m : PowerSeries ℤ)) = 2 := by
  have h : ∏ m ∈ Finset.Icc 1 3, (1 + X ^ m : PowerSeries ℤ) =
      1 + X + X ^ 2 + 2 * X ^ 3 + X ^ 4 + X ^ 5 + X ^ 6 := by
    rw [show Finset.Icc 1 3 = {1, 2, 3} from rfl]
    simp; ring
  rw [infProd, PowerSeries.coeff_mk, h, show (2 : PowerSeries ℤ) = PowerSeries.C 2 from rfl]
  simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_one, PowerSeries.coeff_X]

theorem infProd_fails : ¬ infProd (fun m => (1 + X ^ m : PowerSeries ℤ)) = 1 := fun h => by
  have := congrArg (coeff 1) h
  rw [coeff_one_infProd] at this
  simp [PowerSeries.coeff_one] at this

/-! ## The character series for `D = 4` -/

theorem vw_holds : vw 2 (some (1, false)) = ![0, -2] := by decide

theorem vw_fails : ¬ vw 2 (some (1, false)) = vw 2 (some (1, true)) := by decide

/-- The trace of the vector representation of `SO(3)`. -/
theorem vdet_holds : coeff 1 (vdet 1 1 1) = 1 + e (fun _ => 2) + e (fun _ => -2) := by
  rw [coeff_one_vdet 1 1 one_ne_zero, ← sum_vw_one]
  simp

theorem vdet_fails : ¬ vdet 1 1 1 = vdet 1 2 1 := fun h => by
  have := congrArg (fun f => (coeff 1 f).coeff fun _ => (2 : ℤ)) h
  simp only [vdet_holds, coeff_one_vdet 1 2 two_ne_zero, ← e_zero] at this
  simp [coeff_e, funext_iff] at this

/-- The coefficient of `u` is the vector character minus the scalar character. -/
theorem nsFactor_holds : coeff 1 (nsFactor 1 1) = e (fun _ => 2) + e (fun _ => -2) := by
  rw [coeff_one_nsFactor, sum_vw_one]; ring

theorem nsFactor_fails : ¬ nsFactor 1 1 = 1 := fun h => by
  have := congrArg (fun f => (coeff 1 f).coeff fun _ => (2 : ℤ)) h
  simp only [nsFactor_holds] at this
  simp [coeff_e, funext_iff, PowerSeries.coeff_one] at this

theorem ZNS_holds : coeff 1 (ZNS 1) = e (fun _ => 2) + e (fun _ => -2) := by
  rw [coeff_one_ZNS, sum_vw_one]; ring

theorem ZNS_fails : ¬ ZNS 1 = 1 := fun h => by
  have := congrArg (fun f => (coeff 1 f).coeff fun _ => (2 : ℤ)) h
  simp only [ZNS_holds] at this
  simp [coeff_e, funext_iff, PowerSeries.coeff_one] at this

theorem rFactor_holds :
    coeff 1 (rFactor 1 1) = 2 * (e (fun _ => 2) + e (fun _ => -2)) := by
  rw [coeff_one_rFactor, sum_vw_one]; ring

theorem rFactor_fails : ¬ rFactor 1 1 = 1 := fun h => by
  have := congrArg (fun f => (coeff 1 f).coeff fun _ => (2 : ℤ)) h
  simp only [rFactor_holds, two_mul] at this
  simp [coeff_e, funext_iff, PowerSeries.coeff_one] at this

theorem spinor_holds : spinor 1 = e (fun _ => 1) + e (fun _ => -1) := spinor_one

theorem spinor_fails : ¬ spinor 1 = 1 := fun h => by
  have := congrArg (fun f : T 1 => f.coeff fun _ => (1 : ℤ)) h
  simp only [spinor_one, ← e_zero] at this
  simp [coeff_e, funext_iff] at this

theorem ZR2_holds : coeff 0 (ZR2 3) = spinor 3 := coeff_zero_ZR2 3

theorem ZR2_fails : ¬ coeff 0 (ZR2 1) = 1 := by
  rw [coeff_zero_ZR2]; exact spinor_fails

/-! ## Weyl's formula and multiplicities for `D = 4` -/

theorem weylDen_holds : weylDen 1 = 1 - e (fun _ => -2) := weylDen_one

theorem weylDen_fails : ¬ weylDen 1 = 1 := fun h => by
  have := congrArg (fun f : T 1 => f.coeff fun _ => (-2 : ℤ)) h
  simp only [weylDen_one, ← e_zero] at this
  simp [coeff_e, funext_iff] at this

theorem rho2_holds : rho2 3 = ![5, 3, 1] := by decide

theorem rho2_fails : ¬ rho2 3 = ![3, 2, 1] := by decide

/-- The numerator for the vector representation of `SO(3)` is its character
`x + 1 + x⁻¹` times the denominator. -/
theorem weylNum_holds :
    weylNum 1 (fun _ => 2) = (e (fun _ => 2) + 1 + e (fun _ => -2)) * weylDen 1 := by
  have h1 : e (fun _ => 2) * e (fun _ => -2) = (1 : T 1) := by rw [e_mul]; exact e_zero
  have h2 : e (fun _ => -2) * e (fun _ => -2) = (e (fun _ => -2 - 2) : T 1) := by
    rw [e_mul]; rfl
  rw [weylNum_one, weylDen_one]
  linear_combination h1 + h2

theorem weylNum_fails : ¬ weylNum 1 (fun _ => 2) = weylDen 1 := fun h => by
  have := congrArg (fun f : T 1 => f.coeff fun _ => (2 : ℤ)) h
  simp only [weylNum_one, weylDen_one, ← e_zero] at this
  simp [coeff_e, funext_iff] at this

/-- The trivial character contains the trivial representation once. -/
theorem mult_holds : mult 1 1 (fun _ => 0) = 1 := by
  rw [mult, one_mul, weylDen_one, ← e_zero]
  simp [coeff_e, funext_iff]

theorem mult_fails : ¬ mult 1 1 (fun _ => 2) = 1 := by
  rw [mult, one_mul, weylDen_one, ← e_zero]
  simp [coeff_e, funext_iff]

/-- The formal coefficient `-1` of the scalar at the massless level. -/
theorem cNS_holds : cNS 1 (fun _ => 0) 1 = -1 := (mNS_one_zero 0).trans (by decide)

theorem cNS_fails : ¬ cNS 1 (fun _ => 2) 1 = 1 := by
  rw [show cNS 1 (fun _ => 2) 1 = 0 from (mNS_one_zero 2).trans (by decide)]; decide

theorem MNS_holds : coeff 1 (MNS 1 fun _ => 1) = 1 := by
  rw [MNS, PowerSeries.coeff_mk]; exact (mNS_one_zero 1).trans (by decide)

theorem MNS_fails : ¬ MNS 1 (fun _ => 1) = 1 := fun h => by
  have := MNS_holds
  rw [h] at this
  simp [PowerSeries.coeff_one] at this

/-- The vector occurs at the massless level. -/
theorem mNS_holds : mNS 1 (fun _ => 1) 0 = 1 := (mNS_one_zero 1).trans (by decide)

theorem mNS_fails : ¬ 0 < mNS 1 (fun _ => 0) 0 := by
  rw [mNS_one_zero]; decide

theorem mR2_holds : mR2 1 (fun _ => 1) 1 = 2 := (mR2_one_one 1).trans (by decide)

theorem mR2_fails : ¬ mR2 1 (fun _ => 0) 1 = 2 := by
  rw [mR2_one_one]; decide

/-- The weight `(3/2)` of `Spin(3)` occurs once at the first massive level. -/
theorem mR_holds : mR 1 (fun _ => 1) 1 = 1 := by
  rw [mR, mR2_holds]; norm_num

/-- The basic spinor does not occur at the first massive level. -/
theorem mR_fails : ¬ 0 < mR 1 (fun _ => 0) 1 := by
  rw [mR, mR2_one_one]; norm_num

/-! ## First levels, gap sets and special weights -/

theorem IsFirstLevel_holds : IsFirstLevel 1 (fun N => (N : ℤ) - 2) 3 :=
  ⟨⟨by decide, by decide⟩, fun N hN => by
    have h := hN.2
    simp only at h
    omega⟩

theorem IsFirstLevel_fails : ¬ IsFirstLevel 1 (fun N => (N : ℤ) - 2) 4 := fun h => by
  have := h.2 IsFirstLevel_holds.1
  omega

/-- The multiplicities `0, 1, 0, 1, 1, 1, …` have the gap set `{1}`. -/
theorem gapSet_holds :
    gapSet 0 (fun N => if N = 0 ∨ N = 2 then (0 : ℤ) else 1) = {1} := by
  have h1 : IsFirstLevel 0 (fun N => if N = 0 ∨ N = 2 then (0 : ℤ) else 1) 1 :=
    ⟨⟨by decide, by decide⟩, fun N hN => by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; exact absurd hN.2 (by decide)
      · exact h⟩
  ext d
  constructor
  · rintro ⟨N0, h0, hd⟩
    obtain rfl := h0.unique h1
    simp only [ite_eq_left_iff, one_ne_zero, imp_false, not_not] at hd
    simp only [Set.mem_singleton_iff]
    omega
  · rintro rfl
    exact ⟨1, h1, by decide⟩

theorem gapSet_fails : ¬ 0 ∈ gapSet 0 (fun N => (N : ℤ)) := by
  rintro ⟨N0, h0, hd⟩
  have := h0.1.2
  simp only [add_zero] at hd this
  omega

theorem rect_holds : rect 3 2 2 = ![2, 2, 0] := by decide

theorem rect_fails : ¬ rect 3 2 2 = ![2, 0, 0] := by decide

theorem row_holds : row 3 5 = ![5, 0, 0] := by decide

theorem row_fails : ¬ row 3 5 = ![1, 1, 1] := by decide

theorem col_holds : col 4 3 = ![1, 1, 1, 0] := by decide

theorem col_fails : ¬ col 4 3 = ![3, 0, 0, 0] := by decide

theorem numParts_holds : numParts ![3, 1, 1, 0] = 2 := by decide

theorem numParts_fails : ¬ 2 ≤ numParts (rect 4 5 3) := by decide

/-! ## The exponents -/

theorem Lval_holds : Lval 3 ![2, 1, 0] = ![9, 5, 1] := by decide

theorem Lval_fails : ¬ Lval 3 ![2, 1, 0] = ![5, 3, 1] := by decide

theorem Lstar_holds : Lstar 3 ![2, 1, 0] = {1, 5, 9} ∧ Lstar 3 0 = {3, 5} := by decide

theorem Lstar_fails : ¬ 1 ∈ Lstar 3 0 := by decide

/-- The cells of `(3, 1)` contribute `1 + 2 + 2` and `1`. -/
theorem leadExp_holds : leadExp 2 ![3, 1] = 6 := by decide

theorem leadExp_fails : ¬ leadExp 2 ![1, 1] = 3 := by decide

theorem Ncount_holds : Ncount 2 1 3 = 2 ∧ Ncount 2 3 3 = 1 ∧ Ncount 2 9 3 = 0 := by decide

theorem Ncount_fails : ¬ Ncount 2 7 3 = 0 := by decide

/-- The exponents `0, 1, 2, 4` of `1 + u^3, …, 1 + u^9` for the scalar and `D = 10`. -/
theorem alphaT_holds : alphaT 4 0 2 = 0 ∧ alphaT 4 0 3 = 1 ∧ alphaT 4 0 4 = 2 ∧
    alphaT 4 0 5 = 4 := by decide

theorem alphaT_fails : ¬ alphaT 1 (row 1 1) 1 = 2 := by decide

theorem Ccount_holds : Ccount 4 3 = 4 ∧ Ccount 4 5 = 2 ∧ Ccount 4 8 = 0 := by decide

theorem Ccount_fails : ¬ Ccount 4 1 = 4 := by decide

theorem Dminus_holds : Dminus 3 0 1 = 2 := by decide

theorem Dminus_fails : ¬ Dminus 3 0 2 = 2 := by decide

theorem Dplus_holds : Dplus 3 0 2 = 1 := by decide

theorem Dplus_fails : ¬ Dplus 3 0 1 = 1 := by decide

/-- The exponents `1, 1, 3, 4` of the even factors for the scalar and `D = 10`. -/
theorem betaT_holds : betaT 4 0 2 = 1 ∧ betaT 4 0 3 = 1 ∧ betaT 4 0 4 = 3 ∧
    betaT 4 0 5 = 4 := by decide

theorem betaT_fails : ¬ betaT 3 ![2, 1, 0] 1 = 0 := by decide

/-- For `D = 4` and the row `(2)` the product starts with `(1 + u)^2`. -/
theorem nsProduct_holds : coeff 1 (nsProduct 1 (row 1 2)) = 2 := by
  have h : (alphaT 1 (row 1 2) 1).toNat = 2 := by decide
  rw [nsProduct, coeff_one_mul', coeff_zero_inv1, coeff_zero_infProd,
    coeff_one_inv1 (coeff_zero_infProd _), coeff_one_infProd, coeff_one_infProd, h]
  have h1 : coeff 1 ((1 + X ^ (2 * 1 - 1) : PowerSeries ℤ) ^ 2) = 2 := by
    rw [pow_two, coeff_one_mul']
    simp [PowerSeries.coeff_one]
  have h2 : (betaT 1 (row 1 2) 1).toNat = 0 := by decide
  rw [h1, h2]
  simp [PowerSeries.coeff_one]

theorem nsProduct_fails : ¬ nsProduct 1 (row 1 2) = 1 := fun h => by
  have := nsProduct_holds
  rw [h] at this
  simp [PowerSeries.coeff_one] at this

/-! ## The Fock superalgebra -/

/-- Odd generators anticommute. -/
theorem Fock_holds : ∀ i j, fer 1 0 i * fer 1 3 j + fer 1 3 j * fer 1 0 i = (0 : Fock 1) := by
  intro i j
  rw [fer, fer, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    ← TensorProduct.tmul_add, ExteriorAlgebra.ι_add_mul_swap, TensorProduct.tmul_zero]

theorem fer_holds : fer 1 2 0 * fer 1 2 0 = 0 := by
  rw [fer, Algebra.TensorProduct.tmul_mul_tmul, ExteriorAlgebra.ι_sq_zero,
    TensorProduct.tmul_zero]

/-- Odd generators are not zero. -/
theorem fer_fails : ¬ fer 1 2 0 = 0 := fun h => by
  have h1 := Algebra.TensorProduct.includeRight_injective (R := ℂ)
    (A := MvPolynomial (ℕ × Fin (2 * 1)) ℂ) (B := ExteriorAlgebra ℂ ((ℕ × Fin (2 * 1)) →₀ ℂ))
    (FaithfulSMul.algebraMap_injective _ _)
    (h.trans (map_zero Algebra.TensorProduct.includeRight).symm)
  rw [ExteriorAlgebra.ι_eq_zero_iff] at h1
  simp at h1

theorem Fock_fails : ¬ ∀ x : Fock 1, x = 0 := fun h => fer_fails (h _)

theorem bos_holds : bos 1 0 0 * fer 1 2 1 = fer 1 2 1 * bos 1 0 0 := by
  rw [fer, bos, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  simp

/-- The square of an even generator is not zero. -/
theorem bos_fails : ¬ bos 1 2 0 * bos 1 2 0 = 0 := fun h => by
  rw [bos, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h
  have h1 := Algebra.TensorProduct.includeLeft_injective (R := ℂ) (S := ℂ)
    (A := MvPolynomial (ℕ × Fin (2 * 1)) ℂ) (B := ExteriorAlgebra ℂ ((ℕ × Fin (2 * 1)) →₀ ℂ))
    (FaithfulSMul.algebraMap_injective _ _)
    (h.trans (map_zero Algebra.TensorProduct.includeLeft).symm)
  simp at h1

theorem IsModeShift_holds : IsModeShift 1 (modeShift 1) := isModeShift_modeShift 1

/-- The identity is not a derivation. -/
theorem IsModeShift_fails : ¬ IsModeShift 1 LinearMap.id := fun h => by
  have h1 := h.1 (fer 1 2 0) 1
  simp only [LinearMap.id_apply, mul_one] at h1
  exact fer_fails (by simpa using h1)

/-! ## Highest weight vectors -/

theorem bos_ne_zero : bos 1 2 0 ≠ 0 := fun h => bos_fails (by rw [h, mul_zero])

theorem fer_ne_zero : fer 1 0 1 ≠ 0 := fun h => by
  have h1 := Algebra.TensorProduct.includeRight_injective (R := ℂ)
    (A := MvPolynomial (ℕ × Fin (2 * 1)) ℂ) (B := ExteriorAlgebra ℂ ((ℕ × Fin (2 * 1)) →₀ ℂ))
    (FaithfulSMul.algebraMap_injective _ _)
    (h.trans (map_zero Algebra.TensorProduct.includeRight).symm)
  rw [ExteriorAlgebra.ι_eq_zero_iff] at h1
  simp at h1

theorem IsMatrixAction_holds : IsMatrixAction 1 1 (act 1) := isMatrixAction_iff.2 rfl

/-- The unit matrix does not act as zero. -/
theorem IsMatrixAction_fails : ¬ IsMatrixAction 1 1 0 := fun h => by
  have h1 := h.2.1 2 0
  rw [LinearMap.zero_apply] at h1
  exact bos_ne_zero (h1.trans (by simp [Matrix.one_apply])).symm

theorem IsDegree_holds : IsDegree 1 (degOp 1) := isDegree_iff.2 rfl

theorem IsDegree_fails : ¬ IsDegree 1 0 := fun h => by
  have h1 := h.2.1 2 0
  rw [LinearMap.zero_apply] at h1
  rcases smul_eq_zero.1 h1.symm with h2 | h2
  · norm_num at h2
  · exact bos_ne_zero h2

theorem symplecticForm_holds : symplecticForm 1 0 1 = 1 ∧ symplecticForm 1 1 0 = -1 := by
  simp [symplecticForm]

theorem symplecticForm_fails : ¬ symplecticForm 1 1 0 = 1 := by
  rw [symplecticForm_holds.2]; norm_num

theorem cartanMatrix_holds : cartanMatrix 1 (fun _ => 3) 1 1 = -3 := by simp [cartanMatrix]

theorem cartanMatrix_fails : ¬ cartanMatrix 1 (fun _ => 3) 1 1 = 3 := by
  rw [cartanMatrix_holds]; norm_num

/-- The root vector of `2 ε_1`. -/
theorem IsRaising_holds : IsRaising 1 (yM 0 0) := raising_eM (p := (0, 0, true)) (by simp [posC])

theorem IsRaising_fails : ¬ IsRaising 1 1 := fun h => by
  have h1 := h.2 0 0 (by simp)
  exact lt_irrefl _ h1

/-- The vector `b_{-1}^1` belongs to `e_1` and has the weight `(1)`. -/
theorem highestWeightSpace_holds : fer 1 0 0 ∈ highestWeightSpace 1 (fun _ => 1) 1 := by
  rw [mem_highestWeightSpace]
  refine ⟨(degOp_fer 0 0).trans (by simp [dg]), fun t => ?_, fun A hA => ?_⟩
  · rw [act_fer, Fin.sum_univ_two]; simp [cartanMatrix]
  · have h0 : A 0 0 = 0 := by by_contra h; exact lt_irrefl _ (hA.2 0 0 h)
    have h1 : A 1 0 = 0 := by by_contra h; have := hA.2 1 0 h; simp at this
    rw [act_fer, Fin.sum_univ_two, h0, h1, zero_smul, zero_smul, add_zero]

/-- The vector `b_{-1}^2` belongs to `f_1` and has the weight `(-1)`. -/
theorem highestWeightSpace_fails : ¬ fer 1 0 1 ∈ highestWeightSpace 1 (fun _ => 1) 1 := fun h => by
  have h1 := (mem_highestWeightSpace.1 h).2.1 fun _ => 1
  rw [act_fer, Fin.sum_univ_two] at h1
  have h2 : (2 : ℂ) • fer 1 0 1 = 0 := by
    have h3 : (-1 : ℂ) • fer 1 0 1 = fer 1 0 1 := by simpa [cartanMatrix] using h1
    calc (2 : ℂ) • fer 1 0 1 = fer 1 0 1 - (-1 : ℂ) • fer 1 0 1 := by module
      _ = 0 := by rw [h3, sub_self]
  exact fer_ne_zero ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

end

end OpenSuperstringRowOddColumnGap.Sanity
