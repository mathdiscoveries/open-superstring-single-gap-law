/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.Defs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Low coefficients of the series

Coefficients of degree `0` and `1` of `inv1`, of `infProd` and of the two character series, and rules for
products and coefficients of monomials.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries

/-- Products of monomials, used in every computation with characters. -/
theorem e_mul {r : ℕ} (v w : Fin r → ℤ) : e v * e w = e (v + w) := by
  simp [e, AddMonoidAlgebra.single_mul_single]

/-- The unit of the Laurent polynomial ring as a monomial. -/
theorem e_zero {r : ℕ} : (e 0 : T r) = 1 := rfl

/-- Reads off a coefficient of a monomial. -/
theorem coeff_e {r : ℕ} (v w : Fin r → ℤ) : (e v).coeff w = if v = w then 1 else 0 := by
  classical
  simp [e, Finsupp.single_apply]

section general

variable {R : Type*} [CommRing R]

/-- `inv1` inverts a series with constant coefficient `1`. -/
theorem inv1_mul_self {f : PowerSeries R} (h : constantCoeff f = 1) : inv1 f * f = 1 :=
  PowerSeries.invOfUnit_mul f 1 (by simpa using h)

/-- The constant coefficient of `inv1`, for the low coefficients of the factors. -/
theorem coeff_zero_inv1 (f : PowerSeries R) : coeff 0 (inv1 f) = 1 := by
  simp [inv1]

/-- The constant coefficient is multiplicative. -/
theorem coeff_zero_mul' (f g : PowerSeries R) : coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  simp

/-- A monomial of positive degree added to `1`, in degree `0`. -/
theorem coeff_zero_one_add_monomial {k : ℕ} (hk : k ≠ 0) (a : R) :
    coeff 0 (1 + monomial k a) = 1 := by
  rw [map_add, PowerSeries.coeff_monomial, ite_eq_right hk.symm, PowerSeries.coeff_zero_one, add_zero]

/-- The Cauchy product in degree `1`. -/
theorem coeff_one_mul' (f g : PowerSeries R) :
    coeff 1 (f * g) = coeff 0 f * coeff 1 g + coeff 1 f * coeff 0 g := by
  rw [PowerSeries.coeff_mul]
  simp [Finset.antidiagonal]

/-- The coefficient of degree `1` of `inv1`. -/
theorem coeff_one_inv1 {f : PowerSeries R} (h : coeff 0 f = 1) :
    coeff 1 (inv1 f) = -coeff 1 f := by
  have h1 := congrArg (coeff 1) (inv1_mul_self (f := f) (by simpa using h))
  rw [coeff_one_mul', coeff_zero_inv1, h] at h1
  simp [PowerSeries.coeff_one] at h1
  linear_combination h1

/-- The infinite product has constant coefficient `1`. -/
theorem coeff_zero_infProd (f : ℕ → PowerSeries R) : coeff 0 (infProd f) = 1 := by
  simp [infProd]

/-- Only the first factor contributes in degree `1`. -/
theorem coeff_one_infProd (f : ℕ → PowerSeries R) : coeff 1 (infProd f) = coeff 1 (f 1) := by
  simp [infProd]

/-- A finite product of series with constant coefficient `1`, in degrees `0` and `1`. -/
theorem coeff_prod_one_add {ι : Type*} (s : Finset ι) (f : ι → PowerSeries R)
    (h : ∀ i ∈ s, coeff 0 (f i) = 1) :
    coeff 0 (∏ i ∈ s, f i) = 1 ∧ coeff 1 (∏ i ∈ s, f i) = ∑ i ∈ s, coeff 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [PowerSeries.coeff_one]
  | insert a s ha ih =>
    obtain ⟨h0, h1⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ha0 := h a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨?_, ?_⟩
    · rw [coeff_zero_mul', h0, ha0, mul_one]
    · rw [coeff_one_mul', h0, h1, ha0]; ring

end general

/-- The determinant has constant coefficient `1`. -/
theorem coeff_zero_vdet (r k : ℕ) (hk : k ≠ 0) (c : ℤ) : coeff 0 (vdet r k c) = 1 :=
  (coeff_prod_one_add _ _ fun _ _ =>
    coeff_zero_one_add_monomial hk _).1

/-- The determinant in degree `1`: the trace if `k = 1`. -/
theorem coeff_one_vdet (r k : ℕ) (hk : k ≠ 0) (c : ℤ) :
    coeff 1 (vdet r k c) = if k = 1 then ∑ w, c • e (vw r w) else 0 := by
  rw [vdet, (coeff_prod_one_add _ _ fun _ _ =>
    coeff_zero_one_add_monomial hk _).2]
  by_cases h : k = 1
  · subst h; simp [PowerSeries.coeff_one]
  · simp [PowerSeries.coeff_one, PowerSeries.coeff_monomial, h, Ne.symm h]

/-- The first Neveu-Schwarz factor in degree `1`. -/
theorem coeff_one_nsFactor (r : ℕ) : coeff 1 (nsFactor r 1) = ∑ w, e (vw r w) - 1 := by
  have h2 : coeff 0 (1 + X ^ 1 : PowerSeries (T r)) = 1 := by simp
  simp only [nsFactor, coeff_one_mul', coeff_zero_mul', coeff_zero_inv1]
  rw [show 2 * 1 - 1 = 1 from rfl, coeff_one_inv1 h2, coeff_one_inv1 (coeff_zero_vdet r _ (by simp) _),
    coeff_one_vdet r _ (by simp), coeff_one_vdet r _ (by simp), coeff_zero_vdet r _ (by simp)]
  simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  ring

/-- The Neveu-Schwarz series in degree `1`: the vector character minus the scalar one. -/
theorem coeff_one_ZNS (r : ℕ) : coeff 1 (ZNS r) = ∑ w, e (vw r w) - 1 := by
  rw [ZNS, coeff_one_infProd, coeff_one_nsFactor]

/-- The first Ramond factor in degree `1`. -/
theorem coeff_one_rFactor (r : ℕ) : coeff 1 (rFactor r 1) = 2 * ∑ w, e (vw r w) - 2 := by
  have h2 : coeff 0 (1 + X ^ 1 : PowerSeries (T r)) = 1 := by simp
  simp only [rFactor, coeff_one_mul', coeff_zero_mul', coeff_zero_inv1]
  rw [coeff_one_inv1 h2, coeff_one_inv1 (coeff_zero_vdet r _ (by simp) _),
    coeff_one_vdet r _ (by simp), coeff_one_vdet r _ (by simp), coeff_zero_vdet r _ (by simp)]
  simp [PowerSeries.coeff_one]
  ring

/-- Twice the Ramond series in degree `0`. -/
theorem coeff_zero_ZR2 (r : ℕ) : coeff 0 (ZR2 r) = spinor r := by
  rw [ZR2, PowerSeries.coeff_C_mul, coeff_zero_infProd, mul_one]

/-- Twice the Ramond series in degree `1`. -/
theorem coeff_one_ZR2 (r : ℕ) : coeff 1 (ZR2 r) = spinor r * (2 * ∑ w, e (vw r w) - 2) := by
  rw [ZR2, PowerSeries.coeff_C_mul, coeff_one_infProd, coeff_one_rFactor]

end OpenSuperstringRowOddColumnGap
