/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.LowCoeff
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# The first levels for `D = 4`

For `r = 1` the characters of degree `0` and `1` are written out, which gives explicit multiplicities
at the levels `0` and `1`. They are used only to test the definitions.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries

/-- A vector with one entry. -/
theorem single_fin_one (a : ℤ) : (Pi.single 0 a : Fin 1 → ℤ) = fun _ => a := by
  funext i; fin_cases i; simp

/-- The trace of the vector representation for `r = 1`. -/
theorem sum_vw_one : ∑ w, e (vw 1 w) = 1 + e (fun _ => 2) + e (fun _ => -2) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp [vw, single_fin_one, e_zero, add_assoc]

/-- The spinor character for `r = 1`. -/
theorem spinor_one : spinor 1 = e (fun _ => 1) + e (fun _ => -1) := by
  simp [spinor, single_fin_one]

/-- The Weyl denominator for `r = 1`. -/
theorem weylDen_one : weylDen 1 = 1 - e (fun _ => -2) := by
  have h : (Finset.univ.filter fun j : Fin 1 => (0 : Fin 1) < j) = ∅ := by decide
  rw [weylDen, Fin.prod_univ_one, Fin.prod_univ_one, h, Finset.prod_empty, mul_one,
    single_fin_one]

/-- The Weyl numerator for `r = 1`. -/
theorem weylNum_one (a : ℤ) :
    weylNum 1 (fun _ => a) = e (fun _ => a) - e (fun _ => -a - 2) := by
  rw [weylNum, Fintype.sum_unique,
    ← (Equiv.funUnique (Fin 1) ℤˣ).symm.sum_comp, UnitsInt.univ,
    Finset.sum_pair (by decide)]
  rw [sub_eq_add_neg]
  congr 1
  · simp
  · have h : (fun _ : Fin 1 => -rho2 1 0 + -a - rho2 1 0) = fun _ => -a - 2 := by
      funext i; simp [rho2]; ring
    simp [Subsingleton.elim _ (0 : Fin 1), h]

/-- The massless level of the Neveu-Schwarz series times the denominator. -/
theorem massless_one : coeff 1 (ZNS 1) * weylDen 1 =
    e (fun _ => 2) + e (fun _ => -2) - 1 - e (fun _ => -4) := by
  rw [coeff_one_ZNS, sum_vw_one, weylDen_one]
  have h1 : e (fun _ => 2) * e (fun _ => -2) = (1 : T 1) := by rw [e_mul]; exact e_zero
  have h2 : e (fun _ => -2) * e (fun _ => -2) = (e (fun _ => -4) : T 1) := by rw [e_mul]; rfl
  linear_combination -h1 - h2

/-- The Ramond level `0`, without the factor `1/2`, times the denominator. -/
theorem ramond_zero_one : coeff 0 (ZR2 1) * weylDen 1 =
    e (fun _ => 1) - e (fun _ => -3) := by
  rw [coeff_zero_ZR2, spinor_one, weylDen_one]
  have h1 : e (fun _ => 1) * e (fun _ => -2) = (e (fun _ => -1) : T 1) := by rw [e_mul]; rfl
  have h2 : e (fun _ => -1) * e (fun _ => -2) = (e (fun _ => -3) : T 1) := by rw [e_mul]; rfl
  linear_combination -h1 - h2

/-- The Ramond level `1`, without the factor `1/2`, times the denominator. -/
theorem ramond_one_one : coeff 1 (ZR2 1) * weylDen 1 =
    e (fun _ => 3) + e (fun _ => 3) - (e (fun _ => -5) + e (fun _ => -5)) := by
  have h0 := ramond_zero_one
  rw [coeff_zero_ZR2] at h0
  rw [coeff_one_ZR2, sum_vw_one, mul_right_comm, h0]
  have h1 : e (fun _ => 1) * e (fun _ => 2) = (e (fun _ => 3) : T 1) := by rw [e_mul]; rfl
  have h2 : e (fun _ => 1) * e (fun _ => -2) = (e (fun _ => -1) : T 1) := by rw [e_mul]; rfl
  have h3 : e (fun _ => -3) * e (fun _ => 2) = (e (fun _ => -1) : T 1) := by rw [e_mul]; rfl
  have h4 : e (fun _ => -3) * e (fun _ => -2) = (e (fun _ => -5) : T 1) := by rw [e_mul]; rfl
  linear_combination 2 * h1 + 2 * h2 - 2 * h3 - 2 * h4

/-- Compares two monomials for `r = 1`. -/
theorem coeff_e_one (a b : ℤ) :
    (e (fun _ => a) : T 1).coeff (fun _ => b) = if a = b then 1 else 0 := by
  rw [coeff_e]
  exact if_congr ⟨fun h => congrFun h 0, fun h => by rw [h]⟩ rfl rfl

/-- The massless multiplicities for `r = 1`. -/
theorem mNS_one_zero (k : ℕ) :
    mNS 1 (fun _ => k) 0 = (if k = 1 then 1 else 0) - if k = 0 then 1 else 0 := by
  have h : (1 : T 1) = e (fun _ => 0) := rfl
  rw [mNS, cNS, mult, show 2 * 0 + 1 = 1 from rfl, massless_one, h]
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.sub_apply,
    Finsupp.add_apply, coeff_e_one]
  split_ifs <;> omega

/-- Twice the Ramond multiplicities at the massless level for `r = 1`. -/
theorem mR2_one_zero (k : ℕ) : mR2 1 (fun _ => k) 0 = if k = 0 then 1 else 0 := by
  rw [mR2, mult, ramond_zero_one]
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_e_one]
  split_ifs <;> omega

/-- Twice the Ramond multiplicities at the first massive level for `r = 1`. -/
theorem mR2_one_one (k : ℕ) : mR2 1 (fun _ => k) 1 = if k = 1 then 2 else 0 := by
  rw [mR2, mult, ramond_one_one]
  simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.sub_apply,
    Finsupp.add_apply, coeff_e_one]
  split_ifs <;> omega

end OpenSuperstringRowOddColumnGap
