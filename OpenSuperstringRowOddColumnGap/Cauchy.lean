/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Cauchy's determinant

The determinant of the matrix `1 / (x a + z c)` over a field, for distinct `z c` and nonzero sums
`x a + z c`. It is evaluated by two Vandermonde determinants. The written proof uses this formula in Step 1.3.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open Finset

variable {K : Type*} [Field K] {n : ℕ}

/-- The polynomial `∏_{c' ≠ c} (X + z c')`. -/
noncomputable def cauchyPoly (z : Fin n → K) (c : Fin n) : Polynomial K :=
  ∏ c' ∈ {c}ᶜ, (Polynomial.X + Polynomial.C (z c'))

theorem eval_cauchyPoly (z : Fin n → K) (c : Fin n) (y : K) :
    (cauchyPoly z c).eval y = ∏ c' ∈ {c}ᶜ, (y + z c') := by
  simp [cauchyPoly, Polynomial.eval_prod]

theorem natDegree_cauchyPoly (z : Fin n → K) (c : Fin n) : (cauchyPoly z c).natDegree < n := by
  have hn : 0 < n := Fin.pos c
  refine lt_of_le_of_lt (Polynomial.natDegree_prod_le _ _) ?_
  simp only [Polynomial.natDegree_X_add_C, sum_const, smul_eq_mul, mul_one, card_compl,
    Fintype.card_fin, card_singleton]
  omega

theorem det_eval_cauchyPoly (z y : Fin n → K) :
    (Matrix.of fun a c => (cauchyPoly z c).eval (y a)).det =
      (Matrix.vandermonde y).det *
        (Matrix.of fun k c : Fin n => (cauchyPoly z c).coeff k).det := by
  rw [← Matrix.det_mul]
  congr 1
  ext a c
  rw [Matrix.mul_apply, Matrix.of_apply,
    Polynomial.eval_eq_sum_range' (natDegree_cauchyPoly z c), Finset.sum_range]
  exact Finset.sum_congr rfl fun k _ => by rw [Matrix.of_apply, Matrix.vandermonde_apply, mul_comm]

theorem det_coeff_cauchyPoly {z : Fin n → K} (hz : Function.Injective z) :
    (Matrix.of fun k c : Fin n => (cauchyPoly z c).coeff k).det =
      ∏ i, ∏ j ∈ Ioi i, (z j - z i) := by
  have h := det_eval_cauchyPoly z fun a => -z a
  have h1 : (Matrix.of fun a c => (cauchyPoly z c).eval (-z a)) =
      Matrix.diagonal fun c => ∏ c' ∈ {c}ᶜ, (z c' - z c) := by
    ext a c
    rw [Matrix.of_apply, eval_cauchyPoly]
    rcases eq_or_ne a c with rfl | hne
    · rw [Matrix.diagonal_apply_eq]
      exact Finset.prod_congr rfl fun _ _ => by ring
    · rw [Matrix.diagonal_apply_ne _ hne]
      exact Finset.prod_eq_zero (i := a) (by simpa using hne) (by ring)
  have h2 : ∏ i, ∏ j ∈ Ioi i, (z i - z j) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj =>
      sub_ne_zero.2 (hz.ne (ne_of_lt (mem_Ioi.1 hj)))
  rw [h1, Matrix.det_diagonal, Matrix.det_vandermonde,
    ← Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag fun j i => z j - z i] at h
  have h3 : ∏ i, ∏ j ∈ Ioi i, (-z j - -z i) = ∏ i, ∏ j ∈ Ioi i, (z i - z j) :=
    Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring
  rw [h3] at h
  apply mul_left_cancel₀ h2
  rw [← h]
  simp only [Finset.prod_mul_distrib]
  ring

/-- **Cauchy's determinant.** -/
theorem det_cauchy {x z : Fin n → K} (hz : Function.Injective z) (h : ∀ a c, x a + z c ≠ 0) :
    (Matrix.of fun a c => (x a + z c)⁻¹).det * ∏ a, ∏ c, (x a + z c) =
      ∏ i, ∏ j ∈ Ioi i, ((x j - x i) * (z j - z i)) := by
  have h1 := det_eval_cauchyPoly z x
  have h2 : (Matrix.of fun a c => (cauchyPoly z c).eval (x a)) =
      Matrix.of fun a c => (∏ c', (x a + z c')) * (Matrix.of fun a c => (x a + z c)⁻¹) a c := by
    ext a c
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, eval_cauchyPoly,
      ← Finset.prod_compl_mul_prod {c}, Finset.prod_singleton, mul_assoc, mul_inv_cancel₀ (h a c),
      mul_one]
  rw [h2, Matrix.det_mul_column, det_coeff_cauchyPoly hz, Matrix.det_vandermonde] at h1
  rw [mul_comm, h1, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [← Finset.prod_mul_distrib]

end OpenSuperstringRowOddColumnGap
