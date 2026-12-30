/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.FockAct
public import OpenSuperstringRowOddColumnGap.Laplace
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Matrices of the symplectic Lie algebra

The root vectors of `sp(2r)` and the elements of its Cartan subalgebra as `2r × 2r` matrices, the
commutators of these matrices that the later modules need, the symplectic form, and the map `th`, which is
twice the projection of a matrix to `sp(2r)`. The action of matrices on the Ramond Fock superalgebra is in
`FockAct`. The weight spaces and the Casimir operator are in `SpCasimir`.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open Finset

noncomputable section

variable {r : ℕ}

/-! ## Indices -/

/-- The index of `e_(a+1)`. -/
def pI (a : Fin r) : Fin (2 * r) := ⟨a.val, by omega⟩

/-- The index of `f_(a+1)`. -/
def nI (a : Fin r) : Fin (2 * r) := ⟨a.val + r, by omega⟩

theorem pI_inj {a b : Fin r} : pI a = pI b ↔ a = b := by simp [pI, Fin.ext_iff]

theorem nI_inj {a b : Fin r} : nI a = nI b ↔ a = b := by simp [nI, Fin.ext_iff]

theorem pI_ne_nI (a b : Fin r) : pI a ≠ nI b := by
  simp only [pI, nI, Ne, Fin.ext_iff]; omega

theorem nI_ne_pI (a b : Fin r) : nI a ≠ pI b := (pI_ne_nI b a).symm

theorem index_cases (i : Fin (2 * r)) : (∃ a : Fin r, i = pI a) ∨ ∃ a : Fin r, i = nI a := by
  by_cases h : i.val < r
  · exact .inl ⟨⟨i, h⟩, rfl⟩
  · exact .inr ⟨⟨i.val - r, by omega⟩, Fin.ext (by simp only [nI]; omega)⟩

theorem sum_index {M : Type*} [AddCommMonoid M] (x : Fin (2 * r) → M) :
    ∑ i, x i = ∑ a : Fin r, (x (pI a) + x (nI a)) := by
  rw [sum_add_distrib, ← (finSumFinEquiv.trans (finCongr (two_mul r).symm)).sum_comp x,
    Fintype.sum_sum_type]
  congr 1
  refine sum_congr rfl fun a _ => congrArg x (Fin.ext ?_)
  simp [nI, add_comm]

/-! ## The root vectors -/

/-- The matrix unit. -/
abbrev mu (i j : Fin (2 * r)) : Mat r := Matrix.single i j 1

theorem mu_mul (i j k l : Fin (2 * r)) : mu i j * mu k l = if j = k then mu i l else 0 := by
  split_ifs with h
  · rw [h, mu, mu, Matrix.single_mul_single_same, one_mul]
  · rw [mu, mu, Matrix.single_mul_single_of_ne _ _ _ _ h]

/-- The root vector for `ε_a - ε_b`; for `a = b` it is the Cartan element dual to `ε_a`. -/
def xM (a b : Fin r) : Mat r := mu (pI a) (pI b) - mu (nI b) (nI a)

/-- The root vector for `ε_a + ε_b`. -/
def yM (a b : Fin r) : Mat r := mu (pI a) (nI b) + mu (pI b) (nI a)

/-- The root vector for `-ε_a - ε_b`. -/
def zM (a b : Fin r) : Mat r := mu (nI a) (pI b) + mu (nI b) (pI a)

theorem yM_comm (a b : Fin r) : yM a b = yM b a := add_comm _ _

theorem zM_comm (a b : Fin r) : zM a b = zM b a := add_comm _ _

theorem x_x (a b : Fin r) (h : a ≠ b) : xM a b * xM b a - xM b a * xM a b = xM a a - xM b b := by
  simp only [xM, mul_sub, sub_mul, mu_mul, pI_inj, nI_inj, pI_ne_nI, nI_ne_pI, h, h.symm, ite_true,
    ite_false]
  abel

theorem y_z (a b : Fin r) (h : a ≠ b) : yM a b * zM a b - zM a b * yM a b = xM a a + xM b b := by
  simp only [xM, yM, zM, mul_add, add_mul, mu_mul, pI_inj, nI_inj, h, h.symm, ite_true, ite_false]
  abel

theorem y_z_self (a : Fin r) : yM a a * zM a a - zM a a * yM a a = (4 : ℂ) • xM a a := by
  simp only [xM, yM, zM, mul_add, add_mul, mu_mul, ite_true]
  module

/-- `1` if the two indices agree and `0` otherwise. -/
def dl (c a : Fin r) : ℂ := if c = a then 1 else 0

theorem h_x (c a b : Fin r) : xM c c * xM a b - xM a b * xM c c = (dl c a - dl c b) • xM a b := by
  simp only [xM, mul_sub, sub_mul, mu_mul, pI_inj, nI_inj, pI_ne_nI, nI_ne_pI, ite_false, dl]
  split_ifs <;> (subst_vars; first | module | simp_all)

theorem h_y (c a b : Fin r) : xM c c * yM a b - yM a b * xM c c = (dl c a + dl c b) • yM a b := by
  simp only [xM, yM, mul_sub, sub_mul, mul_add, add_mul, mu_mul, pI_inj, nI_inj, nI_ne_pI,
    ite_false, dl]
  split_ifs <;> (subst_vars; first | module | simp_all)

theorem h_z (c a b : Fin r) : xM c c * zM a b - zM a b * xM c c = (-(dl c a + dl c b)) • zM a b := by
  simp only [xM, zM, mul_sub, sub_mul, mul_add, add_mul, mu_mul, pI_inj, nI_inj, pI_ne_nI,
    ite_false, dl]
  split_ifs <;> (subst_vars; first | module | simp_all)

/-! ## The symplectic form -/

theorem form_pI (a : Fin r) (j : Fin (2 * r)) :
    symplecticForm r (pI a) j = if j = nI a then 1 else 0 := by
  have h1 : (pI a).val + r = j.val ↔ j = nI a := by simp only [pI, nI, Fin.ext_iff]; omega
  have h2 : ¬j.val + r = (pI a).val := by simp only [pI, nI]; omega
  simp only [symplecticForm, h1, h2, ite_false]

theorem form_nI (a : Fin r) (j : Fin (2 * r)) :
    symplecticForm r (nI a) j = if j = pI a then -1 else 0 := by
  have h1 : j.val + r = (nI a).val ↔ j = pI a := by simp only [pI, nI, Fin.ext_iff]; omega
  have h2 : ¬(nI a).val + r = j.val := by simp only [pI, nI]; omega
  simp only [symplecticForm, h1, h2, ite_false]

theorem form_pI' (a : Fin r) (j : Fin (2 * r)) :
    symplecticForm r j (pI a) = if j = nI a then -1 else 0 := by
  have h1 : (pI a).val + r = j.val ↔ j = nI a := by simp only [pI, nI, Fin.ext_iff]; omega
  have h2 : ¬j.val + r = (pI a).val := by simp only [pI, nI]; omega
  simp only [symplecticForm, h1, h2, ite_false]

theorem form_nI' (a : Fin r) (j : Fin (2 * r)) :
    symplecticForm r j (nI a) = if j = pI a then 1 else 0 := by
  have h1 : j.val + r = (nI a).val ↔ j = pI a := by simp only [pI, nI, Fin.ext_iff]; omega
  have h2 : ¬(nI a).val + r = j.val := by simp only [pI, nI]; omega
  simp only [symplecticForm, h1, h2, ite_false]

theorem form_mul_pI (M : Mat r) (a : Fin r) (j : Fin (2 * r)) :
    (symplecticForm r * M) (pI a) j = M (nI a) j := by simp [Matrix.mul_apply, form_pI]

theorem form_mul_nI (M : Mat r) (a : Fin r) (j : Fin (2 * r)) :
    (symplecticForm r * M) (nI a) j = -M (pI a) j := by simp [Matrix.mul_apply, form_nI]

theorem mul_form_pI (M : Mat r) (a : Fin r) (j : Fin (2 * r)) :
    (M * symplecticForm r) j (pI a) = -M j (nI a) := by simp [Matrix.mul_apply, form_pI']

theorem mul_form_nI (M : Mat r) (a : Fin r) (j : Fin (2 * r)) :
    (M * symplecticForm r) j (nI a) = M j (pI a) := by simp [Matrix.mul_apply, form_nI']

theorem form_sq : symplecticForm r * symplecticForm r = -1 := by
  ext i j
  rcases index_cases i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    simp [Matrix.mul_apply, form_pI, form_nI, Matrix.one_apply, eq_comm, neg_ite]

/-- Twice the projection of a matrix to `sp(2r)`. -/
def th (M : Mat r) : Mat r := M + symplecticForm r * M.transpose * symplecticForm r

theorem th_of_sp {A : Mat r} (h : A.transpose * symplecticForm r + symplecticForm r * A = 0) :
    symplecticForm r * A.transpose * symplecticForm r = A := by
  rw [mul_assoc, eq_neg_of_add_eq_zero_left h, mul_neg, ← mul_assoc, form_sq, neg_mul, one_mul, neg_neg]

/-- The projection is equivariant under `sp(2r)`. -/
theorem th_bracket {A : Mat r} (h : A.transpose * symplecticForm r + symplecticForm r * A = 0)
    (M : Mat r) : A * th M - th M * A = th (A * M - M * A) := by
  set J := symplecticForm r with hJ
  have h1 : A.transpose * J = -(J * A) := eq_neg_of_add_eq_zero_left h
  have h2 : J * A.transpose = -(A * J) := by
    have h3 : J * (A.transpose * J) * J = J * -(J * A) * J := by rw [h1]
    have h4 : J * (A.transpose * J) * J = -(J * A.transpose) := by
      rw [mul_assoc, mul_assoc, form_sq, mul_neg, mul_one, mul_neg]
    have h5 : J * -(J * A) * J = A * J := by
      rw [mul_neg, ← mul_assoc, form_sq, neg_mul, neg_mul, neg_mul, one_mul, neg_neg]
    rw [h4, h5] at h3
    rw [← h3, neg_neg]
  rw [th, th, ← hJ, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul]
  have e1 : J * (M.transpose * A.transpose - A.transpose * M.transpose) * J =
      J * M.transpose * (A.transpose * J) - (J * A.transpose) * M.transpose * J := by noncomm_ring
  rw [e1, h1, h2]
  noncomm_ring

theorem th_pp (a b : Fin r) : th (mu (pI a) (pI b)) = xM a b := by
  rw [th, xM, sub_eq_add_neg]; congr 1
  ext i j
  rcases index_cases i with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases index_cases j with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;>
    simp [form_mul_pI, form_mul_nI, mul_form_pI, mul_form_nI, Matrix.single_apply, pI_inj, nI_inj,
      pI_ne_nI, nI_ne_pI, and_comm]

theorem th_nn (a b : Fin r) : th (mu (nI a) (nI b)) = -xM b a := by
  have : -xM b a = mu (nI a) (nI b) + -mu (pI b) (pI a) := by rw [xM]; abel
  rw [th, this]; congr 1
  ext i j
  rcases index_cases i with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases index_cases j with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;>
    simp [form_mul_pI, form_mul_nI, mul_form_pI, mul_form_nI, Matrix.single_apply, pI_inj, nI_inj,
      pI_ne_nI, nI_ne_pI, and_comm]

theorem th_pn (a b : Fin r) : th (mu (pI a) (nI b)) = yM a b := by
  rw [th, yM]; congr 1
  ext i j
  rcases index_cases i with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases index_cases j with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;>
    simp [form_mul_pI, form_mul_nI, mul_form_pI, mul_form_nI, Matrix.single_apply, pI_inj, nI_inj,
      pI_ne_nI, nI_ne_pI, and_comm]

theorem th_np (a b : Fin r) : th (mu (nI a) (pI b)) = zM a b := by
  rw [th, zM]; congr 1
  ext i j
  rcases index_cases i with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases index_cases j with ⟨d, rfl⟩ | ⟨d, rfl⟩ <;>
    simp [form_mul_pI, form_mul_nI, mul_form_pI, mul_form_nI, Matrix.single_apply, pI_inj, nI_inj,
      pI_ne_nI, nI_ne_pI, and_comm]

end

end OpenSuperstringRowOddColumnGap
