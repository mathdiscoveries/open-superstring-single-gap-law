/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.ModeKernel
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Matrices acting on the Ramond Fock superalgebra

Every matrix `A` of size `2r` acts on the Fock superalgebra by the derivation that sends the generator with
upper index `i` to the combination of the generators of the same kind and mode with the coefficients
`A j i`. This is a representation of the Lie algebra of matrices.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open Finset

noncomputable section

open scoped TensorProduct

variable {r : ℕ}

/-- The matrices that act on the upper index `i`. -/
abbrev Mat (r : ℕ) : Type := Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ

/-- The action of a matrix on the span of the odd generators. -/
def actOdd (A : Mat r) : OddSpan r →ₗ[ℂ] OddSpan r :=
  Finsupp.lsum ℂ fun p => ∑ j, A j p.2 • Finsupp.lsingle (p.1, j)

theorem actOdd_single (A : Mat r) (m : ℕ) (i : Fin (2 * r)) :
    actOdd A (Finsupp.single (m, i) 1) = ∑ j, A j i • Finsupp.single (m, j) 1 := by
  simp [actOdd]

/-- The dual number lift of `actOdd`, as in `oddLift`. -/
def actLift (A : Mat r) : ExteriorAlgebra ℂ (OddSpan r) →ₐ[ℂ]
    TrivSqZeroExt (ExteriorAlgebra ℂ (OddSpan r)) (ExteriorAlgebra ℂ (OddSpan r)) :=
  ExteriorAlgebra.lift ℂ
    ⟨{ toFun := fun v => TrivSqZeroExt.inl (ExteriorAlgebra.ι ℂ v) +
          TrivSqZeroExt.inr (ExteriorAlgebra.ι ℂ (actOdd A v))
       map_add' := fun v w => by ext <;> simp
       map_smul' := fun c v => by ext <;> simp },
      fun v => by
        ext
        · simp
        · simp [add_comm]⟩

theorem actLift_ι (A : Mat r) (v : OddSpan r) :
    actLift A (ExteriorAlgebra.ι ℂ v) = TrivSqZeroExt.inl (ExteriorAlgebra.ι ℂ v) +
      TrivSqZeroExt.inr (ExteriorAlgebra.ι ℂ (actOdd A v)) := by
  simp [actLift]

theorem fst_actLift (A : Mat r) (x : ExteriorAlgebra ℂ (OddSpan r)) : (actLift A x).fst = x := by
  have h : (TrivSqZeroExt.fstHom ℂ (ExteriorAlgebra ℂ (OddSpan r))
      (ExteriorAlgebra ℂ (OddSpan r))).comp (actLift A) = AlgHom.id ℂ _ := by
    apply ExteriorAlgebra.hom_ext
    ext v
    simp [actLift_ι]
  exact DFunLike.congr_fun h x

/-- The derivation of the Fock superalgebra given by the matrix `A`. -/
def act (A : Mat r) : Fock r →ₗ[ℂ] Fock r :=
  TensorProduct.map (MvPolynomial.mkDerivation ℂ fun p : ℕ × Fin (2 * r) =>
      ∑ j, A j p.2 • (MvPolynomial.X (p.1, j) : MvPolynomial (ℕ × Fin (2 * r)) ℂ)).toLinearMap
      LinearMap.id +
    TensorProduct.map LinearMap.id
      ((TrivSqZeroExt.sndHom _ _).restrictScalars ℂ ∘ₗ (actLift A).toLinearMap)

theorem leib_act (A : Mat r) : Leib (act A) := by
  intro x y
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']; abel
  | tmul p v =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']; abel
    | tmul q w =>
      simp only [act, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        map_mul, LinearMap.restrictScalars_apply, TrivSqZeroExt.sndHom_apply,
        TrivSqZeroExt.snd_mul, fst_actLift, Derivation.coeFn_coe,
        Derivation.leibniz, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, add_mul, mul_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
        mul_comm q]
      abel

theorem act_bos (A : Mat r) (m : ℕ) (i : Fin (2 * r)) :
    act A (bos r m i) = ∑ j, A j i • bos r m j := by
  simp [act, bos, TensorProduct.smul_tmul', TensorProduct.sum_tmul]

theorem act_fer (A : Mat r) (m : ℕ) (i : Fin (2 * r)) :
    act A (fer r m i) = ∑ j, A j i • fer r m j := by
  have h : ExteriorAlgebra.ι ℂ (actOdd A (Finsupp.single (m, i) 1)) =
      ∑ j, A j i • ExteriorAlgebra.ι ℂ (Finsupp.single (m, j) (1 : ℂ)) := by
    rw [actOdd_single, map_sum]; simp only [map_smul]
  rw [fer, act, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]
  simp [actLift_ι, h, fer, TensorProduct.tmul_sum]

theorem act_add (A B : Mat r) : act (A + B) = act A + act B := by
  refine Leib.ext (leib_act _) (fun x y => ?_) (fun m i => ?_) fun m i => ?_
  · simp only [LinearMap.add_apply, leib_act A x y, leib_act B x y, add_mul, mul_add]; abel
  · simp only [LinearMap.add_apply, act_bos, Matrix.add_apply, add_smul, sum_add_distrib]
  · simp only [LinearMap.add_apply, act_fer, Matrix.add_apply, add_smul, sum_add_distrib]

theorem act_smul (c : ℂ) (A : Mat r) : act (c • A) = c • act A := by
  refine Leib.ext (leib_act _) ((leib_act _).smul c) (fun m i => ?_) fun m i => ?_
  · simp only [LinearMap.smul_apply, act_bos, Matrix.smul_apply, smul_sum, smul_assoc]
  · simp only [LinearMap.smul_apply, act_fer, Matrix.smul_apply, smul_sum, smul_assoc]

/-- The action as a linear map in the matrix. -/
def actL (r : ℕ) : Mat r →ₗ[ℂ] Module.End ℂ (Fock r) where
  toFun := act
  map_add' := act_add
  map_smul' := act_smul

theorem act_act_bos (A B : Mat r) (m : ℕ) (i : Fin (2 * r)) :
    act A (act B (bos r m i)) = act (A * B) (bos r m i) := by
  simp only [act_bos, map_sum, map_smul, smul_sum, smul_smul, Matrix.mul_apply, sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_comm (B k i)]

theorem act_act_fer (A B : Mat r) (m : ℕ) (i : Fin (2 * r)) :
    act A (act B (fer r m i)) = act (A * B) (fer r m i) := by
  simp only [act_fer, map_sum, map_smul, smul_sum, smul_smul, Matrix.mul_apply, sum_smul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by rw [mul_comm (B k i)]

theorem act_sub (A B : Mat r) : act (A - B) = act A - act B := by
  have h : A - B = A + (-1 : ℂ) • B := by rw [neg_one_smul, sub_eq_add_neg]
  rw [h, act_add, act_smul]; ext x; simp [sub_eq_add_neg]

/-- The action is a representation of the Lie algebra of matrices. -/
theorem act_comm (A B : Mat r) : act A ∘ₗ act B - act B ∘ₗ act A = act (A * B - B * A) := by
  refine Leib.ext (Leib.comm (leib_act A) (leib_act B)) (leib_act _) (fun m i => ?_) fun m i => ?_
  · rw [act_sub, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      act_act_bos, act_act_bos]
  · rw [act_sub, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      act_act_fer, act_act_fer]

/-- The degree operator commutes with the matrices. -/
theorem deg_act (A : Mat r) : degOp r ∘ₗ act A - act A ∘ₗ degOp r = 0 := by
  have h0 : Leib (0 : Fock r →ₗ[ℂ] Fock r) := fun x y => by simp
  refine Leib.ext (Leib.comm (leib_genDer _ _) (leib_act A)) h0 (fun m i => ?_) fun m i => ?_
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, act_bos, degOp, genDer_bos, map_sum, map_smul,
      id, smul_sum, LinearMap.zero_apply]
    rw [sub_eq_zero]; exact sum_congr rfl fun j _ => smul_comm _ _ _
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, act_fer, degOp, genDer_fer, map_sum, map_smul,
      id, smul_sum, LinearMap.zero_apply]
    rw [sub_eq_zero]; exact sum_congr rfl fun j _ => smul_comm _ _ _

/-- The mode-shifting derivation commutes with the matrices. -/
theorem shift_act {D : Fock r →ₗ[ℂ] Fock r} (hD : IsModeShift r D) (A : Mat r) :
    D ∘ₗ act A - act A ∘ₗ D = 0 := by
  have h0 : Leib (0 : Fock r →ₗ[ℂ] Fock r) := fun x y => by simp
  refine Leib.ext (Leib.comm hD.1 (leib_act A)) h0 (fun m i => ?_) fun m i => ?_
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, act_bos, hD.2.1, map_sum, map_smul,
      smul_sum, LinearMap.zero_apply]
    rw [sub_eq_zero]; exact sum_congr rfl fun j _ => smul_comm _ _ _
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, act_fer, hD.2.2, map_sum, map_smul,
      smul_sum, LinearMap.zero_apply]
    rw [sub_eq_zero]; exact sum_congr rfl fun j _ => smul_comm _ _ _

end

end OpenSuperstringRowOddColumnGap
