/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.Defs
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Tactic.Abel

/-!
# The mode-shifting derivation exists

The derivation is built from its two parts: a derivation of the polynomial algebra, and a derivation of
the exterior algebra read off from an algebra map into the dual numbers.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

noncomputable section

open scoped TensorProduct

/-- The span of the odd generators. -/
abbrev OddSpan (r : ℕ) : Type := (ℕ × Fin (2 * r)) →₀ ℂ

/-- The mode shift on the span of the odd generators. -/
def shiftLin (r : ℕ) : OddSpan r →ₗ[ℂ] OddSpan r :=
  Finsupp.lsum ℂ fun p => ((p.1 : ℂ) + 1) • Finsupp.lsingle (p.1 + 1, p.2)

/-- The value of the shift on a generator. -/
theorem shiftLin_single (r m : ℕ) (i : Fin (2 * r)) :
    shiftLin r (Finsupp.single (m, i) 1) = ((m : ℂ) + 1) • Finsupp.single (m + 1, i) 1 := by
  simp [shiftLin]

/-- The algebra map `x ↦ x + ε D(x)` of the exterior algebra into its dual numbers. -/
def oddLift (r : ℕ) : ExteriorAlgebra ℂ (OddSpan r) →ₐ[ℂ]
    TrivSqZeroExt (ExteriorAlgebra ℂ (OddSpan r)) (ExteriorAlgebra ℂ (OddSpan r)) :=
  ExteriorAlgebra.lift ℂ
    ⟨{ toFun := fun v => TrivSqZeroExt.inl (ExteriorAlgebra.ι ℂ v) +
          TrivSqZeroExt.inr (ExteriorAlgebra.ι ℂ (shiftLin r v))
       map_add' := fun v w => by ext <;> simp
       map_smul' := fun c v => by ext <;> simp },
      fun v => by
        ext
        · simp
        · simp [add_comm]⟩

/-- The value of `oddLift` on a generator. -/
theorem oddLift_ι (r : ℕ) (v : OddSpan r) :
    oddLift r (ExteriorAlgebra.ι ℂ v) = TrivSqZeroExt.inl (ExteriorAlgebra.ι ℂ v) +
      TrivSqZeroExt.inr (ExteriorAlgebra.ι ℂ (shiftLin r v)) := by
  simp [oddLift]

/-- The first component of `oddLift` is the identity, which turns multiplicativity into the Leibniz
rule. -/
theorem fst_oddLift (r : ℕ) (x : ExteriorAlgebra ℂ (OddSpan r)) : (oddLift r x).fst = x := by
  have h : (TrivSqZeroExt.fstHom ℂ (ExteriorAlgebra ℂ (OddSpan r))
      (ExteriorAlgebra ℂ (OddSpan r))).comp (oddLift r) = AlgHom.id ℂ _ := by
    apply ExteriorAlgebra.hom_ext
    ext v
    simp [oddLift_ι]
  exact DFunLike.congr_fun h x

/-- The derivation on the odd generators. -/
def oddShift (r : ℕ) : ExteriorAlgebra ℂ (OddSpan r) →ₗ[ℂ] ExteriorAlgebra ℂ (OddSpan r) :=
  (TrivSqZeroExt.sndHom _ _).restrictScalars ℂ ∘ₗ (oddLift r).toLinearMap

/-- The Leibniz rule on the exterior algebra. -/
theorem oddShift_mul (r : ℕ) (x y : ExteriorAlgebra ℂ (OddSpan r)) :
    oddShift r (x * y) = oddShift r x * y + x * oddShift r y := by
  simp [oddShift, fst_oddLift, add_comm]

/-- The derivation on the even generators. -/
def evenShift (r : ℕ) : Derivation ℂ (MvPolynomial (ℕ × Fin (2 * r)) ℂ)
    (MvPolynomial (ℕ × Fin (2 * r)) ℂ) :=
  MvPolynomial.mkDerivation ℂ fun p => ((p.1 : ℂ) + 1) • MvPolynomial.X (p.1 + 1, p.2)

/-- The mode-shifting derivation of the Ramond Fock superalgebra. -/
def modeShift (r : ℕ) : Fock r →ₗ[ℂ] Fock r :=
  TensorProduct.map (evenShift r).toLinearMap LinearMap.id +
    TensorProduct.map LinearMap.id (oddShift r)

/-- The derivation on a pure tensor. -/
theorem modeShift_tmul (r : ℕ) (p : MvPolynomial (ℕ × Fin (2 * r)) ℂ)
    (w : ExteriorAlgebra ℂ (OddSpan r)) :
    modeShift r (p ⊗ₜ w) = evenShift r p ⊗ₜ w + p ⊗ₜ oddShift r w := by
  simp [modeShift]

/-- Existence of the mode-shifting derivation of Step 3.2 of the written proof. -/
theorem isModeShift_modeShift (r : ℕ) : IsModeShift r (modeShift r) := by
  refine ⟨fun x y => ?_, fun m i => ?_, fun m i => ?_⟩
  · induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']; abel
    | tmul p v =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']; abel
      | tmul q w =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, modeShift_tmul, oddShift_mul,
          Derivation.leibniz, smul_eq_mul, add_mul, mul_add, TensorProduct.add_tmul,
          TensorProduct.tmul_add, mul_comm q]
        abel
  · have h : oddShift r 1 = 0 := by simp [oddShift]
    simp [bos, modeShift_tmul, h, evenShift, TensorProduct.smul_tmul']
  · have h : oddShift r (ExteriorAlgebra.ι ℂ (Finsupp.single (m, i) 1)) =
        ((m : ℂ) + 1) • ExteriorAlgebra.ι ℂ (Finsupp.single (m + 1, i) 1) := by
      rw [← map_smul, ← shiftLin_single]
      simp [oddShift, oddLift_ι]
    rw [fer, fer, modeShift_tmul, h, TensorProduct.tmul_smul]
    simp

end

end OpenSuperstringRowOddColumnGap
