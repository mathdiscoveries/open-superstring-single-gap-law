/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.Defs
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Abel

/-!
# The Laplace operator on Laurent polynomials

On Laurent polynomials with complex coefficients the Laplace operator multiplies `e^μ` by `μ · μ`. Suppose
that a Laurent polynomial `X` satisfies the relations that the traces of the Casimir operator give for a
character on its generalized eigenspace for a number `c`. Suppose also that the product `R` of `e^ρ` and all
`1 - e^(-α)`, for `α` in a finite family of roots, satisfies `lap R = κ R` for a number `κ`. Then
`lap (R X) = (κ + c) R X` (`lap_rootNum_mul`). `HighestWeight` applies this to characters.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open Finset

noncomputable section

variable {r : ℕ}

/-- Laurent polynomials in `r` variables with complex coefficients. The exponent vector is the weight
itself, not its double. -/
abbrev LC (r : ℕ) : Type := AddMonoidAlgebra ℂ (Fin r → ℤ)

/-- The monomial `e^μ`. -/
def ec (μ : Fin r → ℤ) : LC r := AddMonoidAlgebra.single μ 1

theorem ec_mul (μ ν : Fin r → ℤ) : ec μ * ec ν = ec (μ + ν) := by
  rw [ec, ec, ec, AddMonoidAlgebra.single_mul_single, one_mul]

theorem ec_zero : ec (0 : Fin r → ℤ) = 1 := rfl

theorem coeff_ec_mul (μ ν : Fin r → ℤ) (p : LC r) : (ec μ * p).coeff ν = p.coeff (ν - μ) := by
  rw [ec]
  refine (AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (ν - μ) fun m' _ => ?_).trans (one_mul _)
  constructor
  · intro h; rw [← h]; abel
  · intro h; rw [h]; abel

/-- The scalar product of two integer vectors. -/
def dot (μ ν : Fin r → ℤ) : ℤ := ∑ i, μ i * ν i

theorem dot_add_left (μ ν κ : Fin r → ℤ) : dot (μ + ν) κ = dot μ κ + dot ν κ := by
  simp [dot, add_mul, sum_add_distrib]

theorem dot_add_right (μ ν κ : Fin r → ℤ) : dot κ (μ + ν) = dot κ μ + dot κ ν := by
  simp [dot, mul_add, sum_add_distrib]

theorem dot_comm (μ ν : Fin r → ℤ) : dot μ ν = dot ν μ := by simp [dot, mul_comm]

/-- The operator that multiplies the coefficient at `μ` by `φ μ`. -/
def wmul (φ : (Fin r → ℤ) → ℂ) : LC r →ₗ[ℂ] LC r where
  toFun p := .ofCoeff (Finsupp.onFinset p.coeff.support (fun μ => φ μ * p.coeff μ) fun μ h =>
    Finsupp.mem_support_iff.2 (right_ne_zero_of_mul h))
  map_add' p q := by ext μ; simp [mul_add]
  map_smul' c p := by ext μ; simp; ring

theorem coeff_wmul (φ : (Fin r → ℤ) → ℂ) (p : LC r) (μ : Fin r → ℤ) :
    (wmul φ p).coeff μ = φ μ * p.coeff μ := rfl

theorem wmul_ec (φ : (Fin r → ℤ) → ℂ) (μ : Fin r → ℤ) : wmul φ (ec μ) = φ μ • ec μ := by
  classical
  ext ν
  rw [coeff_wmul, ec, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, smul_eq_mul]
  split_ifs with h
  · rw [h]
  · simp

theorem lc_induction {P : LC r → Prop} (h0 : P 0) (hadd : ∀ p q, P p → P q → P (p + q))
    (hs : ∀ (c : ℂ) μ, P (c • ec μ)) (p : LC r) : P p := by
  have h : ∀ f : (Fin r → ℤ) →₀ ℂ, P (.ofCoeff f) := fun f => by
    induction f using Finsupp.induction_linear with
    | zero => exact h0
    | add f g hf hg => exact hadd _ _ hf hg
    | single μ c =>
      have := hs c μ
      rwa [ec, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one] at this
  exact h p.coeff

/-- The operator `x_i ∂/∂x_i`. -/
def dd (i : Fin r) : LC r →ₗ[ℂ] LC r := wmul fun μ => (μ i : ℂ)

/-- The Laplace operator `∑_i (x_i ∂/∂x_i)²`. -/
def lap : LC r →ₗ[ℂ] LC r := wmul fun μ => ((dot μ μ : ℤ) : ℂ)

theorem dd_mul (i : Fin r) (p q : LC r) : dd i (p * q) = dd i p * q + p * dd i q := by
  induction p using lc_induction with
  | h0 => simp
  | hadd p p' hp hp' => simp only [add_mul, map_add, hp, hp']; abel
  | hs c μ =>
    induction q using lc_induction with
    | h0 => simp
    | hadd q q' hq hq' => simp only [mul_add, map_add, hq, hq']; abel
    | hs d ν =>
      simp only [smul_mul_assoc, mul_smul_comm, map_smul, ec_mul, dd, wmul_ec, Pi.add_apply]
      push_cast
      module

theorem lap_mul (p q : LC r) :
    lap (p * q) = lap p * q + (2 : ℂ) • ∑ i, dd i p * dd i q + p * lap q := by
  induction p using lc_induction with
  | h0 => simp
  | hadd p p' hp hp' =>
    simp only [add_mul, map_add, hp, hp', sum_add_distrib, smul_add]; abel
  | hs c μ =>
    induction q using lc_induction with
    | h0 => simp
    | hadd q q' hq hq' => simp only [mul_add, map_add, hq, hq', sum_add_distrib, smul_add]; abel
    | hs d ν =>
      have h : ∑ i, dd i (c • ec μ) * dd i (d • ec ν) = (c * d * (dot μ ν : ℤ)) • ec (μ + ν) := by
        rw [dot]; push_cast; rw [mul_sum, sum_smul]
        refine sum_congr rfl fun i _ => ?_
        simp only [smul_mul_assoc, mul_smul_comm, map_smul, ec_mul, dd, wmul_ec]
        module
      rw [h]
      simp only [smul_mul_assoc, mul_smul_comm, map_smul, ec_mul, lap, wmul_ec, dot_add_left,
        dot_add_right, dot_comm ν μ]
      push_cast
      module

variable {Ω : Type*} [DecidableEq Ω]

/-- The product of `1 - e^(-α)` over the roots with index in `s`. -/
def rootProd (α : Ω → Fin r → ℤ) (s : Finset Ω) : LC r := ∏ p ∈ s, (1 - ec (-α p))

theorem dd_one (i : Fin r) : dd i (1 : LC r) = 0 := by
  rw [← ec_zero, dd, wmul_ec]; simp

theorem dd_rootProd (α : Ω → Fin r → ℤ) (i : Fin r) (s : Finset Ω) : dd i (rootProd α s) =
    ∑ p ∈ s, (α p i : ℂ) • (ec (-α p) * rootProd α (s.erase p)) := by
  induction s using Finset.induction_on with
  | empty => simp [rootProd, dd_one]
  | insert a s ha ih =>
    rw [rootProd, prod_insert ha, dd_mul, sum_insert ha, erase_insert ha]
    change _ * rootProd α s + _ * dd i (rootProd α s) = _
    rw [ih, map_sub, dd_one, dd, wmul_ec, mul_sum]
    congr 1
    · simp
    · refine sum_congr rfl fun p hp => ?_
      have hap : a ≠ p := fun h => ha (h ▸ hp)
      rw [erase_insert_of_ne hap, rootProd, rootProd, prod_insert (fun h => ha (mem_of_mem_erase h)),
        mul_smul_comm]
      congr 1; ring

/-- The product `e^ρ ∏ (1 - e^(-α))`. -/
def rootNum (α : Ω → Fin r → ℤ) (ρ : Fin r → ℤ) (Φ : Finset Ω) : LC r := ec ρ * rootProd α Φ

/-- `RootAction.coeff_eigen` uses this for the character of one generalized eigenspace. -/
theorem lap_rootNum_mul {α : Ω → Fin r → ℤ} {ρ : Fin r → ℤ} {Φ : Finset Ω} {κ c : ℂ}
    (hR : lap (rootNum α ρ Φ) = κ • rootNum α ρ Φ) {X : LC r} {G : Ω → LC r}
    (hG : ∀ p ∈ Φ, G p = ec (-α p) * (G p + ∑ i, (α p i : ℂ) • dd i X))
    (hX : c • X = lap X + (2 : ℂ) • ∑ i, (ρ i : ℂ) • dd i X + (2 : ℂ) • ∑ p ∈ Φ, G p) :
    lap (rootNum α ρ Φ * X) = (κ + c) • (rootNum α ρ Φ * X) := by
  set R := rootNum α ρ Φ with hRd
  have hd : ∀ i, dd i R = (ρ i : ℂ) • R +
      ∑ p ∈ Φ, (α p i : ℂ) • (ec (-α p) * (ec ρ * rootProd α (Φ.erase p))) := fun i => by
    rw [hRd, rootNum, dd_mul, dd_rootProd, dd, wmul_ec, smul_mul_assoc, mul_sum]
    congr 1
    refine sum_congr rfl fun p _ => ?_
    rw [mul_smul_comm]; congr 1; ring
  have hp : ∀ p ∈ Φ, R * G p =
      ∑ i, (α p i : ℂ) • (ec (-α p) * (ec ρ * rootProd α (Φ.erase p)) * dd i X) := fun p hp => by
    have h1 : R = (1 - ec (-α p)) * (ec ρ * rootProd α (Φ.erase p)) := by
      rw [hRd, rootNum, rootProd, rootProd, ← mul_prod_erase _ _ hp]; ring
    have h2 : (1 - ec (-α p)) * G p = ec (-α p) * ∑ i, (α p i : ℂ) • dd i X := by
      linear_combination hG p hp
    calc _ = (ec ρ * rootProd α (Φ.erase p)) * ((1 - ec (-α p)) * G p) := by rw [h1]; ring
      _ = (ec (-α p) * (ec ρ * rootProd α (Φ.erase p))) * ∑ i, (α p i : ℂ) • dd i X := by
        rw [h2]; ring
      _ = _ := by rw [mul_sum]; exact sum_congr rfl fun i _ => mul_smul_comm _ _ _
  have hs : ∑ i, dd i R * dd i X = R * (∑ i, (ρ i : ℂ) • dd i X + ∑ p ∈ Φ, G p) := by
    rw [mul_add, mul_sum, mul_sum, sum_congr rfl hp, sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [hd, add_mul, sum_mul, smul_mul_assoc, mul_smul_comm]
    congr 1
    exact sum_congr rfl fun p _ => smul_mul_assoc _ _ _
  rw [lap_mul, hR, hs, add_smul, ← mul_smul_comm c R X, hX, smul_mul_assoc]
  simp only [mul_add, mul_smul_comm, smul_add]
  abel

end

end OpenSuperstringRowOddColumnGap
