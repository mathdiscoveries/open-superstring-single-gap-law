/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.Laplace
public import Mathlib.Algebra.DirectSum.LinearMap
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Highest weight vectors and characters

A vector space with finitely many finite-dimensional weight spaces, raising and lowering operators for a
set of positive roots and a Casimir operator is described by the structure `RootAction`. The main result
`finrank_hw` has three hypotheses on the roots: `e^ρ` times the product of `1 - e^(-α)` over the positive
roots is multiplied by `ρ · ρ` under the Laplace operator, and `ρ · α > 0` and `α · α > 0` for each positive
root `α`. It says that for a dominant weight `λ` the vectors of weight `λ` that all raising operators
kill form a space whose dimension is the coefficient of `e^λ` in the character times the product of
`1 - e^(-α)` over the positive roots. For a semisimple Lie algebra this is what complete reducibility and
Weyl's character formula give together. The proof uses neither: it splits the space by the generalized
eigenvalues of the Casimir operator and takes traces over the weight spaces.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open Finset Module

noncomputable section

variable {r : ℕ} {Ω : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Weight spaces `U μ`, finite-dimensional and zero outside the finite set `S`, with raising operators
`e p` and lowering operators `f p` for the roots `α p`, `p ∈ Φ`, whose commutator acts on `U μ` as `α p · μ`,
and an operator `C` that commutes with them and acts on `U μ` as `μ · μ + 2 ρ · μ + 2 ∑ f p e p`. -/
structure RootAction (V : Type*) [AddCommGroup V] [Module ℂ V] (α : Ω → Fin r → ℤ) (ρ : Fin r → ℤ)
    (Φ : Finset Ω) where
  /-- The weight spaces. -/
  U : (Fin r → ℤ) → Submodule ℂ V
  /-- A finite set that contains all weights. -/
  S : Finset (Fin r → ℤ)
  zero : ∀ μ, μ ∉ S → U μ = ⊥
  fin : ∀ μ, FiniteDimensional ℂ (U μ)
  /-- The raising operators. -/
  e : Ω → End ℂ V
  /-- The lowering operators. -/
  f : Ω → End ℂ V
  /-- The Casimir operator. -/
  C : End ℂ V
  e_mem : ∀ p ∈ Φ, ∀ μ, ∀ x ∈ U μ, e p x ∈ U (μ + α p)
  f_mem : ∀ p ∈ Φ, ∀ μ, ∀ x ∈ U (μ + α p), f p x ∈ U μ
  comm : ∀ p ∈ Φ, ∀ μ, ∀ x ∈ U μ, e p (f p x) = f p (e p x) + ((dot (α p) μ : ℤ) : ℂ) • x
  C_e : ∀ p ∈ Φ, Commute C (e p)
  C_f : ∀ p ∈ Φ, Commute C (f p)
  cas : ∀ μ, ∀ x ∈ U μ, C x = ((dot μ μ + 2 * dot ρ μ : ℤ) : ℂ) • x + (2 : ℂ) • ∑ p ∈ Φ, f p (e p x)

namespace RootAction

variable {α : Ω → Fin r → ℤ} {ρ : Fin r → ℤ} {Φ : Finset Ω} (A : RootAction V α ρ Φ)

/-- The part of `U μ` in the generalized eigenspace of the Casimir operator for `c`. -/
def W (c : ℂ) (μ : Fin r → ℤ) : Submodule ℂ V := A.U μ ⊓ A.C.maxGenEigenspace c

theorem W_le (c : ℂ) (μ : Fin r → ℤ) : A.W c μ ≤ A.U μ := inf_le_left

instance (c : ℂ) (μ : Fin r → ℤ) : FiniteDimensional ℂ (A.W c μ) :=
  haveI := A.fin μ
  Submodule.finiteDimensional_of_le (A.W_le c μ)

theorem e_W {p : Ω} (hp : p ∈ Φ) (c : ℂ) (μ : Fin r → ℤ) : ∀ x ∈ A.W c μ, A.e p x ∈ A.W c (μ + α p) :=
  fun x hx => ⟨A.e_mem p hp μ x hx.1, End.mapsTo_maxGenEigenspace_of_comm (A.C_e p hp) c hx.2⟩

theorem f_W {p : Ω} (hp : p ∈ Φ) (c : ℂ) (μ : Fin r → ℤ) : ∀ x ∈ A.W c (μ + α p), A.f p x ∈ A.W c μ :=
  fun x hx => ⟨A.f_mem p hp μ x hx.1, End.mapsTo_maxGenEigenspace_of_comm (A.C_f p hp) c hx.2⟩

theorem C_U (μ : Fin r → ℤ) : ∀ x ∈ A.U μ, A.C x ∈ A.U μ := fun x hx => by
  rw [A.cas μ x hx]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _
    (Submodule.sum_mem _ fun p hp => A.f_mem p hp μ _ (A.e_mem p hp μ x hx)))

theorem C_W (c : ℂ) (μ : Fin r → ℤ) : ∀ x ∈ A.W c μ, A.C x ∈ A.W c μ :=
  fun x hx => ⟨A.C_U μ x hx.1, End.mapsTo_maxGenEigenspace_of_comm (Commute.refl A.C) c hx.2⟩

open Classical in
/-- `f p e p` on `W c μ`, and zero for an index outside `Φ`. -/
def feW (c : ℂ) (μ : Fin r → ℤ) (p : Ω) : End ℂ (A.W c μ) :=
  if hp : p ∈ Φ then ((A.f p).restrict (A.f_W hp c μ)) ∘ₗ ((A.e p).restrict (A.e_W hp c μ)) else 0

theorem coe_feW {p : Ω} (hp : p ∈ Φ) (c : ℂ) (μ : Fin r → ℤ) (x : A.W c μ) :
    (A.feW c μ p x : V) = A.f p (A.e p x) := by
  rw [feW, dite_eq_left hp]; rfl

/-- The dimension of `W c μ`. -/
def m (c : ℂ) (μ : Fin r → ℤ) : ℂ := (finrank ℂ (A.W c μ) : ℂ)

/-- The trace of `f p e p` on `W c μ`. -/
def g (c : ℂ) (p : Ω) (μ : Fin r → ℤ) : ℂ := LinearMap.trace ℂ (A.W c μ) (A.feW c μ p)

theorem W_eq_bot (c : ℂ) {μ : Fin r → ℤ} (h : μ ∉ A.S) : A.W c μ = ⊥ :=
  le_bot_iff.1 ((A.W_le c μ).trans_eq (A.zero μ h))

theorem m_zero (c : ℂ) {μ : Fin r → ℤ} (h : μ ∉ A.S) : A.m c μ = 0 := by
  rw [m, A.W_eq_bot c h, finrank_bot, Nat.cast_zero]

theorem g_zero (c : ℂ) (p : Ω) {μ : Fin r → ℤ} (h : μ ∉ A.S) : A.g c p μ = 0 := by
  have : Subsingleton (A.W c μ) := by rw [A.W_eq_bot c h]; infer_instance
  rw [g, Subsingleton.elim (A.feW c μ p) 0, map_zero]

/-- Cyclicity of the trace replaces the theory of root strings. -/
theorem g_step (c : ℂ) {p : Ω} (hp : p ∈ Φ) (μ : Fin r → ℤ) :
    A.g c p μ = A.g c p (μ + α p) + ((dot (α p) (μ + α p) : ℤ) : ℂ) * A.m c (μ + α p) := by
  rw [g, feW, dite_eq_left hp, LinearMap.trace_comp_comm']
  have : ((A.e p).restrict (A.e_W hp c μ)) ∘ₗ ((A.f p).restrict (A.f_W hp c μ)) =
      A.feW c (μ + α p) p + ((dot (α p) (μ + α p) : ℤ) : ℂ) • LinearMap.id := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [LinearMap.add_apply, Submodule.coe_add, A.coe_feW hp]
    exact A.comm p hp _ _ (A.W_le _ _ x.2)
  rw [this, map_add, map_smul, LinearMap.trace_id, smul_eq_mul, g, m]

/-- The trace of the Casimir operator on `W c μ`, computed in two ways. -/
theorem m_cas (c : ℂ) (μ : Fin r → ℤ) : c * A.m c μ =
    ((dot μ μ + 2 * dot ρ μ : ℤ) : ℂ) * A.m c μ + 2 * ∑ p ∈ Φ, A.g c p μ := by
  set T : End ℂ (A.W c μ) := A.C.restrict (A.C_W c μ) with hT
  have hpow : ∀ (k : ℕ) (x : A.W c μ), (((T - algebraMap ℂ _ c) ^ k) x : V) =
      ((A.C - c • (1 : End ℂ V)) ^ k) x := fun k => by
    induction k with
    | zero => intro x; rfl
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      simp [hT, Module.algebraMap_end_apply]
  have hnil : IsNilpotent (T - algebraMap ℂ _ c) := by
    have h1 : T.maxGenEigenspace c = ⊤ := by
      refine Submodule.eq_top_iff'.2 fun x => ?_
      obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 x.2.2
      refine (End.mem_maxGenEigenspace _ _ _).2 ⟨k, Subtype.ext ?_⟩
      have := hpow k x
      rw [Algebra.algebraMap_eq_smul_one] at this
      rw [this, hk]; rfl
    rw [End.maxGenEigenspace_eq] at h1
    refine ⟨End.maxGenEigenspaceIndex T c, LinearMap.ext fun x => ?_⟩
    have hx : x ∈ T.genEigenspace c (End.maxGenEigenspaceIndex T c) := by rw [h1]; trivial
    rw [End.mem_genEigenspace_nat, LinearMap.mem_ker] at hx
    rw [Algebra.algebraMap_eq_smul_one, hx]; rfl
  have h1 := LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent (f := LinearMap.id) (g := T) c
    (Commute.one_left T) hnil
  rw [LinearMap.id_comp, LinearMap.trace_id] at h1
  have h2 : T = ((dot μ μ + 2 * dot ρ μ : ℤ) : ℂ) • LinearMap.id + (2 : ℂ) • ∑ p ∈ Φ, A.feW c μ p := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    have : ((T x : A.W c μ) : V) = A.C x := rfl
    rw [this, A.cas μ _ (A.W_le _ _ x.2)]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.id_apply,
      Submodule.coe_add, Submodule.coe_smul, Submodule.coe_sum]
    congr 2
    exact sum_congr rfl fun p hp => (A.coe_feW hp c μ x).symm
  rw [m, ← h1, h2]
  simp only [map_add, map_smul, map_sum, LinearMap.trace_id, smul_eq_mul, g]

/-- The Laurent polynomial with the coefficients `φ μ`, `μ ∈ S`. -/
def gen (S : Finset (Fin r → ℤ)) (φ : (Fin r → ℤ) → ℂ) : LC r := ∑ μ ∈ S, φ μ • ec μ

theorem coeff_gen {S : Finset (Fin r → ℤ)} {φ : (Fin r → ℤ) → ℂ} (h : ∀ μ, μ ∉ S → φ μ = 0)
    (μ : Fin r → ℤ) : (gen S φ).coeff μ = φ μ := by
  classical
  rw [gen, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [ec, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_single, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, sum_ite_eq']
  split_ifs with hμ
  · rfl
  · exact (h μ hμ).symm

/-- A coefficient of `e^ρ ∏ (1 - e^(-α))` times the character of one generalized eigenspace vanishes
unless its exponent has the right length. -/
theorem coeff_eigen [DecidableEq Ω] (hR : lap (rootNum α ρ Φ) = ((dot ρ ρ : ℤ) : ℂ) • rootNum α ρ Φ) (c : ℂ)
    (lam : Fin r → ℤ) (hc : ((dot lam lam + 2 * dot ρ lam : ℤ) : ℂ) ≠ c) :
    (rootProd α Φ * gen A.S (A.m c)).coeff lam = 0 := by
  have hm := coeff_gen (S := A.S) (φ := A.m c) fun μ h => A.m_zero c h
  have hg := fun p => coeff_gen (S := A.S) (φ := A.g c p) fun μ h => A.g_zero c p h
  have key := lap_rootNum_mul (c := c) hR (X := gen A.S (A.m c)) (G := fun p => gen A.S (A.g c p))
    (fun p hp => by
      ext μ
      rw [coeff_ec_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hg, hg, sub_neg_eq_add,
        A.g_step c hp, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      congr 1
      simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, dd, coeff_wmul, hm, smul_eq_mul]
      rw [dot]; push_cast; rw [sum_mul]
      exact sum_congr rfl fun i _ => by simp only [Pi.add_apply]; push_cast; ring)
    (by
      ext μ
      simp only [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum,
        Finsupp.smul_apply, Finsupp.add_apply, Finsupp.finsetSum_apply, dd, lap, coeff_wmul, hm, hg,
        smul_eq_mul]
      rw [A.m_cas c μ]
      have : ((dot ρ μ : ℤ) : ℂ) * A.m c μ = ∑ i, (ρ i : ℂ) * ((μ i : ℂ) * A.m c μ) := by
        rw [dot]; push_cast; rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
      rw [← this]; push_cast; ring)
  have h1 := congrArg (fun p : LC r => p.coeff (lam + ρ)) key
  simp only [lap, coeff_wmul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, rootNum,
    mul_assoc, coeff_ec_mul, add_sub_cancel_right] at h1
  have h2 : ((dot (lam + ρ) (lam + ρ) : ℤ) : ℂ) - (((dot ρ ρ : ℤ) : ℂ) + c) ≠ 0 := by
    intro h
    apply hc
    rw [dot_add_left, dot_add_right, dot_add_right, dot_comm lam ρ] at h
    push_cast at h ⊢
    linear_combination h
  exact (mul_eq_zero.1 (show _ * _ = (0 : ℂ) by linear_combination h1)).resolve_left h2

/-- The nonzero sums of positive roots. -/
inductive PosSum (α : Ω → Fin r → ℤ) (Φ : Finset Ω) : (Fin r → ℤ) → Prop
  | root {p : Ω} (hp : p ∈ Φ) : PosSum α Φ (α p)
  | add {q : Fin r → ℤ} {p : Ω} (hq : PosSum α Φ q) (hp : p ∈ Φ) : PosSum α Φ (q + α p)

theorem PosSum.dot_nonneg {q ν : Fin r → ℤ} (h : PosSum α Φ q) (hν : ∀ p ∈ Φ, 0 ≤ dot ν (α p)) :
    0 ≤ dot ν q := by
  induction h with
  | root hp => exact hν _ hp
  | add _ hp ih => rw [dot_add_right]; exact add_nonneg ih (hν _ hp)

theorem PosSum.dot_pos {q ν : Fin r → ℤ} (h : PosSum α Φ q) (hν : ∀ p ∈ Φ, 0 < dot ν (α p)) :
    0 < dot ν q := by
  induction h with
  | root hp => exact hν _ hp
  | add _ hp ih => rw [dot_add_right]; exact add_pos ih (hν _ hp)

/-- If a Laurent polynomial has no exponents above `λ`, the factors `1 - e^(-α)` do not change its
coefficient at `λ`. -/
theorem coeff_rootProd_mul [DecidableEq Ω] {lam : Fin r → ℤ} (s : Finset Ω) (hs : s ⊆ Φ) {X : LC r}
    (hX : ∀ q, PosSum α Φ q → X.coeff (lam + q) = 0) :
    (rootProd α s * X).coeff lam = X.coeff lam ∧
      ∀ q, PosSum α Φ q → (rootProd α s * X).coeff (lam + q) = 0 := by
  induction s using Finset.induction_on with
  | empty => simpa [rootProd] using hX
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => hs (mem_insert_of_mem hx)
    have haΦ := hs (mem_insert_self a s)
    have h3 : ∀ ν, (rootProd α (insert a s) * X).coeff ν =
        (rootProd α s * X).coeff ν - (rootProd α s * X).coeff (ν + α a) := fun ν => by
      have : rootProd α (insert a s) * X = rootProd α s * X - ec (-α a) * (rootProd α s * X) := by
        rw [rootProd, prod_insert ha, rootProd]; ring
      rw [this, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_ec_mul, sub_neg_eq_add]
    refine ⟨by rw [h3, h1, h2 _ (.root haΦ), sub_zero], fun q hq => ?_⟩
    rw [h3, h2 q hq, add_assoc, h2 _ (.add hq haΦ), sub_zero]

/-- The weight of a highest weight vector is dominant. -/
theorem dot_nonneg_of_hw {μ : Fin r → ℤ} {x : V} (hx : x ∈ A.U μ) (h0 : x ≠ 0) {p : Ω} (hp : p ∈ Φ)
    (he : A.e p x = 0) (hα : 0 < dot (α p) (α p)) : 0 ≤ dot (α p) μ := by
  by_contra hneg
  push Not at hneg
  have hmem : ∀ k : ℕ, (A.f p ^ k) x ∈ A.U (μ - k • α p) := fun k => by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply]
      refine A.f_mem p hp _ _ ?_
      rwa [show μ - (k + 1) • α p + α p = μ - k • α p by rw [succ_nsmul]; abel]
  have hdot : ∀ k : ℕ, dot (α p) (μ - k • α p) = dot (α p) μ - k * dot (α p) (α p) := fun k => by
    simp only [dot, Pi.sub_apply, mul_sub, sum_sub_distrib, mul_sum]
    congr 1; exact sum_congr rfl fun i _ => by rw [Pi.smul_apply, nsmul_eq_mul]; ring
  have hef : ∀ k : ℕ, ∃ z : ℤ, z < 0 ∧ A.e p ((A.f p ^ (k + 1)) x) = (z : ℂ) • (A.f p ^ k) x := fun k => by
    induction k with
    | zero =>
      refine ⟨dot (α p) μ, hneg, ?_⟩
      rw [zero_add, pow_one, pow_zero, Module.End.one_apply, A.comm p hp μ x hx, he, map_zero, zero_add]
    | succ k ih =>
      obtain ⟨z, hz, h⟩ := ih
      refine ⟨z + dot (α p) (μ - (k + 1) • α p), ?_, ?_⟩
      · have : (0 : ℤ) ≤ ((k + 1 : ℕ) : ℤ) * dot (α p) (α p) := by positivity
        rw [hdot]; linarith
      · rw [pow_succ', Module.End.mul_apply, A.comm p hp _ _ (hmem (k + 1)), h, map_smul,
          ← Module.End.mul_apply, ← pow_succ', ← add_smul]
        push_cast; rfl
  have hne : ∀ k : ℕ, (A.f p ^ k) x ≠ 0 := fun k => by
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      intro h
      obtain ⟨z, hz, h'⟩ := hef k
      rw [h, map_zero, eq_comm, smul_eq_zero] at h'
      exact h'.elim (fun h => hz.ne (by exact_mod_cast h)) ih
  have hS : ∀ k : ℕ, μ - k • α p ∈ A.S := fun k => by
    by_contra h
    have := hmem k
    rw [A.zero _ h, Submodule.mem_bot] at this
    exact hne k this
  refine Set.infinite_range_of_injective (f := fun k : ℕ => μ - k • α p) (fun a b hab => ?_)
    (A.S.finite_toSet.subset (by rintro _ ⟨k, rfl⟩; exact hS k))
  have h := congrArg (dot (α p)) hab
  simp only [hdot] at h
  have : ((a : ℤ) - b) * dot (α p) (α p) = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_right hα.ne'
  omega

/-- The vectors of weight `λ` that every raising operator kills. -/
def hw (lam : Fin r → ℤ) : Submodule ℂ V := A.U lam ⊓ ⨅ p ∈ Φ, LinearMap.ker (A.e p)

theorem mem_hw {lam : Fin r → ℤ} {x : V} : x ∈ A.hw lam ↔ x ∈ A.U lam ∧ ∀ p ∈ Φ, A.e p x = 0 := by
  simp [hw, Submodule.mem_inf, Submodule.mem_iInf]

theorem C_hw {lam : Fin r → ℤ} {x : V} (hx : x ∈ A.hw lam) :
    A.C x = ((dot lam lam + 2 * dot ρ lam : ℤ) : ℂ) • x := by
  obtain ⟨h1, h2⟩ := A.mem_hw.1 hx
  rw [A.cas _ _ h1, sum_eq_zero fun p hp => by rw [h2 p hp, map_zero], smul_zero, add_zero]

/-- There is nothing above a dominant weight `λ` in the generalized eigenspace that contains the highest
weight vectors of weight `λ`. -/
theorem W_above (hρ : ∀ p ∈ Φ, 0 < dot ρ (α p)) (hα : ∀ p ∈ Φ, 0 < dot (α p) (α p)) {lam : Fin r → ℤ}
    (hlam : ∀ p ∈ Φ, 0 ≤ dot lam (α p)) {q : Fin r → ℤ} (hq : PosSum α Φ q) :
    A.W ((dot lam lam + 2 * dot ρ lam : ℤ) : ℂ) (lam + q) = ⊥ := by
  classical
  set c : ℂ := ((dot lam lam + 2 * dot ρ lam : ℤ) : ℂ) with hc
  by_contra hne
  let B : Finset (Fin r → ℤ) := A.S.filter fun μ => (∃ q, PosSum α Φ q ∧ μ = lam + q) ∧ A.W c μ ≠ ⊥
  have hB : ∀ q, PosSum α Φ q → A.W c (lam + q) ≠ ⊥ → lam + q ∈ B := fun q hq h =>
    mem_filter.2 ⟨by by_contra h'; exact h (A.W_eq_bot c h'), ⟨q, hq, rfl⟩, h⟩
  obtain ⟨μ, hμ, hmax⟩ := B.exists_max_image (dot ρ) ⟨_, hB q hq hne⟩
  obtain ⟨-, ⟨q', hq', rfl⟩, hW⟩ := mem_filter.1 hμ
  obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  have he : ∀ p ∈ Φ, A.e p x = 0 := fun p hp => by
    by_contra h
    have h1 := A.e_W hp c _ x hx
    rw [add_assoc] at h1
    have h2 := hmax _ (hB _ (.add hq' hp) fun h' => h (by rwa [h', Submodule.mem_bot] at h1))
    have := hρ p hp
    simp only [dot_add_right] at h2
    linarith
  have hC := A.C_hw (A.mem_hw.2 ⟨hx.1, he⟩)
  obtain ⟨k, hk⟩ := (End.mem_maxGenEigenspace _ _ _).1 hx.2
  set d : ℂ := ((dot (lam + q') (lam + q') + 2 * dot ρ (lam + q') : ℤ) : ℂ) with hd
  have hpow : ∀ k : ℕ, ((A.C - c • (1 : End ℂ V)) ^ k) x = ((d - c) ^ k) • x := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, LinearMap.sub_apply, hC]
      simp only [LinearMap.smul_apply, Module.End.one_apply, ← sub_smul, smul_smul, pow_succ]
  rw [hpow, smul_eq_zero] at hk
  have h1 : d = c := sub_eq_zero.1 (eq_zero_of_pow_eq_zero (hk.resolve_right h0))
  have h2 : dot (lam + q') (lam + q') + 2 * dot ρ (lam + q') = dot lam lam + 2 * dot ρ lam := by
    rw [hd, hc] at h1; exact_mod_cast h1
  have h3 := hq'.dot_nonneg (ν := lam + q') fun p hp => by
    rw [dot_comm]; exact A.dot_nonneg_of_hw hx.1 h0 hp (he p hp) (hα p hp)
  have h4 := hq'.dot_nonneg hlam
  have h5 := hq'.dot_pos hρ
  simp only [dot_add_left, dot_add_right, dot_comm q' lam] at h2 h3
  linarith

/-- The dimension of a weight space is the sum over the generalized eigenvalues. -/
theorem finrank_U : ∃ T : Finset ℂ, ∀ μ ∈ A.S, ∀ T', T ⊆ T' →
    (finrank ℂ (A.U μ) : ℂ) = ∑ c ∈ T', A.m c μ := by
  classical
  have key : ∀ μ, ∃ T : Finset ℂ, ∀ T', T ⊆ T' → (finrank ℂ (A.U μ) : ℂ) = ∑ c ∈ T', A.m c μ := by
    intro μ
    have := A.fin μ
    set T : End ℂ (A.U μ) := A.C.restrict (A.C_U μ) with hT
    have hint : DirectSum.IsInternal fun c => T.maxGenEigenspace c :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (End.independent_maxGenEigenspace T)
        (End.iSup_maxGenEigenspace_eq_top T)
    have hfin : {c | T.maxGenEigenspace c ≠ ⊥}.Finite :=
      WellFoundedGT.finite_ne_bot_of_iSupIndep (End.independent_maxGenEigenspace T)
    have hWm : ∀ c, (finrank ℂ (T.maxGenEigenspace c) : ℂ) = A.m c μ := fun c => by
      have h1 : A.W c μ = (T.maxGenEigenspace c).map (A.U μ).subtype := by
        rw [End.maxGenEigenspace, hT, End.genEigenspace_restrict, Submodule.map_comap_subtype, W]
      rw [m, h1, Submodule.finrank_map_subtype_eq]
    refine ⟨hfin.toFinset, fun T' hT' => ?_⟩
    have h2 := LinearMap.trace_eq_sum_trace_restrict' hint hfin (f := LinearMap.id)
      fun c x hx => hx
    rw [LinearMap.trace_id] at h2
    rw [h2, ← sum_subset hT' fun c _ hc => ?_]
    · refine sum_congr rfl fun c _ => ?_
      rw [← hWm c, ← LinearMap.trace_id]; rfl
    · rw [← hWm c]
      have : T.maxGenEigenspace c = ⊥ := by simpa using hc
      rw [this, finrank_bot, Nat.cast_zero]
  choose T hT using key
  exact ⟨A.S.biUnion T, fun μ hμ T' h => hT μ T' ((subset_biUnion_of_mem T hμ).trans h)⟩

/-- **Highest weight vectors are counted by the character.** -/
theorem finrank_hw [DecidableEq Ω] (hR : lap (rootNum α ρ Φ) = ((dot ρ ρ : ℤ) : ℂ) • rootNum α ρ Φ)
    (hρ : ∀ p ∈ Φ, 0 < dot ρ (α p)) (hα : ∀ p ∈ Φ, 0 < dot (α p) (α p)) {lam : Fin r → ℤ}
    (hlam : ∀ p ∈ Φ, 0 ≤ dot lam (α p)) : (finrank ℂ (A.hw lam) : ℂ) =
      (rootProd α Φ * gen A.S fun μ => (finrank ℂ (A.U μ) : ℂ)).coeff lam := by
  classical
  obtain ⟨T, hT⟩ := A.finrank_U
  set c : ℂ := ((dot lam lam + 2 * dot ρ lam : ℤ) : ℂ) with hc
  have h1 : (gen A.S fun μ => (finrank ℂ (A.U μ) : ℂ)) = ∑ c ∈ insert c T, gen A.S (A.m c) := by
    simp only [gen]
    rw [sum_comm]
    exact sum_congr rfl fun μ hμ => by rw [hT μ hμ _ (subset_insert c T), sum_smul]
  have hm := coeff_gen (S := A.S) (φ := A.m c) fun μ h => A.m_zero c h
  rw [h1, mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    sum_eq_single c (fun d _ hd => A.coeff_eigen hR d lam hd.symm)
      fun h => absurd (mem_insert_self c T) h,
    (coeff_rootProd_mul Φ subset_rfl fun q hq => by
      rw [hm, m, A.W_above hρ hα hlam hq, finrank_bot, Nat.cast_zero]).1, hm, m]
  suffices h : A.hw lam = A.W c lam by rw [h]
  ext x
  refine ⟨fun hx => ⟨(A.mem_hw.1 hx).1, End.eigenspace_le_maxGenEigenspace
    (End.mem_eigenspace_iff.2 (A.C_hw hx))⟩, fun hx => A.mem_hw.2 ⟨hx.1, fun p hp => ?_⟩⟩
  have := A.e_W hp c lam x hx
  rwa [A.W_above hρ hα hlam (.root hp), Submodule.mem_bot] at this

end RootAction

end

end OpenSuperstringRowOddColumnGap
