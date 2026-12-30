/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.SpCasimir
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# The monomial basis of the Fock superalgebra

The products of even generators times the products of distinct odd generators form a basis. A derivation that
multiplies every generator by a scalar is diagonal in this basis. So the weight spaces are spanned by
basis vectors.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open Finset

noncomputable section

variable {r : ℕ}

/-- The indices of the generators of one kind: the mode `n = m + 1` and the upper index. -/
abbrev GI (r : ℕ) : Type := ℕ × Fin (2 * r)

/-- The indices of the basis: the exponents of the even generators and the set of the odd generators. -/
abbrev FI (r : ℕ) : Type := (GI r →₀ ℕ) × Finset (GI r)

/-- A linear order on the generators. Only its existence matters. -/
def giOrder (r : ℕ) : LinearOrder (GI r) :=
  LinearOrder.lift' (Encodable.encode : GI r → ℕ) Encodable.encode_injective

/-- The products of distinct odd generators, in increasing order. -/
def ferBasis (r : ℕ) : Module.Basis (Finset (GI r)) ℂ (ExteriorAlgebra ℂ (OddSpan r)) :=
  @Module.Basis.ExteriorAlgebra ℂ (OddSpan r) (GI r) (giOrder r) _ _ _ Finsupp.basisSingleOne

theorem ferBasis_apply (t : Finset (GI r)) : ∃ f : Fin #t → GI r, Function.Injective f ∧
    univ.image f = t ∧
    ferBasis r t = (List.ofFn fun i => ExteriorAlgebra.ι ℂ (Finsupp.single (f i) (1 : ℂ))).prod := by
  letI := giOrder r
  refine ⟨t.orderEmbOfFin rfl, (t.orderEmbOfFin rfl).injective, ?_, ?_⟩
  · apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact Finset.range_orderEmbOfFin t rfl
  · refine (ExteriorAlgebra.basis_apply_ofCard _ rfl).trans
      ((ExteriorAlgebra.ιMulti_apply _).trans ?_)
    simp only [Function.comp_apply, Finsupp.coe_basisSingleOne]
    rfl

/-- The basis of the Fock superalgebra. -/
def FB (r : ℕ) : Module.Basis (FI r) ℂ (Fock r) :=
  (MvPolynomial.basisMonomials (GI r) ℂ).tensorProduct (ferBasis r)

/-- The total weight of a basis vector for the weights `d` of the generators. -/
def totW {M : Type*} [AddCommMonoid M] (d : GI r → M) (k : FI r) : M :=
  k.1.sum (fun p n => n • d p) + ∑ p ∈ k.2, d p

theorem map_totW {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (φ : M →+ N) (d : GI r → M)
    (k : FI r) : φ (totW d k) = totW (fun p => φ (d p)) k := by
  simp [totW, map_finsuppSum]

section Diagonal

variable {E : Fock r →ₗ[ℂ] Fock r} {c : GI r → ℂ}

theorem leib_one (hE : Leib E) : E 1 = 0 := by
  have := hE 1 1
  simpa using this

theorem eig_mul (hE : Leib E) {x y : Fock r} {a b : ℂ} (hx : E x = a • x) (hy : E y = b • y) :
    E (x * y) = (a + b) • (x * y) := by
  rw [hE, hx, hy, add_smul, smul_mul_assoc, mul_smul_comm]

theorem eig_even (hE : Leib E) (hb : ∀ m i, E (bos r m i) = c (m, i) • bos r m i) (s : GI r →₀ ℕ) :
    E (TensorProduct.tmul ℂ (MvPolynomial.monomial s 1) 1) = (s.sum fun p n => n • c p) •
      (TensorProduct.tmul ℂ (MvPolynomial.monomial s 1) 1 : Fock r) := by
  induction s using Finsupp.induction_linear with
  | zero =>
    rw [Finsupp.sum_zero_index, zero_smul]
    exact leib_one hE
  | add s s' h h' =>
    have e : (TensorProduct.tmul ℂ (MvPolynomial.monomial (s + s') 1) 1 : Fock r) =
        TensorProduct.tmul ℂ (MvPolynomial.monomial s 1) 1 *
          TensorProduct.tmul ℂ (MvPolynomial.monomial s' 1) 1 := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, MvPolynomial.monomial_mul, mul_one, mul_one]
    rw [e, eig_mul hE h h', Finsupp.sum_add_index' (h := fun p n => n • c p) (fun _ => zero_smul _ _)
      fun _ _ _ => add_smul _ _ _]
  | single p n =>
    rw [Finsupp.sum_single_index (h := fun p n => n • c p) (zero_smul _ _)]
    induction n with
    | zero =>
      rw [Finsupp.single_zero, zero_smul, zero_smul]
      exact leib_one hE
    | succ n ih =>
      have e : (TensorProduct.tmul ℂ (MvPolynomial.monomial (Finsupp.single p (n + 1)) 1) 1 : Fock r) =
          TensorProduct.tmul ℂ (MvPolynomial.monomial (Finsupp.single p n) 1) 1 * bos r p.1 p.2 := by
        rw [bos, Algebra.TensorProduct.tmul_mul_tmul, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one,
          mul_one, ← Finsupp.single_add]
      rw [e, eig_mul hE ih (hb p.1 p.2), succ_nsmul]

theorem eig_odd (hE : Leib E) (hf : ∀ m i, E (fer r m i) = c (m, i) • fer r m i) :
    ∀ (n : ℕ) (f : Fin n → GI r), E (TensorProduct.tmul ℂ 1
      (List.ofFn fun i => ExteriorAlgebra.ι ℂ (Finsupp.single (f i) (1 : ℂ))).prod) = (∑ i, c (f i)) •
      (TensorProduct.tmul ℂ 1
        (List.ofFn fun i => ExteriorAlgebra.ι ℂ (Finsupp.single (f i) (1 : ℂ))).prod : Fock r)
  | 0, f => by
    rw [List.ofFn_zero, List.prod_nil, univ_eq_empty, sum_empty, zero_smul]
    exact leib_one hE
  | n + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
    have e : ∀ v : ExteriorAlgebra ℂ (OddSpan r), (TensorProduct.tmul ℂ 1
        (ExteriorAlgebra.ι ℂ (Finsupp.single (f 0) (1 : ℂ)) * v) : Fock r) =
        fer r (f 0).1 (f 0).2 * TensorProduct.tmul ℂ 1 v := fun v => by
      rw [fer, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    rw [e, eig_mul hE (hf _ _) (eig_odd hE hf n fun i => f i.succ)]

/-- A derivation that is diagonal on the generators is diagonal in the basis. -/
theorem eig_FB (hE : Leib E) (hb : ∀ m i, E (bos r m i) = c (m, i) • bos r m i)
    (hf : ∀ m i, E (fer r m i) = c (m, i) • fer r m i) (k : FI r) : E (FB r k) = totW c k • FB r k := by
  obtain ⟨s, t⟩ := k
  obtain ⟨f, hinj, him, ht⟩ := ferBasis_apply t
  have e : FB r (s, t) = TensorProduct.tmul ℂ (MvPolynomial.monomial s 1) 1 *
      TensorProduct.tmul ℂ 1 (ferBasis r t) := by
    rw [FB, Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h2 : ∑ i, c (f i) = ∑ p ∈ t, c p := by
    conv_rhs => rw [← him, sum_image fun _ _ _ _ h => hinj h]
  rw [e, ht, eig_mul hE (eig_even hE hb s) (eig_odd hE hf _ f), h2, totW]

theorem repr_eig (hE : Leib E) (hb : ∀ m i, E (bos r m i) = c (m, i) • bos r m i)
    (hf : ∀ m i, E (fer r m i) = c (m, i) • fer r m i) (x : Fock r) (k : FI r) :
    (FB r).repr (E x) k = totW c k * (FB r).repr x k := by
  have h : (Finsupp.lapply k ∘ₗ (FB r).repr.toLinearMap) ∘ₗ E =
      totW c k • (Finsupp.lapply k ∘ₗ (FB r).repr.toLinearMap) := by
    refine (FB r).ext fun l => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, eig_FB hE hb hf, map_smul,
      LinearEquiv.coe_coe, Module.Basis.repr_self, Finsupp.lapply_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs with hl
    · rw [hl]
    · simp
  exact LinearMap.congr_fun h x

theorem eig_iff (hE : Leib E) (hb : ∀ m i, E (bos r m i) = c (m, i) • bos r m i)
    (hf : ∀ m i, E (fer r m i) = c (m, i) • fer r m i) (x : Fock r) (z : ℂ) :
    E x = z • x ↔ ∀ k, (FB r).repr x k ≠ 0 → totW c k = z := by
  rw [← (FB r).repr.injective.eq_iff, Finsupp.ext_iff]
  refine forall_congr' fun k => ?_
  rw [repr_eig hE hb hf, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_eq_mul_right_iff]
  tauto

end Diagonal

/-! ## Weight spaces -/

/-- The degree of a generator. -/
def dg (p : GI r) : ℕ := p.1 + 1

/-- The weight of a generator: `ε_a` for the upper index of `e_(a+1)` and `-ε_a` for that of `f_(a+1)`. -/
def wv (p : GI r) : Fin r → ℤ := fun a => if p.2 = pI a then 1 else if p.2 = nI a then -1 else 0

theorem act_xM_gen (a : Fin r) (g : Fin (2 * r) → Fock r) (m : ℕ) (i : Fin (2 * r)) :
    ∑ j, xM a a j i • g j = ((wv (m, i) a : ℤ) : ℂ) • g i := by
  rcases index_cases i with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> by_cases h : a = b
  · simp [xM, wv, sum_index, Matrix.single_apply, pI_inj, nI_inj, pI_ne_nI, nI_ne_pI, h]
  · simp [xM, wv, sum_index, Matrix.single_apply, pI_inj, nI_inj, pI_ne_nI, nI_ne_pI, h, Ne.symm h]
  · simp [xM, wv, sum_index, Matrix.single_apply, pI_inj, nI_inj, pI_ne_nI, nI_ne_pI, h, neg_ite, ite_smul]
  · simp [xM, wv, sum_index, Matrix.single_apply, pI_inj, nI_inj, pI_ne_nI, nI_ne_pI, h, Ne.symm h]

theorem degOp_bos (m : ℕ) (i : Fin (2 * r)) :
    degOp r (bos r m i) = ((dg (m, i) : ℕ) : ℂ) • bos r m i :=
  (genDer_bos _ _ m i).trans (by simp [dg])

theorem degOp_fer (m : ℕ) (i : Fin (2 * r)) :
    degOp r (fer r m i) = ((dg (m, i) : ℕ) : ℂ) • fer r m i :=
  (genDer_fer _ _ m i).trans (by simp [dg])

theorem mem_wt_iff {N : ℕ} {μ : Fin r → ℤ} {x : Fock r} : x ∈ wt r N μ ↔
    ∀ k, (FB r).repr x k ≠ 0 → totW dg k = N ∧ totW wv k = μ := by
  have h1 : degOp r x = (N : ℂ) • x ↔ ∀ k, (FB r).repr x k ≠ 0 → totW dg k = N := by
    rw [eig_iff (E := degOp r) (c := fun p => (dg p : ℂ)) (leib_genDer _ _) degOp_bos degOp_fer]
    refine forall_congr' fun k => imp_congr_right fun _ => ?_
    have h := map_totW (Nat.castAddMonoidHom ℂ) dg k
    change ((totW dg k : ℕ) : ℂ) = totW (fun p => (dg p : ℂ)) k at h
    rw [← h]
    exact Nat.cast_inj
  have h2 : ∀ a, act (xM a a) x = (μ a : ℂ) • x ↔ ∀ k, (FB r).repr x k ≠ 0 → totW wv k a = μ a := fun a => by
    rw [eig_iff (c := fun p => ((wv p a : ℤ) : ℂ)) (leib_act _)
      (fun m i => by rw [act_bos]; exact act_xM_gen a _ m i)
      (fun m i => by rw [act_fer]; exact act_xM_gen a _ m i)]
    refine forall_congr' fun k => imp_congr_right fun _ => ?_
    have h := map_totW ((Int.castAddHom ℂ).comp (Pi.evalAddMonoidHom (fun _ : Fin r => ℤ) a)) wv k
    change ((totW wv k a : ℤ) : ℂ) = totW (fun p => ((wv p a : ℤ) : ℂ)) k at h
    rw [← h]
    exact Int.cast_inj
  rw [mem_wt, h1, forall_congr' h2]
  constructor
  · exact fun h k hk => ⟨h.1 k hk, funext fun a => h.2 a k hk⟩
  · exact fun h => ⟨fun k hk => (h k hk).1, fun a k hk => congrFun (h k hk).2 a⟩

theorem wt_eq_span (N : ℕ) (μ : Fin r → ℤ) :
    wt r N μ = Submodule.span ℂ (FB r '' {k | totW dg k = N ∧ totW wv k = μ}) := by
  ext x
  rw [mem_wt_iff, Module.Basis.mem_span_image]
  simp [Set.subset_def]

end

end OpenSuperstringRowOddColumnGap
