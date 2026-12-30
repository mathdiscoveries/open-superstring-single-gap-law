/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.FockBasis
public import OpenSuperstringRowOddColumnGap.SpDenominator

/-!
# The character of the Fock superalgebra

The coefficient of `q^N` in the product of the factors `rFactor r m`, `m ≥ 1`, is the sum of the weights
of the basis vectors of degree `N`. The dimension of a weight space counts the basis vectors in it.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open Finset PowerSeries

noncomputable section

variable {r : ℕ}

theorem inv1_geom {R : Type*} [CommRing R] (a : R) {d : ℕ} (hd : 1 ≤ d) :
    inv1 (1 - PowerSeries.monomial d a) =
      PowerSeries.mk fun j => if d ∣ j then a ^ (j / d) else 0 := by
  refine (inv1_unique ?_ ?_).symm
  · rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_monomial,
      ite_eq_right (by omega), sub_zero]
  · ext j
    rw [mul_sub, mul_one, map_sub, PowerSeries.monomial_eq_C_mul_X_pow, ← mul_assoc,
      PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases hj : d ≤ j
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
      have h0 : ¬d + i = 0 := by omega
      rw [ite_eq_left hj, ite_eq_right h0, PowerSeries.coeff_mul_C, PowerSeries.coeff_mk,
        Nat.add_sub_cancel_left, Nat.add_div_left _ (by omega)]
      simp only [Nat.dvd_add_right (dvd_refl d)]
      split_ifs
      · rw [pow_succ, sub_self]
      · simp
    · rw [ite_eq_right hj, sub_zero]
      by_cases h0 : j = 0
      · simp [h0]
      · rw [ite_eq_right h0, ite_eq_right fun h => hj (Nat.le_of_dvd (by omega) h)]

theorem e_pow (w : Fin r → ℤ) (n : ℕ) : (e w : T r) ^ n = e (n • w) := by
  induction n with
  | zero => simp [← e_zero]
  | succ n ih => rw [pow_succ, ih, e_mul, succ_nsmul]

theorem prod_e' {ι : Type*} (s : Finset ι) (f : ι → Fin r → ℤ) :
    ∏ p ∈ s, (e (f p) : T r) = e (∑ p ∈ s, f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [← e_zero]
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, ih, e_mul]

theorem prod_index {M : Type*} [CommMonoid M] (x : Fin (2 * r) → M) :
    ∏ i, x i = ∏ a : Fin r, (x (pI a) * x (nI a)) := by
  rw [prod_mul_distrib, ← (finSumFinEquiv.trans (finCongr (two_mul r).symm)).prod_comp x,
    Fintype.prod_sum_type]
  congr 1
  refine prod_congr rfl fun a _ => congrArg x (Fin.ext ?_)
  simp [nI, add_comm]

/-- The monomial of a generator in the doubled exponents. -/
def ge (p : GI r) : T r := e (2 • wv p)

theorem prod_ge (m k : ℕ) (c : ℤ) : ∏ i : Fin (2 * r), (1 + PowerSeries.monomial k (c • ge (m, i))) =
    ∏ a : Fin r, ((1 + PowerSeries.monomial k (c • e (vw r (some (a, true))))) *
      (1 + PowerSeries.monomial k (c • e (vw r (some (a, false)))))) := by
  rw [prod_index]
  refine prod_congr rfl fun a _ => ?_
  have h1 : ge (m, pI a) = e (vw r (some (a, true))) := by
    rw [ge, vw]; congr 1; funext b
    by_cases h : b = a
    · simp [wv, h]
    · simp [wv, pI_inj, pI_ne_nI, h, Ne.symm h]
  have h2 : ge (m, nI a) = e (vw r (some (a, false))) := by
    rw [ge, vw]; congr 1; funext b
    by_cases h : b = a
    · simp [wv, nI_ne_pI, h]
    · simp [wv, nI_inj, nI_ne_pI, h, Ne.symm h]
  rw [h1, h2]

theorem vdet_ge (m k : ℕ) (c : ℤ) : vdet r k c = (1 + PowerSeries.monomial k (c • (1 : T r))) *
    ∏ i : Fin (2 * r), (1 + PowerSeries.monomial k (c • ge (m, i))) := by
  rw [prod_ge, vdet, Fintype.prod_option, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  rfl

/-- The eigenvalue `1` cancels, and the other `2r` eigenvalues are the weights of the generators. -/
theorem rFactor_ge (m : ℕ) : rFactor r (m + 1) =
    ∏ i : Fin (2 * r), ((1 + PowerSeries.monomial (dg (m, i)) (ge (m, i))) *
      inv1 (1 - PowerSeries.monomial (dg (m, i)) (ge (m, i)))) := by
  have hc : ∀ x : T r, constantCoeff (1 - PowerSeries.monomial (m + 1) x) = 1 := fun x => by
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_monomial,
      ite_eq_right (by omega), sub_zero]
  have hm : ∀ x : T r, PowerSeries.monomial (m + 1) ((-1 : ℤ) • x) = -PowerSeries.monomial (m + 1) x :=
    fun x => by rw [neg_one_smul, map_neg]
  have hX : PowerSeries.monomial (m + 1) (1 : T r) = X ^ (m + 1) := (PowerSeries.X_pow_eq _).symm
  have v1 : vdet r (m + 1) 1 = (1 + X ^ (m + 1)) *
      ∏ i : Fin (2 * r), (1 + PowerSeries.monomial (m + 1) (ge (m, i))) := by
    rw [vdet_ge m, one_smul, hX]
    exact congrArg _ (prod_congr rfl fun i _ => by rw [one_smul])
  have v2 : vdet r (m + 1) (-1) = (1 - X ^ (m + 1)) *
      ∏ i : Fin (2 * r), (1 - PowerSeries.monomial (m + 1) (ge (m, i))) := by
    rw [vdet_ge m, hm, hX, ← sub_eq_add_neg]
    exact congrArg _ (prod_congr rfl fun i _ => by rw [hm, ← sub_eq_add_neg])
  have c1 : constantCoeff (1 + X ^ (m + 1) : PowerSeries (T r)) = 1 := by simp
  have c2 : constantCoeff (1 - X ^ (m + 1) : PowerSeries (T r)) = 1 := by simp
  have h1 := mul_inv1_self c1
  have h2 := mul_inv1_self c2
  rw [rFactor, v1, v2, inv1_mul c2 (by rw [map_prod]; exact prod_eq_one fun i _ => hc _),
    inv1_prod _ fun i _ => hc _, prod_mul_distrib]
  change _ = (∏ i : Fin (2 * r), (1 + PowerSeries.monomial (m + 1) (ge (m, i)))) *
    ∏ i : Fin (2 * r), inv1 (1 - PowerSeries.monomial (m + 1) (ge (m, i)))
  generalize inv1 (1 + X ^ (m + 1) : PowerSeries (T r)) = u at *
  generalize inv1 (1 - X ^ (m + 1) : PowerSeries (T r)) = v at *
  linear_combination (∏ i : Fin (2 * r), (1 + PowerSeries.monomial (m + 1) (ge (m, i)))) *
    (∏ i : Fin (2 * r), inv1 (1 - PowerSeries.monomial (m + 1) (ge (m, i)))) *
      ((1 - X ^ (m + 1)) * v * h1 + h2)

/-- The generators of mode at most `N`. -/
def GQ (r N : ℕ) : Finset (GI r) := range N ×ˢ univ

theorem mem_GQ {N : ℕ} {p : GI r} : p ∈ GQ r N ↔ dg p ≤ N := by
  rw [GQ, mem_product, mem_range, and_iff_left (mem_univ _)]; exact Iff.rfl

theorem prod_rFactor (N : ℕ) : ∏ m ∈ Icc 1 N, rFactor r m =
    (∏ p ∈ GQ r N, (1 + PowerSeries.monomial (dg p) (ge p))) *
      ∏ p ∈ GQ r N, inv1 (1 - PowerSeries.monomial (dg p) (ge p)) := by
  have h : ∏ m ∈ Icc 1 N, rFactor r m = ∏ m ∈ range N, rFactor r (m + 1) := by
    rw [range_eq_Ico, prod_Ico_add' (fun m => rFactor r m) 0 N 1]; rfl
  rw [h, ← prod_mul_distrib, GQ, prod_product]
  exact prod_congr rfl fun m _ => rFactor_ge m

/-! ## Odd generators -/

/-- The sets of odd generators of total degree `n`, for `n ≤ N`. -/
def fset (r N n : ℕ) : Finset (Finset (GI r)) := (GQ r N).powerset.filter fun t => ∑ p ∈ t, dg p = n

theorem mem_fset {N n : ℕ} (h : n ≤ N) {t : Finset (GI r)} : t ∈ fset r N n ↔ ∑ p ∈ t, dg p = n := by
  rw [fset, mem_filter, mem_powerset, and_iff_right_iff_imp]
  exact fun ht p hp => mem_GQ.2 ((single_le_sum (fun _ _ => Nat.zero_le _) hp).trans (ht.le.trans h))

theorem coeff_fer (N n : ℕ) : coeff n (∏ p ∈ GQ r N, (1 + PowerSeries.monomial (dg p) (ge p))) =
    ∑ t ∈ fset r N n, e (2 • ∑ p ∈ t, wv p) := by
  rw [prod_one_add, map_sum, fset, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  rw [PowerSeries.prod_monomial, PowerSeries.coeff_monomial]
  simp only [ge, prod_e', smul_sum, eq_comm]

/-! ## Even generators -/

/-- The exponents of the even generators, multiplied by the modes. -/
def scl (s : GI r →₀ ℕ) : GI r →₀ ℕ :=
  Finsupp.onFinset s.support (fun p => s p * dg p) fun p h =>
    Finsupp.mem_support_iff.2 (left_ne_zero_of_mul h)

theorem scl_apply (s : GI r →₀ ℕ) (p : GI r) : scl s p = s p * dg p := rfl

theorem dg_pos (p : GI r) : 0 < dg p := Nat.succ_pos _

theorem scl_inj : Function.Injective (scl : (GI r →₀ ℕ) → GI r →₀ ℕ) := fun s t h => by
  ext p
  exact Nat.eq_of_mul_eq_mul_right (dg_pos p) (DFunLike.congr_fun h p)

/-- The exponents of total degree `n`, for `n ≤ N`. -/
def bset (r N n : ℕ) : Finset (GI r →₀ ℕ) :=
  (finsuppAntidiag (GQ r N) n).preimage scl scl_inj.injOn

theorem support_scl (s : GI r →₀ ℕ) : (scl s).support = s.support := by
  ext p
  simp [Finsupp.mem_support_iff, scl_apply, (dg_pos p).ne']

theorem mem_bset {N n : ℕ} (h : n ≤ N) {s : GI r →₀ ℕ} :
    s ∈ bset r N n ↔ (s.sum fun p k => k • dg p) = n := by
  have e : (scl s).sum (fun _ x => x) = s.sum fun p k => k • dg p := by
    rw [Finsupp.sum, support_scl]; rfl
  rw [bset, mem_preimage, mem_finsuppAntidiag', e, and_iff_left_iff_imp, support_scl]
  intro hs p hp
  rw [mem_GQ]
  refine le_trans ?_ (hs.le.trans h)
  refine le_trans ?_ (single_le_sum (f := fun p => s p • dg p) (fun _ _ => Nat.zero_le _) hp)
  exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hp))

theorem coeff_bos (N n : ℕ) :
    coeff n (∏ p ∈ GQ r N, inv1 (1 - PowerSeries.monomial (dg p) (ge p))) =
      ∑ s ∈ bset r N n, e (2 • s.sum fun p k => k • wv p) := by
  classical
  rw [PowerSeries.coeff_prod]
  have h1 : ∀ l : GI r →₀ ℕ, ∏ p ∈ GQ r N, coeff (l p) (inv1 (1 - PowerSeries.monomial (dg p) (ge p))) =
      ∏ p ∈ GQ r N, if dg p ∣ l p then ge p ^ (l p / dg p) else 0 := fun l =>
    prod_congr rfl fun p _ => by rw [inv1_geom _ (dg_pos p), PowerSeries.coeff_mk]
  simp only [h1]
  rw [bset, ← sum_preimage scl (finsuppAntidiag (GQ r N) n) scl_inj.injOn]
  · refine sum_congr rfl fun s hs => ?_
    have hsub : s.support ⊆ GQ r N := by
      rw [mem_preimage, mem_finsuppAntidiag'] at hs
      rw [← support_scl]; exact hs.2
    simp only [scl_apply, dvd_mul_left, ite_true, Nat.mul_div_cancel _ (dg_pos _), ge, e_pow, prod_e']
    rw [Finsupp.sum_of_support_subset s hsub (fun p k => k • wv p) (fun _ _ => zero_smul _ _), smul_sum]
    congr 1
    exact sum_congr rfl fun p _ => smul_comm _ _ _
  · intro l hl hr
    by_contra h
    refine hr ⟨Finsupp.onFinset l.support (fun p => l p / dg p) fun p hp =>
      Finsupp.mem_support_iff.2 fun h0 => hp (by rw [h0, Nat.zero_div]), ?_⟩
    ext p
    rw [scl_apply]
    change l p / dg p * dg p = l p
    by_cases hp : p ∈ GQ r N
    · refine Nat.div_mul_cancel ?_
      by_contra hd
      exact h (prod_eq_zero hp (ite_eq_right hd))
    · have : l p = 0 := Finsupp.notMem_support_iff.1 fun h' => hp ((mem_finsuppAntidiag'.1 hl).2 h')
      rw [this, Nat.zero_div, zero_mul]

/-! ## The character -/

/-- The indices of the basis vectors of degree `N`. -/
def kset (r N : ℕ) : Finset (FI r) :=
  (antidiagonal N).biUnion fun ij => bset r N ij.2 ×ˢ fset r N ij.1

theorem mem_kset {N : ℕ} {k : FI r} : k ∈ kset r N ↔ totW dg k = N := by
  rw [kset, mem_biUnion]
  constructor
  · rintro ⟨⟨i, j⟩, hij, hk⟩
    rw [mem_antidiagonal] at hij
    rw [mem_product, mem_bset (by simp only at hij ⊢; omega), mem_fset (by simp only at hij ⊢; omega)] at hk
    rw [totW, hk.1, hk.2]
    simp only at hij ⊢; omega
  · intro h
    refine ⟨(∑ p ∈ k.2, dg p, k.1.sum fun p n => n • dg p), ?_, ?_⟩
    · rw [mem_antidiagonal, ← h, totW, add_comm]
    · rw [totW] at h
      rw [mem_product, mem_bset (by simp only; omega), mem_fset (by simp only; omega)]
      exact ⟨rfl, rfl⟩

/-- The character of the part of degree `N`, in the doubled exponents. -/
theorem coeff_ramond (N : ℕ) :
    coeff N (infProd (rFactor r)) = ∑ k ∈ kset r N, e (2 • totW wv k) := by
  rw [infProd, PowerSeries.coeff_mk, prod_rFactor, PowerSeries.coeff_mul, kset, sum_biUnion]
  · refine sum_congr rfl fun ij _ => ?_
    rw [coeff_fer, coeff_bos, sum_product, sum_mul_sum, sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    rw [e_mul, totW, smul_add, add_comm]
  · intro x hx y hy hxy
    rw [mem_coe, mem_antidiagonal] at hx hy
    rw [Function.onFun, disjoint_left]
    intro k h1 h2
    rw [mem_product, mem_bset (by omega), mem_fset (by omega)] at h1 h2
    exact hxy (Prod.ext (h1.2.symm.trans h2.2) (h1.1.symm.trans h2.1))

theorem wt_set (N : ℕ) (μ : Fin r → ℤ) : {k : FI r | totW dg k = N ∧ totW wv k = μ} =
    ((kset r N).filter fun k => totW wv k = μ : Finset (FI r)) := by
  ext k; simp [mem_kset]

theorem finrank_wt (N : ℕ) (μ : Fin r → ℤ) :
    Module.finrank ℂ (wt r N μ) = #((kset r N).filter fun k => totW wv k = μ) := by
  classical
  rw [wt_eq_span, wt_set, ← Finset.coe_image, finrank_span_finset_eq_card,
    card_image_of_injective _ (FB r).injective]
  rw [Finset.coe_image]
  exact LinearIndepOn.id_image ((FB r).linearIndependent.linearIndepOn (s := _))

instance finite_wt (N : ℕ) (μ : Fin r → ℤ) : FiniteDimensional ℂ (wt r N μ) := by
  rw [wt_eq_span, wt_set]
  exact FiniteDimensional.span_of_finite ℂ ((Finset.finite_toSet _).image _)

end

end OpenSuperstringRowOddColumnGap
