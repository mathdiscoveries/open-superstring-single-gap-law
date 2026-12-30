/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.RamondFormula
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The Ramond law

For `r ≥ 1` and a weakly decreasing `λ`: the multiplicity at every level `N ≥ 1` is a natural number, it is
positive for some `N ≥ 1`, and it grows weakly from level `1` on.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

noncomputable section

variable {r : ℕ}

/-! ## Evenness -/

/-- The product is congruent to its value at `q = 0` modulo two. -/
theorem even_coeff (r : ℕ) {N : ℕ} (hN : 1 ≤ N) : (2 : T r) ∣ coeff N (ZR2 r) := by
  set I : Ideal (T r) := Ideal.span {2} with hI
  set φ := Ideal.Quotient.mk I with hφ
  have h2 : φ 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self 2)
  have hneg : ∀ x : T r, φ (-x) = φ x := fun x => by
    have h3 : φ (x - -x) = 0 := by
      rw [show x - -x = 2 * x by ring, map_mul, h2, zero_mul]
    rw [map_sub, sub_eq_zero] at h3
    exact h3.symm
  have hnegC : ∀ (f : PowerSeries (T r)), PowerSeries.map φ (-f) = PowerSeries.map φ f := fun f => by
    ext n : 1
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, map_neg, hneg]
  have hdet : ∀ m, PowerSeries.map φ (vdet r m (-1)) = PowerSeries.map φ (vdet r m 1) := fun m => by
    rw [vdet, vdet, map_prod, map_prod]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [map_add, map_add, neg_smul, map_neg, hnegC]
  have hf : ∀ m, 1 ≤ m → PowerSeries.map φ (rFactor r m) = 1 := fun m hm => by
    have c1 : constantCoeff (1 + X ^ m : PowerSeries (T r)) = 1 := by simp [(show m ≠ 0 by omega)]
    have c2 : constantCoeff (vdet r m (-1)) = 1 := by
      rw [vdet, map_prod]
      refine Finset.prod_eq_one fun w _ => ?_
      simpa using coeff_zero_one_add_monomial (show m ≠ 0 by omega) ((-1 : ℤ) • e (vw r w))
    have h4 : PowerSeries.map φ (1 - X ^ m) = PowerSeries.map φ (1 + X ^ m) := by
      rw [sub_eq_add_neg, map_add, hnegC, ← map_add]
    rw [rFactor, map_mul, map_mul, map_mul, h4, ← hdet, ← map_mul, ← map_mul, mul_inv1_self c1,
      mul_inv1_self c2, map_one, one_mul]
  have h5 : PowerSeries.map φ (ZR2 r) = PowerSeries.C (φ (spinor r)) := by
    rw [ZR2, map_mul, PowerSeries.map_C, map_infProd, infProd_congr hf, infProd_one, mul_one]
  have h6 := congrArg (coeff N) h5
  rw [PowerSeries.coeff_map, PowerSeries.coeff_C, ite_eq_right (by omega)] at h6
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h6)

theorem even_mR2 (r : ℕ) (lam : Fin r → ℕ) {N : ℕ} (hN : 1 ≤ N) : (2 : ℤ) ∣ mR2 r lam N := by
  obtain ⟨t, ht⟩ := even_coeff r hN
  refine ⟨mult r t fun i => 2 * (lam i : ℤ) + 1, ?_⟩
  rw [mR2, ht, mult, mult, mul_assoc, two_mul, two_mul, AddMonoidAlgebra.coeff_add,
    Finsupp.add_apply]

/-! ## The Ramond law -/

theorem mR2_nonneg (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (N : ℕ) :
    0 ≤ mR2 r lam N := by
  by_cases h0 : lam = 0
  · rw [h0]; exact (ramond_zero hr).1 N
  · exact (ramond_nonzero hr hlam h0).1 N

theorem mR_growth (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) {N : ℕ} (hN : 1 ≤ N) :
    mR r lam N ≤ mR r lam (N + 1) := by
  have h : mR2 r lam N ≤ mR2 r lam (N + 1) := by
    by_cases h0 : lam = 0
    · rw [h0]; exact (ramond_zero hr).2.2.2 N hN
    · exact (ramond_nonzero hr hlam h0).2.2 N
  rw [mR, mR]
  have : (mR2 r lam N : ℚ) ≤ mR2 r lam (N + 1) := by exact_mod_cast h
  linarith

theorem mR_pos_iff (lam : Fin r → ℕ) (N : ℕ) : 0 < mR r lam N ↔ 0 < mR2 r lam N := by
  rw [mR]
  constructor
  · intro h
    have : (0 : ℚ) < mR2 r lam N := by linarith
    exact_mod_cast this
  · intro h
    have : (0 : ℚ) < mR2 r lam N := by exact_mod_cast h
    linarith

theorem mR_occurs (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) :
    ∃ N, 1 ≤ N ∧ 0 < mR r lam N := by
  simp only [mR_pos_iff]
  by_cases h0 : lam = 0
  · rw [h0]; exact ⟨2, by norm_num, (ramond_zero hr).2.2.1⟩
  · exact (ramond_nonzero hr hlam h0).2.1

theorem mR_nat (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) {N : ℕ} (hN : 1 ≤ N) :
    ∃ n : ℕ, mR r lam N = n := by
  obtain ⟨c, hc⟩ := even_mR2 r lam hN
  have h := mR2_nonneg hr hlam N
  refine ⟨c.toNat, ?_⟩
  have h1 : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have h2 : ((c.toNat : ℕ) : ℚ) = (c : ℚ) := by exact_mod_cast h1
  rw [mR, hc, h2]
  push_cast
  ring

end

end OpenSuperstringRowOddColumnGap
