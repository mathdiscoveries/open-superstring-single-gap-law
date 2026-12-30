/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module


public import OpenSuperstringRowOddColumnGap.NSWeights
public import OpenSuperstringRowOddColumnGap.ModeKernel

/-!
# Three lemmas of the written proof in their own form

Lemma 1.1 and Lemma 1.2 for the exponents `α_m` and `β_k` before the correction by `𝓛*`, for `r ≥ 1` and
weakly decreasing `λ`, and the part of degree `0` of the Ramond Fock superalgebra, which Lemma 3.1
identifies with the constants. The compared theorems do not use this file.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

noncomputable section

variable {r : ℕ}

/-- The first two assertions of Lemma 1.1; the third is `Asum_le`. -/
theorem alpha_raw (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ ∑ i : Fin r, (2 - (Ncount r (Lval r lam i) (2 * m - 1) : ℤ)) ∧
    (∑ i : Fin r, (2 - (Ncount r (Lval r lam i) (2 * m - 1) : ℤ)) = 0 ↔ lam = 0 ∧ m = 1) := by
  have h0 : ∀ i ∈ (univ : Finset (Fin r)),
      0 ≤ 2 - (Ncount r (Lval r lam i) (2 * m - 1) : ℤ) := fun i _ => by
    have := Ncount_le_two r (Lval r lam i) (2 * m - 1); omega
  refine ⟨Finset.sum_nonneg h0, ?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg h0]
  constructor
  · intro h
    have h1 := h ⟨0, hr⟩ (mem_univ _)
    rw [Ncount_eq, Lval] at h1
    simp only at h1
    have h2 : lam ⟨0, hr⟩ = 0 ∧ m = 1 := by
      split_ifs at h1 <;> omega
    refine ⟨?_, h2.2⟩
    by_contra h3
    have := lam_top_pos hr hlam h3
    omega
  · rintro ⟨rfl, rfl⟩ i -
    have := i.isLt
    rw [Ncount_eq, Lval, Pi.zero_apply, ite_eq_left (by omega)]
    norm_num

/-- Lemma 1.2, parts (1) and (2), and the bound for every `k ≥ 2` that its proof gives; parts (3)
and (4) are `betaT_one` and `betaT_two`. -/
theorem beta_raw (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ 2 * (r : ℤ) - Ccount r k - Dminus r lam k - Dplus r lam k ∧
    (2 ≤ k ∨ k ∈ Lstar r lam →
      1 ≤ 2 * (r : ℤ) - Ccount r k - Dminus r lam k - Dplus r lam k) := by
  have h1 := Bsum_le hr hlam hk
  rw [Bsum, ← Dminus_eq, ← Dplus_eq] at h1
  refine ⟨by split_ifs at h1 <;> omega, ?_⟩
  rintro (h | h)
  · have h2 := total_lt hr (shifted_strictMono 1 hlam) (ell_pos lam) (ell_odd lam) h
    rw [← ell_eq_shifted, ← Dminus_eq, ← Dplus_eq] at h2
    omega
  · rw [ite_eq_left h] at h1
    omega

/-- The identification of the kernel in Lemma 3.1 with the part of degree `0`. -/
theorem degPart_zero (x : Fock r) : x ∈ degPart r 0 ↔ ∃ c : ℂ, x = algebraMap ℂ (Fock r) c := by
  have hc : ∀ c : ℂ, degOp r (algebraMap ℂ (Fock r) c) = 0 := fun c =>
    Leib.map_const (leib_genDer _ _) c
  rw [mem_degPart, zero_smul]
  constructor
  · intro hx
    obtain ⟨c, y, K, hy, h⟩ := exists_decomp x
    refine ⟨c, ?_⟩
    have h1 : ∑ N ∈ Finset.range K, ((N : ℂ) + 1) • y N = 0 := by
      have h2 := congrArg (degOp r) h
      rw [hx, map_add, hc, zero_add, map_sum] at h2
      rw [h2]
      exact Finset.sum_congr rfl fun N _ => (mem_degPart.1 (hy N)).symm
    have h3 := parts_eq_zero (z := fun N : ℕ => (N : ℂ) + 1)
      (fun a b hab => by simpa using hab)
      (y := fun N => ((N : ℂ) + 1) • y N) (fun N => Submodule.smul_mem _ _ (hy N)) h1
    have h4 : ∑ N ∈ Finset.range K, y N = 0 := Finset.sum_eq_zero fun N hN =>
      (smul_eq_zero.1 (h3 N hN)).resolve_left (Nat.cast_add_one_ne_zero N)
    rw [h, h4, add_zero]
  · rintro ⟨c, rfl⟩
    exact hc c

end

end OpenSuperstringRowOddColumnGap
