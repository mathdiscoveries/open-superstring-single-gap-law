/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.GradedProduct
public import OpenSuperstringRowOddColumnGap.NSFormula

/-!
# Neveu-Schwarz multiplicities of a nonzero weight

For `r ≥ 1` and a weakly decreasing `λ ≠ 0`, the product formula is read as a graded product with
nonnegative exponents. The file also evaluates the exponents that the classification uses: `α̃_1` of a
rectangle `(k^h)` with `k ≥ 1` and `1 ≤ h ≤ r`, the bound `α̃_m ≥ 1` for `m ≥ 2` if the first two entries of
`λ` are positive, and a criterion for `β̃_3 ≥ 1`. `NSGaps` applies the criterion to the single rows and to
the columns `(1^h)` with `3 ≤ h ≤ r`.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

noncomputable section

variable {r : ℕ}

/-- The numerator exponents over all sizes. -/
def nsA (r : ℕ) (lam : Fin r → ℕ) : ℕ → ℕ := oddExp fun m => (alphaT r lam m).toNat

/-- The denominator exponents over all sizes. -/
def nsB (r : ℕ) (lam : Fin r → ℕ) : ℕ → ℕ := evenExp fun k => (betaT r lam k).toNat

theorem nsProduct_eq (r : ℕ) (lam : Fin r → ℕ) : nsProduct r lam = gprod (nsA r lam) (nsB r lam) :=
  regroup _ _

theorem cNS_eq (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h0 : lam ≠ 0) (n : ℕ) :
    cNS r lam n = if leadExp r lam ≤ n then
      coeff (n - leadExp r lam) (gprod (nsA r lam) (nsB r lam)) else 0 := by
  have h : coeff n (MNS r lam) = cNS r lam n := by rw [MNS, PowerSeries.coeff_mk]
  rw [← h, MNS_eq hr hlam, scalarFactor, ite_eq_right h0, mul_one, nsProduct_eq,
    PowerSeries.coeff_X_pow_mul']

theorem nsA_odd (lam : Fin r → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    nsA r lam (2 * m - 1) = (alphaT r lam m).toNat := by
  rw [nsA, oddExp, ite_eq_left (by omega), show (2 * m - 1 + 1) / 2 = m by omega]

theorem nsB_even (lam : Fin r → ℕ) (k : ℕ) : nsB r lam (2 * k) = (betaT r lam k).toNat := by
  rw [nsB, evenExp, ite_eq_right (by omega), show 2 * k / 2 = k by omega]

theorem betaT_one (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h0 : lam ≠ 0) :
    betaT r lam 1 = (numParts lam : ℤ) - 1 := by
  have := Bsum_one hr hlam h0
  rw [betaT_eq]; omega

theorem betaT_two (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) : 1 ≤ betaT r lam 2 := by
  have h := total_lt hr (shifted_strictMono 1 hlam) (ell_pos lam) (ell_odd lam) (le_refl 2)
  have h2 : 2 ∉ Lstar r lam := fun h => by
    obtain ⟨i, -, hi⟩ := mem_Lstar.1 h
    rw [Lval] at hi; omega
  rw [betaT_eq, Bsum, ell_eq_shifted, ite_eq_right h2]
  omega

theorem step_c (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h0 : lam ≠ 0) {k : ℕ}
    (hk : 1 ≤ k) (h : 1 ≤ betaT r lam k) (n : ℕ) : cNS r lam n ≤ cNS r lam (n + 2 * k) := by
  have hB : 1 ≤ nsB r lam (2 * k) := by rw [nsB_even]; omega
  rw [cNS_eq hr hlam h0, cNS_eq hr hlam h0]
  split_ifs with h1 h2 h2
  · rw [show n + 2 * k - leadExp r lam = n - leadExp r lam + 2 * k by omega]
    exact gprod_step _ _ (by omega) hB _
  · omega
  · exact nn_gprod _ _ _
  · exact le_rfl

theorem nonneg_c (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h0 : lam ≠ 0) (n : ℕ) :
    0 ≤ cNS r lam n := by
  rw [cNS_eq hr hlam h0]
  split_ifs
  · exact nn_gprod _ _ _
  · exact le_rfl

/-! ## The exponents `α̃` -/

theorem Asum_two {lam : Fin r → ℕ} {m : ℕ} {i j : Fin r} (hij : i ≠ j)
    (hi : Ncount r (Lval r lam i) (2 * m - 1) ≤ 1) (hj : Ncount r (Lval r lam j) (2 * m - 1) ≤ 1) :
    Asum r lam m + 1 ≤ 2 * r := by
  have h2 := Finset.add_sum_erase univ (fun i => Ncount r (Lval r lam i) (2 * m - 1)) (mem_univ i)
  have h3 := Finset.add_sum_erase (univ.erase i) (fun i => Ncount r (Lval r lam i) (2 * m - 1))
    (mem_erase.2 ⟨hij.symm, mem_univ j⟩)
  have h4 := Finset.sum_le_card_nsmul ((univ.erase i).erase j)
    (fun i => Ncount r (Lval r lam i) (2 * m - 1)) 2 fun i _ => Ncount_le_two _ _ _
  rw [Finset.card_erase_of_mem (mem_erase.2 ⟨hij.symm, mem_univ j⟩),
    Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h4
  have h5 : 2 ≤ r := by
    have h6 : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have := i.2; have := j.2; omega
  rw [Asum]
  split_ifs <;> omega

/-- Used for `α̃_2` and `α̃_3` in cases (a) and (b) of Section 2.2 of the written proof. -/
theorem alphaT_two_rows {lam : Fin r → ℕ} (h : 2 ≤ r) (h0 : 1 ≤ lam ⟨0, by omega⟩)
    (h1 : 1 ≤ lam ⟨1, h⟩) {m : ℕ} (hm : 2 ≤ m) : 1 ≤ alphaT r lam m := by
  have := Asum_two (r := r) (lam := lam) (m := m) (i := ⟨0, by omega⟩) (j := ⟨1, h⟩)
    (fun h => by simp at h) (by rw [Ncount_eq, Lval]; simp only; split_ifs <;> omega)
    (by rw [Ncount_eq, Lval]; simp only; split_ifs <;> omega)
  rw [alphaT_eq]; omega

theorem alphaT_large (hr : 1 ≤ r) (lam : Fin r → ℕ) : ∃ m, 1 ≤ m ∧ 1 ≤ alphaT r lam m := by
  set K := Finset.univ.sup (Lval r lam) with hK
  have hle : ∀ i, Lval r lam i ≤ K := fun i => Finset.le_sup (mem_univ i)
  refine ⟨K + 2 * r + 1, by omega, ?_⟩
  have h1 : ∑ i, Ncount r (Lval r lam i) (2 * (K + 2 * r + 1) - 1) = 0 :=
    Finset.sum_eq_zero fun i _ => by
      have := hle i
      rw [Ncount_eq]; split_ifs <;> omega
  have h2 : 2 * (K + 2 * r + 1) - 1 ∉ Lstar r lam := fun h => by
    obtain ⟨i, -, hi⟩ := mem_Lstar.1 h
    have := hle i; omega
  rw [alphaT_eq, Asum, h1, ite_eq_right h2]; omega

/-- Equation (8) of the written proof. -/
theorem alphaT_rect (hr : 1 ≤ r) {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) (hhr : h ≤ r) :
    alphaT r (rect r k h) 1 = min (2 * (h : ℤ)) (2 * k - 1) - if h < r then 1 else 0 := by
  have h0 : rect r k h ≠ 0 := fun h => by
    have := congrFun h ⟨0, hr⟩
    simp only [rect, Pi.zero_apply] at this
    rw [ite_eq_left (by omega)] at this
    omega
  have h1 : (1 ∈ Lstar r (rect r k h)) ↔ h < r := by
    rw [one_mem_Lstar hr h0, rect, Fin.val_rev]
    simp only
    split_ifs <;> omega
  have h2 : ∑ i, Ncount r (Lval r (rect r k h) i) (2 * 1 - 1) + min h (k - 1) + min h k = 2 * r := by
    have e1 : ((range r).filter fun i => i < min h (k - 1)).card = min h (k - 1) := by
      rw [show (range r).filter (fun i => i < min h (k - 1)) = range (min h (k - 1)) by
        ext i; simp only [mem_filter, mem_range]; omega, card_range]
    have e2 : ((range r).filter fun i => i < min h k).card = min h k := by
      rw [show (range r).filter (fun i => i < min h k) = range (min h k) by
        ext i; simp only [mem_filter, mem_range]; omega, card_range]
    have e3 : ∑ _i : Fin r, 2 = 2 * r := by simp [mul_comm]
    conv_lhs => rw [← e1, ← e2]
    rw [← card_fin_filter r fun i => i < min h (k - 1), ← card_fin_filter r fun i => i < min h k,
      Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← e3]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := i.2
    rw [Ncount_eq, Lval, rect]
    split_ifs <;> omega
  rw [alphaT_eq, Asum]
  simp only [show 2 * 1 - 1 = 1 from rfl, h1] at h2 ⊢
  split_ifs <;> omega

/-! ## The exponent `β̃_3` -/

/-- The estimate for `β̃_3` in cases (c) and (d) of Section 2.2 of the written proof, with one criterion in
place of the separate ranks. -/
theorem betaT_three (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam)
    (h : ∀ i, ell r lam i = 3 → r = 1 ∨ ∃ j, ell r lam j = 1 ∨ ell r lam j = 5) :
    1 ≤ betaT r lam 3 := by
  have hm : StrictMono (ell r lam) := shifted_strictMono 1 hlam
  have h1 := total_lt hr hm (ell_pos lam) (ell_odd lam) (show 2 ≤ 3 by norm_num)
  suffices Bsum r lam 3 + 1 ≤ 2 * r by rw [betaT_eq]; omega
  rw [Bsum]
  split_ifs with h3
  · obtain ⟨i', -, hi'⟩ := mem_Lstar.1 h3
    obtain ⟨i, hi⟩ : ∃ i, ell r lam i = 3 := ⟨Fin.rev i', by rw [ell_eq, Fin.rev_rev, hi']⟩
    have hC := Ccount_le r (k := 3)
    have hC' : 2 * r - 1 < 3 → Ccount r 3 = 0 := fun h => by rw [Ccount]; split_ifs <;> omega
    have hDp := Dp_le_half hm (ell_pos lam) (ell_odd lam) 3
    rcases h i hi with rfl | ⟨j, hj⟩
    · have h4 := Dm_succ_le le_rfl hm (show 1 ≤ 3 by norm_num)
      have h5 : Dp (ell 1 lam) 3 = 0 := by
        rw [Dp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro p - ⟨h6, -⟩
        have := Fin.lt_def.1 h6; have := p.2.2; omega
      have := hC' (by norm_num)
      omega
    · have hij : i ≠ j := fun h => by rw [h] at hi; omega
      have hr2 : 2 ≤ r := by
        have h6 : i.val ≠ j.val := fun h => hij (Fin.ext h)
        have := i.2; have := j.2; omega
      have h4 := Dm_add_card hm (k := 3) {i, j} fun x hx y => by
        have := ell_pos lam y
        rcases mem_insert.1 hx with rfl | hx
        · omega
        · rw [mem_singleton.1 hx]; omega
      rw [Finset.card_pair hij] at h4
      have h8 : r = 2 → Ccount r 3 = 1 := fun h => by subst h; rfl
      rcases Nat.eq_zero_or_pos (Dp (ell r lam) 3) with h5 | h5
      · by_cases h7 : r = 2
        · have := h8 h7; omega
        · have := hC (by omega); omega
      · obtain ⟨p, hp⟩ := Finset.card_pos.1 h5
        obtain ⟨h6, h7⟩ := (mem_filter.1 hp).2
        have h9 := hm h6
        have o1 := ell_odd lam p.1
        have o2 := ell_odd lam p.2
        have e1 : ell r lam p.1 = 1 := by have := ell_pos lam p.1; omega
        have e2 : ell r lam p.2 = 5 := by omega
        have n1 : i ≠ p.1 := fun h => by rw [h] at hi; omega
        have n2 : i ≠ p.2 := fun h => by rw [h] at hi; omega
        have h4' := Dm_add_card hm (k := 3) {i, p.1, p.2} fun x hx y => by
          have := ell_pos lam y
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> omega
        rw [Finset.card_eq_three.2 ⟨i, p.1, p.2, n1, n2, ne_of_lt h6, rfl⟩] at h4'
        have := hC (by omega)
        omega
  · omega

end

end OpenSuperstringRowOddColumnGap
