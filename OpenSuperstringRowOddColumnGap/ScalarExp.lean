/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.NSFormula

/-!
# The exponents of the scalar

The exponents of the product formula for the weight zero in closed form, and their interlacing. This is
Step 1.6 of the written proof.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open Finset

variable {r : ℕ}

theorem Asum_zero (r : ℕ) {m : ℕ} (hm : 1 ≤ m) : Asum r 0 m =
    (r + 1 - m) + (r - (m - 1 - r)) + if 2 ≤ m ∧ m ≤ r then 1 else 0 := by
  have h1 : (2 * m - 1 ∈ Lstar r (0 : Fin r → ℕ)) ↔ 2 ≤ m ∧ m ≤ r := by
    rw [mem_Lstar]
    constructor
    · rintro ⟨i, hi, h⟩
      have := hi rfl
      rw [Lval, Pi.zero_apply] at h; omega
    · intro h
      refine ⟨⟨r - m, by omega⟩, fun _ => ?_, ?_⟩
      · simp only; omega
      · rw [Lval, Pi.zero_apply]; simp only; omega
  have h2 : ∑ i, Ncount r (Lval r 0 i) (2 * m - 1) =
      ((range r).filter fun i => i + m ≤ r).card + ((range r).filter fun i => m ≤ i + 1 + r).card := by
    rw [← sum_Ncount_rev, ← card_fin_filter r fun i => i + m ≤ r,
      ← card_fin_filter r fun i => m ≤ i + 1 + r, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := i.2
    rw [Ncount_eq, ell, Pi.zero_apply]
    split_ifs <;> omega
  have h3 : (range r).filter (fun i => i + m ≤ r) = range (r + 1 - m) := by
    ext i; simp only [mem_filter, mem_range]; omega
  have h4 : (range r).filter (fun i => m ≤ i + 1 + r) = Ico (m - 1 - r) r := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [Asum, h2, h3, h4, card_range, Nat.card_Ico]
  simp only [h1]

theorem Dm_ell_zero (r : ℕ) {k : ℕ} (hk : 1 ≤ k) : Dm (ell r 0) k = r - k := by
  rw [← Dm_col r hk, Dm, Dm]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, ell, Pi.zero_apply, Fin.lt_def]
  omega

theorem Dp_ell_zero (r k : ℕ) : Dp (ell r 0) k = k / 2 - (k - r) := by
  have := card_pairs (r := r) (fun i j => i < j ∧ 2 * (0 + i) + 1 + (2 * (0 + j) + 1) = 2 * k)
    (fun i => if 2 * i + 1 < k then k - i else 0) fun i j _ _ => by
      constructor
      · rintro ⟨h1, h2⟩
        rw [ite_eq_left (by omega)]; omega
      · intro h
        split_ifs at h
        all_goals omega
  rw [Dp]
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · rw [show (range r).filter (fun i => 1 ≤ (if 2 * i + 1 < k then k - i else 0) ∧
        (if 2 * i + 1 < k then k - i else 0) ≤ r) = Ico (k - r) (k / 2) by
      ext i; simp only [mem_filter, mem_range, mem_Ico]; split_ifs <;> omega, Nat.card_Ico]

theorem Bsum_zero (r : ℕ) {k : ℕ} (hk : 1 ≤ k) : Bsum r 0 k =
    Ccount r k + (r - k) + (k / 2 - (k - r)) +
      if k % 2 = 1 ∧ 3 ≤ k ∧ k + 1 ≤ 2 * r then 1 else 0 := by
  have h1 : (k ∈ Lstar r (0 : Fin r → ℕ)) ↔ k % 2 = 1 ∧ 3 ≤ k ∧ k + 1 ≤ 2 * r := by
    rw [mem_Lstar]
    constructor
    · rintro ⟨i, hi, h⟩
      have := hi rfl
      rw [Lval, Pi.zero_apply] at h; omega
    · intro h
      refine ⟨⟨r - 1 - k / 2, by omega⟩, fun _ => ?_, ?_⟩
      · simp only; omega
      · rw [Lval, Pi.zero_apply]; simp only; omega
  rw [Bsum, Dm_ell_zero r hk, Dp_ell_zero]
  simp only [h1]

theorem alphaT_zero_one (hr : 1 ≤ r) : alphaT r 0 1 = 0 := by
  rw [alphaT_eq, Asum_zero r le_rfl]; split_ifs <;> omega

theorem alphaT_zero_small {m : ℕ} (h2 : 2 ≤ m) (hm : m ≤ r) : alphaT r 0 m = (m : ℤ) - 2 := by
  rw [alphaT_eq, Asum_zero r (by omega)]; split_ifs <;> omega

theorem alphaT_zero_large (hr : 1 ≤ r) {m : ℕ} (hm : r + 1 ≤ m) :
    alphaT r 0 m = min (2 * (r : ℤ)) ((m : ℤ) - 1) := by
  rw [alphaT_eq, Asum_zero r (by omega)]; split_ifs <;> omega

theorem betaT_zero_one (hr : 1 ≤ r) : betaT r 0 1 = 0 := by
  rw [betaT_eq, Bsum_one_zero hr]; push_cast; ring

theorem betaT_zero_small {k : ℕ} (h2 : 2 ≤ k) (hk : k ≤ r) :
    betaT r 0 k = 2 * ((k / 2 : ℕ) : ℤ) - 1 := by
  rw [betaT_eq, Bsum_zero r (by omega), Ccount]; split_ifs <;> omega

theorem betaT_zero_middle {k : ℕ} (h2 : 2 ≤ k) (hk : r + 1 ≤ k) (hk' : k ≤ 2 * r - 1) :
    betaT r 0 k = 2 * ((k / 2 : ℕ) : ℤ) := by
  rw [betaT_eq, Bsum_zero r (by omega), Ccount]; split_ifs <;> omega

theorem betaT_zero_large (hr : 1 ≤ r) {k : ℕ} (hk : 2 * r ≤ k) : betaT r 0 k = 2 * (r : ℤ) := by
  rw [betaT_eq, Bsum_zero r (by omega), Ccount]; split_ifs <;> omega

theorem interlacing (hr : 1 ≤ r) {k : ℕ} (hk : 2 ≤ k) :
    alphaT r 0 k ≤ betaT r 0 k ∧ betaT r 0 k ≤ alphaT r 0 (k + 1) := by
  rw [alphaT_eq, alphaT_eq, betaT_eq, Asum_zero r (by omega), Asum_zero r (by omega),
    Bsum_zero r (by omega), Ccount]
  split_ifs <;> omega

end OpenSuperstringRowOddColumnGap
