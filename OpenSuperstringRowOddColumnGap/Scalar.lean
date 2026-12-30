/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.GradedProduct
public import OpenSuperstringRowOddColumnGap.ScalarExp
public import OpenSuperstringRowOddColumnGap.NSWeights

/-!
# The scalar of the Neveu-Schwarz sector

For `r ≥ 1` and `λ = 0`: nonnegativity of the coefficients of degree at least `2`, the exact multiplicities
at the levels `1` to `4`, and positivity from level `5` on. These are parts 1 to 3 of Lemma 2.1 of the
written proof; part 4 is in `NSGaps`. The injection of colored partitions is replaced by the growth lemma
for graded products, and the witnesses outside its image by the three gains of that lemma.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

noncomputable section

/-! ## The low coefficients -/

/-- The factors of sizes `3` to `9`, with the numerator exponents `a2, ..., a5` and the denominator
exponents `b2, b3, b4`. -/
def lowBlocks (a2 a3 a4 a5 b2 b3 b4 : ℕ) : PowerSeries ℤ :=
  block 3 a2 0 * block 4 0 b2 * block 5 a3 0 * block 6 0 b3 * block 7 a4 0 * block 8 0 b4 *
    block 9 a5 0

/-- Reading off the first ten coefficients from a polynomial identity. -/
theorem low_coeff {a2 a3 a4 a5 b2 b3 b4 : ℕ} {p c : PowerSeries ℤ}
    (h : (1 - X) * ((1 + X ^ 3) ^ a2 * (1 + X ^ 5) ^ a3 * (1 + X ^ 7) ^ a4 * (1 + X ^ 9) ^ a5) =
      p * ((1 - X ^ 4) ^ b2 * (1 - X ^ 6) ^ b3 * (1 - X ^ 8) ^ b4) + X ^ 10 * c) :
    ∀ n < 10, coeff n ((1 - X) * lowBlocks a2 a3 a4 a5 b2 b3 b4) = coeff n p := by
  have hg : ∀ m b : ℕ, 1 ≤ m → (1 - X ^ m : PowerSeries ℤ) ^ b * inv1 (1 - X ^ m) ^ b = 1 :=
    fun m b hm => by
      rw [← mul_pow, mul_inv1_self (by simp [(show m ≠ 0 by omega)]), one_pow]
  have h4 := hg 4 b2 (by norm_num)
  have h6 := hg 6 b3 (by norm_num)
  have h8 := hg 8 b4 (by norm_num)
  set g4 := inv1 (1 - X ^ 4 : PowerSeries ℤ) ^ b2
  set g6 := inv1 (1 - X ^ 6 : PowerSeries ℤ) ^ b3
  set g8 := inv1 (1 - X ^ 8 : PowerSeries ℤ) ^ b4
  intro n hn
  refine coeff_eq_of_dvd (n := 10) ⟨c * g4 * g6 * g8, ?_⟩ hn
  have e : lowBlocks a2 a3 a4 a5 b2 b3 b4 = (1 + X ^ 3) ^ a2 * (1 + X ^ 5) ^ a3 * (1 + X ^ 7) ^ a4 *
      (1 + X ^ 9) ^ a5 * (g4 * g6 * g8) := by
    simp only [lowBlocks, block, pow_zero, mul_one, one_mul]
    ring
  rw [e]
  linear_combination (g4 * g6 * g8) * h + (p * ((1 - X ^ 6) ^ b3 * g6) * ((1 - X ^ 8) ^ b4 * g8)) * h4 +
    (p * ((1 - X ^ 8) ^ b4 * g8)) * h6 + p * h8

theorem low_one : ∀ n < 10, coeff n ((1 - X) * lowBlocks 1 2 2 2 2 2 2) =
    coeff n (1 - X + X ^ 3 + X ^ 4 + X ^ 7 + X ^ 7 + X ^ 8 + X ^ 8 + X ^ 8 + X ^ 9 :
        PowerSeries ℤ) :=
  low_coeff (c := -1 + 6 * X + 8 * X ^ 2 + 2 * X ^ 3 + 4 * X ^ 4 + X ^ 6 - 9 * X ^ 7 - 12 *
      X ^ 8 - 12 * X ^ 9 - 15 * X ^ 10 + 3 * X ^ 11 - 5 * X ^ 12 + 9 * X ^ 13 + 12 * X ^ 14
      + 15 * X ^ 15 + 24 * X ^ 16 + 6 * X ^ 17 + 11 * X ^ 18 - 9 * X ^ 19 - 8 * X ^ 20 - 12
      * X ^ 21 - 16 * X ^ 22 - 8 * X ^ 23 - 16 * X ^ 24 + 3 * X ^ 25 + 3 * X ^ 26 + 6 * X ^
      27 + 6 * X ^ 28 + 3 * X ^ 29 + 7 * X ^ 30 + X ^ 32 - 3 * X ^ 33 - 3 * X ^ 34 - X ^ 36)
      (by ring)

theorem low_two : ∀ n < 10, coeff n ((1 - X) * lowBlocks 0 2 3 4 1 2 4) =
    coeff n (1 - X + X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8 + X ^ 8 + X ^ 9 : PowerSeries ℤ) :=
  low_coeff (c := -3 + 4 * X + 7 * X ^ 2 + 6 * X ^ 3 + 5 * X ^ 4 + X ^ 5 + 10 * X ^ 6 - 7 *
      X ^ 7 - X ^ 8 - 19 * X ^ 9 - 15 * X ^ 10 - 3 * X ^ 11 - 21 * X ^ 12 + 7 * X ^ 13 - 21
      * X ^ 14 + 28 * X ^ 15 + 12 * X ^ 16 + 32 * X ^ 17 + 36 * X ^ 18 + 2 * X ^ 19 + 44 * X
      ^ 20 - 31 * X ^ 21 + 20 * X ^ 22 - 41 * X ^ 23 - 24 * X ^ 24 - 24 * X ^ 25 - 35 * X ^
      26 + 21 * X ^ 27 - 46 * X ^ 28 + 33 * X ^ 29 - 15 * X ^ 30 + 32 * X ^ 31 + 20 * X ^ 32
      + 2 * X ^ 33 + 26 * X ^ 34 - 20 * X ^ 35 + 27 * X ^ 36 - 29 * X ^ 37 + 2 * X ^ 38 - 12
      * X ^ 39 - 7 * X ^ 40 + 6 * X ^ 41 - 13 * X ^ 42 + 11 * X ^ 43 - 11 * X ^ 44 + 7 * X ^
      45 - 4 * X ^ 46 + 2 * X ^ 47 + 3 * X ^ 48 - 4 * X ^ 49 + 3 * X ^ 50 - 3 * X ^ 51 + 2 *
      X ^ 52 - 2 * X ^ 53 + X ^ 57 - X ^ 58) (by ring)

theorem low_three : ∀ n < 10, coeff n ((1 - X) * lowBlocks 0 1 3 4 1 1 4) =
    coeff n (1 - X + X ^ 4 + X ^ 7 + X ^ 7 + X ^ 8 + X ^ 8 : PowerSeries ℤ) :=
  low_coeff (c := -4 + 3 * X + 5 * X ^ 2 + 3 * X ^ 3 + 4 * X ^ 4 + 5 * X ^ 5 + 10 * X ^ 6 -
      8 * X ^ 7 + 4 * X ^ 8 - 15 * X ^ 9 - 11 * X ^ 10 - X ^ 11 - 11 * X ^ 12 - 20 * X ^ 14
      + 22 * X ^ 15 - 9 * X ^ 16 + 21 * X ^ 17 + 20 * X ^ 18 + 4 * X ^ 19 + 24 * X ^ 20 - 10
      * X ^ 21 + 25 * X ^ 22 - 33 * X ^ 23 - 20 * X ^ 25 - 11 * X ^ 26 + 8 * X ^ 27 - 21 * X
      ^ 28 + 15 * X ^ 29 - 19 * X ^ 30 + 21 * X ^ 31 - 5 * X ^ 32 + 6 * X ^ 33 + 5 * X ^ 34
      - 4 * X ^ 35 + 13 * X ^ 36 - 12 * X ^ 37 + 7 * X ^ 38 - 9 * X ^ 39 + X ^ 40 - 3 * X ^
      41 + 4 * X ^ 43 - 4 * X ^ 44 + 3 * X ^ 45 - 3 * X ^ 46 + X ^ 47 - X ^ 48 + X ^ 52 - X
      ^ 53) (by ring)

theorem low_four : ∀ n < 10, coeff n ((1 - X) * lowBlocks 0 1 2 4 1 1 3) =
    coeff n (1 - X + X ^ 4 + X ^ 7 + X ^ 8 + X ^ 8 + X ^ 9 : PowerSeries ℤ) :=
  low_coeff (c := -4 + 2 * X + 4 * X ^ 2 + 3 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5 + 8 * X ^ 6 - 3
      * X ^ 7 + 4 * X ^ 8 - 12 * X ^ 9 - 7 * X ^ 10 - X ^ 11 - 8 * X ^ 12 + X ^ 13 - 12 * X
      ^ 14 + 11 * X ^ 15 - 6 * X ^ 16 + 13 * X ^ 17 + 6 * X ^ 18 + 3 * X ^ 19 + 14 * X ^ 20
      - 7 * X ^ 21 + 11 * X ^ 22 - 12 * X ^ 23 + 2 * X ^ 24 - 13 * X ^ 25 - X ^ 26 + 3 * X ^
      27 - 7 * X ^ 28 + 7 * X ^ 29 - 8 * X ^ 30 + 6 * X ^ 31 - 3 * X ^ 32 + 3 * X ^ 33 - 2 *
      X ^ 34 + 4 * X ^ 36 - 4 * X ^ 37 + 2 * X ^ 38 - 2 * X ^ 39 + X ^ 40 - X ^ 41 + X ^ 45
      - X ^ 46) (by ring)

theorem low_five : ∀ n < 10, coeff n ((1 - X) * lowBlocks 0 1 2 3 1 1 3) =
    coeff n (1 - X + X ^ 4 + X ^ 7 + X ^ 8 + X ^ 8 : PowerSeries ℤ) :=
  low_coeff (c := -3 + 2 * X + 4 * X ^ 2 + 2 * X ^ 3 + 2 * X ^ 4 + 2 * X ^ 5 + 6 * X ^ 6 - 4
      * X ^ 7 + X ^ 8 - 8 * X ^ 9 - 7 * X ^ 10 - 6 * X ^ 12 - 8 * X ^ 14 + 8 * X ^ 15 + 7 *
      X ^ 17 + 8 * X ^ 18 + X ^ 19 + 8 * X ^ 20 - 4 * X ^ 21 + 5 * X ^ 22 - 7 * X ^ 23 - 4 *
      X ^ 24 - 4 * X ^ 25 - 2 * X ^ 26 + 2 * X ^ 27 - 4 * X ^ 28 + 2 * X ^ 29 - 2 * X ^ 30 +
      2 * X ^ 31 + X ^ 32 + X ^ 36 - X ^ 37) (by ring)


variable {r : ℕ}

theorem leadExp_zero (r : ℕ) : leadExp r (0 : Fin r → ℕ) = 0 := by simp [leadExp]

theorem antitone_zero' : Antitone (0 : Fin r → ℕ) := fun _ _ _ => le_rfl

theorem MNS_zero (hr : 1 ≤ r) : MNS r 0 = (1 - X) * gprod (nsA r 0) (nsB r 0) := by
  rw [MNS_eq hr antitone_zero', leadExp_zero, scalarFactor, ite_eq_left rfl, pow_zero, one_mul,
    nsProduct_eq]

theorem cNS_zero_succ (hr : 1 ≤ r) (n : ℕ) : cNS r 0 (n + 1) =
    coeff (n + 1) (gprod (nsA r 0) (nsB r 0)) - coeff n (gprod (nsA r 0) (nsB r 0)) := by
  have h : coeff (n + 1) (MNS r 0) = cNS r 0 (n + 1) := by rw [MNS, PowerSeries.coeff_mk]
  rw [← h, MNS_zero hr, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]

theorem nsA_even' (lam : Fin r → ℕ) (k : ℕ) : nsA r lam (2 * k) = 0 := by
  rw [nsA, oddExp, ite_eq_right (by omega)]

theorem nsB_odd' (lam : Fin r → ℕ) {m : ℕ} (hm : 1 ≤ m) : nsB r lam (2 * m - 1) = 0 := by
  rw [nsB, evenExp, ite_eq_left (by omega)]

theorem sizes_one (hr : 1 ≤ r) : nsA r 0 1 + nsB r 0 1 = 0 := by
  have h1 := nsA_odd (r := r) 0 (le_refl 1)
  have h2 := nsB_odd' (r := r) 0 (le_refl 1)
  rw [alphaT_zero_one hr] at h1
  exact Nat.add_eq_zero_iff.2 ⟨h1, h2⟩

theorem sizes_mono (hr : 1 ≤ r) (s : ℕ) (hs : 1 ≤ s) :
    nsA r 0 s + nsB r 0 s ≤ nsA r 0 (s + 1) + nsB r 0 (s + 1) := by
  rcases Nat.even_or_odd' s with ⟨k, rfl | rfl⟩
  · have h1 := nsA_odd (r := r) 0 (show 1 ≤ k + 1 by omega)
    have h2 := nsB_odd' (r := r) 0 (show 1 ≤ k + 1 by omega)
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at h1 h2
    rw [nsA_even', nsB_even, h1, h2]
    rcases Nat.lt_or_ge k 2 with h | h
    · obtain rfl : k = 1 := by omega
      rw [betaT_zero_one hr]; simp
    · have := (interlacing hr h).2; omega
  · have h1 := nsA_odd (r := r) 0 (show 1 ≤ k + 1 by omega)
    have h2 := nsB_odd' (r := r) 0 (show 1 ≤ k + 1 by omega)
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at h1 h2
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, nsA_even', nsB_even, h1, h2]
    rcases Nat.lt_or_ge (k + 1) 2 with h | h
    · obtain rfl : k = 0 := by omega
      rw [zero_add, alphaT_zero_one hr]; simp
    · have := (interlacing hr h).1; omega

theorem cNS_zero_zero (hr : 1 ≤ r) : cNS r 0 0 = 1 := by
  have h : coeff 0 (MNS r 0) = cNS r 0 0 := by rw [MNS, PowerSeries.coeff_mk]
  rw [← h, MNS_zero hr, sub_mul, one_mul, map_sub, PowerSeries.coeff_zero_X_mul, sub_zero,
    coeff_zero_gprod]

theorem cNS_zero_one (hr : 1 ≤ r) : cNS r 0 1 = -1 := by
  have h := sizes_one hr
  have h1 : nsB r 0 2 = 0 := by
    have := nsB_even (r := r) 0 1
    rwa [betaT_zero_one hr] at this
  rw [cNS_zero_succ hr 0, coeff_zero_gprod, coeff_gprod_le_two _ _ (by omega) (nsA_even' 0 1) h1
    (by norm_num), show nsA r 0 1 = 0 by omega]
  norm_num

/-- The inequality in part 1 of Lemma 2.1. -/
theorem cNS_zero_nonneg (hr : 1 ≤ r) {n : ℕ} (hn : 2 ≤ n) : 0 ≤ cNS r 0 n := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [cNS_zero_succ hr]
  exact sub_nonneg.2 (coeff_growth (sizes_one hr) (sizes_mono hr) (by omega))

/-! ## The levels one to four -/

theorem cNS_low (hr : 1 ≤ r) {n : ℕ} (hn : n < 10) : cNS r 0 n = coeff n ((1 - X) *
    lowBlocks (alphaT r 0 2).toNat (alphaT r 0 3).toNat (alphaT r 0 4).toNat (alphaT r 0 5).toNat
      (betaT r 0 2).toNat (betaT r 0 3).toNat (betaT r 0 4).toNat) := by
  have h : coeff n (MNS r 0) = cNS r 0 n := by rw [MNS, PowerSeries.coeff_mk]
  have h2 : partialBlock (nsA r 0) (nsB r 0) 9 = lowBlocks (alphaT r 0 2).toNat
      (alphaT r 0 3).toNat (alphaT r 0 4).toNat (alphaT r 0 5).toNat
      (betaT r 0 2).toNat (betaT r 0 3).toNat (betaT r 0 4).toNat := by
    have a1 := sizes_one hr
    have a3 := nsA_odd (r := r) 0 (show 1 ≤ 2 by norm_num)
    have a5 := nsA_odd (r := r) 0 (show 1 ≤ 3 by norm_num)
    have a7 := nsA_odd (r := r) 0 (show 1 ≤ 4 by norm_num)
    have a9 := nsA_odd (r := r) 0 (show 1 ≤ 5 by norm_num)
    have b3 := nsB_odd' (r := r) 0 (show 1 ≤ 2 by norm_num)
    have b5 := nsB_odd' (r := r) 0 (show 1 ≤ 3 by norm_num)
    have b7 := nsB_odd' (r := r) 0 (show 1 ≤ 4 by norm_num)
    have b9 := nsB_odd' (r := r) 0 (show 1 ≤ 5 by norm_num)
    have a2 := nsA_even' (r := r) 0 1
    have a4 := nsA_even' (r := r) 0 2
    have a6 := nsA_even' (r := r) 0 3
    have a8 := nsA_even' (r := r) 0 4
    have b2 := nsB_even (r := r) 0 1
    have b4 := nsB_even (r := r) 0 2
    have b6 := nsB_even (r := r) 0 3
    have b8 := nsB_even (r := r) 0 4
    rw [betaT_zero_one hr] at b2
    norm_num at a3 a5 a7 a9 b3 b5 b7 b9 a2 a4 a6 a8 b2 b4 b6 b8
    have e1 : partialBlock (nsA r 0) (nsB r 0) 1 = 1 := by
      rw [partialBlock, Icc_self, Finset.prod_singleton, show nsA r 0 1 = 0 by omega,
        show nsB r 0 1 = 0 by omega, block_zero]
    have s1 : partialBlock (nsA r 0) (nsB r 0) 2 = partialBlock (nsA r 0) (nsB r 0) 1 *
        block 2 (nsA r 0 2) (nsB r 0 2) := partialBlock_succ _ _ 1
    have s2 : partialBlock (nsA r 0) (nsB r 0) 3 = partialBlock (nsA r 0) (nsB r 0) 2 *
        block 3 (nsA r 0 3) (nsB r 0 3) := partialBlock_succ _ _ 2
    have s3 : partialBlock (nsA r 0) (nsB r 0) 4 = partialBlock (nsA r 0) (nsB r 0) 3 *
        block 4 (nsA r 0 4) (nsB r 0 4) := partialBlock_succ _ _ 3
    have s4 : partialBlock (nsA r 0) (nsB r 0) 5 = partialBlock (nsA r 0) (nsB r 0) 4 *
        block 5 (nsA r 0 5) (nsB r 0 5) := partialBlock_succ _ _ 4
    have s5 : partialBlock (nsA r 0) (nsB r 0) 6 = partialBlock (nsA r 0) (nsB r 0) 5 *
        block 6 (nsA r 0 6) (nsB r 0 6) := partialBlock_succ _ _ 5
    have s6 : partialBlock (nsA r 0) (nsB r 0) 7 = partialBlock (nsA r 0) (nsB r 0) 6 *
        block 7 (nsA r 0 7) (nsB r 0 7) := partialBlock_succ _ _ 6
    have s7 : partialBlock (nsA r 0) (nsB r 0) 8 = partialBlock (nsA r 0) (nsB r 0) 7 *
        block 8 (nsA r 0 8) (nsB r 0 8) := partialBlock_succ _ _ 7
    have s8 : partialBlock (nsA r 0) (nsB r 0) 9 = partialBlock (nsA r 0) (nsB r 0) 8 *
        block 9 (nsA r 0 9) (nsB r 0 9) := partialBlock_succ _ _ 8
    rw [s8, s7, s6, s5, s4, s3, s2, s1, e1, a2, b2, a3, b3, a4, b4, a5, b5, a6, b6, a7, b7, a8, b8,
      a9, b9, block_zero, one_mul, one_mul, lowBlocks]
  have h3 : (X : PowerSeries ℤ) ^ 10 ∣ gprod (nsA r 0) (nsB r 0) - partialBlock (nsA r 0) (nsB r 0) 9 :=
    (unip_block _ _).dvd_infProd le_rfl
  rw [← h, MNS_zero hr, ← h2]
  refine coeff_eq_of_dvd (n := 10) ?_ hn
  rw [← mul_sub]
  exact h3.mul_left _

theorem levels_one : mNS 1 0 1 = 1 ∧ mNS 1 0 2 = 0 ∧ mNS 1 0 3 = 2 ∧ mNS 1 0 4 = 1 := by
  have e : ∀ n < 10, cNS 1 0 n =
      coeff n (1 - X + X ^ 3 + X ^ 4 + X ^ 7 + X ^ 7 + X ^ 8 + X ^ 8 + X ^ 8 + X ^ 9 : PowerSeries ℤ) := fun n hn => (cNS_low le_rfl hn).trans (by
    rw [alphaT_zero_large le_rfl (by norm_num), alphaT_zero_large le_rfl (by norm_num),
      alphaT_zero_large le_rfl (by norm_num), alphaT_zero_large le_rfl (by norm_num),
      betaT_zero_large le_rfl (by norm_num), betaT_zero_large le_rfl (by norm_num),
      betaT_zero_large le_rfl (by norm_num)]
    exact low_one n hn)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mNS, e _ (by norm_num)] <;>
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_one]

theorem levels_two : mNS 2 0 1 = 0 ∧ mNS 2 0 2 = 1 ∧ mNS 2 0 3 = 1 ∧ mNS 2 0 4 = 1 := by
  have e : ∀ n < 10, cNS 2 0 n =
      coeff n (1 - X + X ^ 4 + X ^ 5 + X ^ 7 + X ^ 8 + X ^ 8 + X ^ 9 : PowerSeries ℤ) := fun n hn => (cNS_low (by norm_num) hn).trans (by
    rw [alphaT_zero_small (by norm_num) (by norm_num), alphaT_zero_large (by norm_num) (by norm_num),
      alphaT_zero_large (by norm_num) (by norm_num), alphaT_zero_large (by norm_num) (by norm_num),
      betaT_zero_small (by norm_num) (by norm_num), betaT_zero_middle (by norm_num) (by norm_num)
        (by norm_num), betaT_zero_large (by norm_num) (by norm_num)]
    exact low_two n hn)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mNS, e _ (by norm_num)] <;>
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_one]

theorem levels_three : mNS 3 0 1 = 0 ∧ mNS 3 0 2 = 0 ∧ mNS 3 0 3 = 2 ∧ mNS 3 0 4 = 0 := by
  have e : ∀ n < 10, cNS 3 0 n =
      coeff n (1 - X + X ^ 4 + X ^ 7 + X ^ 7 + X ^ 8 + X ^ 8 : PowerSeries ℤ) := fun n hn => (cNS_low (by norm_num) hn).trans (by
    rw [alphaT_zero_small (by norm_num) (by norm_num), alphaT_zero_small (by norm_num) (by norm_num),
      alphaT_zero_large (by norm_num) (by norm_num), alphaT_zero_large (by norm_num) (by norm_num),
      betaT_zero_small (by norm_num) (by norm_num), betaT_zero_small (by norm_num) (by norm_num),
      betaT_zero_middle (by norm_num) (by norm_num) (by norm_num)]
    exact low_three n hn)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mNS, e _ (by norm_num)] <;>
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_one]

theorem levels_four : mNS 4 0 1 = 0 ∧ mNS 4 0 2 = 0 ∧ mNS 4 0 3 = 1 ∧ mNS 4 0 4 = 1 := by
  have e : ∀ n < 10, cNS 4 0 n =
      coeff n (1 - X + X ^ 4 + X ^ 7 + X ^ 8 + X ^ 8 + X ^ 9 : PowerSeries ℤ) := fun n hn => (cNS_low (by norm_num) hn).trans (by
    rw [alphaT_zero_small (by norm_num) (by norm_num), alphaT_zero_small (by norm_num) (by norm_num),
      alphaT_zero_small (by norm_num) (by norm_num), alphaT_zero_large (by norm_num) (by norm_num),
      betaT_zero_small (by norm_num) (by norm_num), betaT_zero_small (by norm_num) (by norm_num),
      betaT_zero_small (by norm_num) (by norm_num)]
    exact low_four n hn)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mNS, e _ (by norm_num)] <;>
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_one]

theorem levels_five (hr : 5 ≤ r) :
    mNS r 0 1 = 0 ∧ mNS r 0 2 = 0 ∧ mNS r 0 3 = 1 ∧ mNS r 0 4 = 0 := by
  have e : ∀ n < 10, cNS r 0 n =
      coeff n (1 - X + X ^ 4 + X ^ 7 + X ^ 8 + X ^ 8 : PowerSeries ℤ) := fun n hn => (cNS_low (by omega) hn).trans (by
    rw [alphaT_zero_small (by norm_num) (by omega), alphaT_zero_small (by norm_num) (by omega),
      alphaT_zero_small (by norm_num) (by omega), alphaT_zero_small (by norm_num) (by omega),
      betaT_zero_small (by norm_num) (by omega), betaT_zero_small (by norm_num) (by omega),
      betaT_zero_small (by norm_num) (by omega)]
    exact low_five n hn)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [mNS, e _ (by norm_num)] <;>
    simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X, PowerSeries.coeff_one]

/-! ## The tail -/

theorem coeff_mul_ge {f g : PowerSeries ℤ} (hf : Nn f) (hg : Nn g) (i j : ℕ) :
    coeff i f * coeff j g ≤ coeff (i + j) (f * g) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.single_le_sum (f := fun p : ℕ × ℕ => coeff p.1 f * coeff p.2 g)
    (fun p _ => mul_nonneg (hf p.1) (hg p.2)) (a := (i, j)) (Finset.mem_antidiagonal.2 rfl)

theorem coeff_mul_ge_one {f g : PowerSeries ℤ} (hf : Nn f) (hg : Nn g) {i j n : ℕ}
    (hi : 1 ≤ coeff i f) (hj : 1 ≤ coeff j g) (hn : n = i + j) : 1 ≤ coeff n (f * g) := by
  have h1 := coeff_mul_ge hf hg i j
  have h2 := one_le_mul_of_one_le_of_one_le hi hj
  rw [hn]; exact h2.trans h1

theorem coeff_zero_block {m : ℕ} (hm : 1 ≤ m) (A B : ℕ) : 1 ≤ coeff 0 (block m A B) := by
  have := one_le_block hm A B 0
  rw [map_sub, PowerSeries.coeff_one, ite_eq_left rfl] at this
  linarith

theorem coeff_self_block {m : ℕ} (hm : 1 ≤ m) {A B : ℕ} (h : 1 ≤ A + B) :
    1 ≤ coeff m (block m A B) := by
  have h2 := block_first hm A B m
  rw [map_sub, map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), PowerSeries.coeff_mul_X_pow',
    ite_eq_left le_rfl, Nat.sub_self] at h2
  have h3 : coeff 0 ((A + B : ℕ) : PowerSeries ℤ) = ((A + B : ℕ) : ℤ) := by simp
  rw [h3] at h2
  omega

theorem coeff_mul_block {m : ℕ} (hm : 1 ≤ m) {A B : ℕ} (h : 1 ≤ B) (i : ℕ) :
    1 ≤ coeff (m * i) (block m A B) := by
  obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
  have e : block m A (b + 1) = inv1 (1 - X ^ m) * block m A b := by
    rw [block, block, pow_succ]; ring
  rw [e]
  refine coeff_mul_ge_one (nn_geom hm) (nn_block hm _ _) (i := m * i) (j := 0) ?_
    (coeff_zero_block hm _ _) rfl
  rw [coeff_geom hm, ite_eq_left (dvd_mul_right _ _)]

theorem coeff_zero_partial (A B : ℕ → ℕ) (K : ℕ) : 1 ≤ coeff 0 (partialBlock A B K) := by
  have := one_le_prod_blocks A B (Icc 1 K) (fun m hm => (mem_Icc.1 hm).1) 0
  rw [map_sub, PowerSeries.coeff_one, ite_eq_left rfl] at this
  rw [partialBlock]; linarith

theorem le_coeff_of_nn {f g : PowerSeries ℤ} (h : Nn (f - g)) (n : ℕ) : coeff n g ≤ coeff n f := by
  have := h n
  rw [map_sub] at this; linarith

theorem coeff_X_pow_mul_ge {k n : ℕ} {f : PowerSeries ℤ} (h : 1 ≤ coeff n f) :
    1 ≤ coeff (k + n) (X ^ k * f) := by
  rw [add_comm, PowerSeries.coeff_X_pow_mul]; exact h

theorem tail_of_gain (hr : 1 ≤ r) {n : ℕ} (hn : 1 ≤ n) {m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (h : 1 ≤ coeff (n + 1) (partialBlock (nsA r 0) (nsB r 0) (m - 1) * gain (nsA r 0) (nsB r 0) m)) :
    1 ≤ cNS r 0 (n + 1) := by
  have h1 := coeff_growth_gain (sizes_one hr) (sizes_mono hr) hn hm hmn
  rw [cNS_zero_succ hr, gprod]
  linarith

theorem alphaT_zero_pos (hr : 1 ≤ r) {m : ℕ} (hm : 3 ≤ m) : 1 ≤ alphaT r 0 m := by
  rcases Nat.lt_or_ge r m with h | h
  · rw [alphaT_zero_large hr h]; omega
  · rw [alphaT_zero_small (by omega) h]; omega

theorem betaT_zero_three (hr : 1 ≤ r) : 1 ≤ betaT r 0 3 := by
  have := (interlacing hr (show 2 ≤ 3 by norm_num)).1
  have := alphaT_zero_pos hr (le_refl 3); omega

/-- Part 3 of Lemma 2.1. -/
theorem scalar_tail (hr : 1 ≤ r) {N : ℕ} (hN : 5 ≤ N) : 1 ≤ mNS r 0 N := by
  have hmono := sizes_mono hr
  have nnP := nn_partialBlock (nsA r 0) (nsB r 0)
  have a5 : nsA r 0 5 = (alphaT r 0 3).toNat := nsA_odd 0 (show 1 ≤ 3 by norm_num)
  have b4 : nsB r 0 4 = (betaT r 0 2).toNat := nsB_even 0 2
  have b6 : nsB r 0 6 = (betaT r 0 3).toNat := nsB_even 0 3
  have pa3 := alphaT_zero_pos hr (le_refl 3)
  have pb2 := betaT_two hr (antitone_zero' (r := r))
  have pb3 := betaT_zero_three hr
  rw [mNS]
  rcases Nat.even_or_odd' N with ⟨a, rfl | rfl⟩
  · rcases Nat.lt_or_ge a 4 with h | h
    · obtain rfl : a = 3 := by omega
      rcases Nat.lt_or_ge r 2 with h2 | h2
      · obtain rfl : r = 1 := by omega
        have e3 : nsA 1 0 3 = 1 := by
          have := nsA_odd (r := 1) 0 (show 1 ≤ 2 by norm_num)
          rwa [alphaT_zero_large le_rfl (by norm_num)] at this
        have e5 : nsA 1 0 5 = 2 := by
          rw [a5, alphaT_zero_large le_rfl (by norm_num)]; norm_num
        refine tail_of_gain hr (n := 12) (by norm_num) (m := 4) (by norm_num) (by norm_num) ?_
        refine coeff_mul_ge_one (nnP _) (nn_gain hmono (by norm_num)) (i := 3) (j := 10) ?_ ?_ rfl
        · rw [show 4 - 1 = 2 + 1 from rfl, partialBlock_succ]
          exact coeff_mul_ge_one (nnP _) (nn_block (by norm_num) _ _) (i := 0) (j := 3)
            (coeff_zero_partial _ _ _) (coeff_self_block (by norm_num)
              (by simp only [Nat.reduceAdd]; omega)) rfl
        · refine le_trans ?_ (le_coeff_of_nn (gain_two hmono (m := 4) (by norm_num)
            (Or.inl (by simp only [Nat.reduceAdd]; omega))) 10)
          exact coeff_X_pow_mul_ge (n := 0) (coeff_zero_block (by norm_num) _ _)
      · have e7 : nsA r 0 7 = (alphaT r 0 4).toNat := nsA_odd 0 (show 1 ≤ 4 by norm_num)
        have e7' : nsB r 0 7 = 0 := nsB_odd' 0 (show 1 ≤ 4 by norm_num)
        have e6 : nsA r 0 6 = 0 := nsA_even' 0 3
        have hlt : betaT r 0 3 + 1 ≤ alphaT r 0 4 := by
          rcases Nat.lt_or_ge r 3 with h3 | h3
          · obtain rfl : r = 2 := by omega
            rw [betaT_zero_middle (by norm_num) (by norm_num) (by norm_num),
              alphaT_zero_large (by norm_num) (by norm_num)]; norm_num
          · rw [betaT_zero_small (by norm_num) h3]
            rcases Nat.lt_or_ge r 4 with h4 | h4
            · rw [alphaT_zero_large hr (by omega)]; omega
            · rw [alphaT_zero_small (by norm_num) h4]; norm_num
        refine tail_of_gain hr (n := 12) (by norm_num) (m := 6) (by norm_num) (by norm_num) ?_
        refine coeff_mul_ge_one (nnP _) (nn_gain hmono (by norm_num)) (i := 0) (j := 13)
          (coeff_zero_partial _ _ _) ?_ rfl
        refine le_trans ?_ (le_coeff_of_nn (gain_step (A := nsA r 0) (B := nsB r 0) (m := 6)
          (by norm_num) (by simp only [Nat.reduceAdd]; omega)) 13)
        exact coeff_X_pow_mul_ge (k := 7) (n := 6) (coeff_self_block (by norm_num) (by omega))
    · refine tail_of_gain hr (n := 2 * (2 * a)) (by omega) (m := 5) (by norm_num) (by omega) ?_
      refine coeff_mul_ge_one (nnP _) (nn_gain hmono (by norm_num)) (i := 4 * (a - 4)) (j := 17)
        ?_ ?_ (by omega)
      · rw [show 5 - 1 = 3 + 1 from rfl, partialBlock_succ]
        exact coeff_mul_ge_one (nnP _) (nn_block (by norm_num) _ _) (i := 0) (j := 4 * (a - 4))
          (coeff_zero_partial _ _ _) (coeff_mul_block (by norm_num) (by
            simp only [Nat.reduceAdd]; omega) _) (by omega)
      · refine le_trans ?_ (le_coeff_of_nn (gain_two hmono (m := 5) (by norm_num)
          (Or.inr (by simp only [Nat.reduceAdd]; omega))) 17)
        exact coeff_X_pow_mul_ge (k := 12) (n := 5) (coeff_self_block (by norm_num) (by omega))
  · have ha := nsA_odd (r := r) 0 (show 1 ≤ a + 1 by omega)
    rw [show 2 * (a + 1) - 1 = 2 * a + 1 by omega] at ha
    have := alphaT_zero_pos hr (show 3 ≤ a + 1 by omega)
    refine tail_of_gain hr (n := 2 * (2 * a + 1)) (by omega) (m := 2 * a + 1) (by omega) (by omega) ?_
    refine coeff_mul_ge_one (nnP _) (nn_gain hmono (by omega)) (i := 0) (j := 2 * (2 * a + 1) + 1)
      (coeff_zero_partial _ _ _) ?_ (by omega)
    refine le_trans ?_ (le_coeff_of_nn (gain_pair hmono (m := 2 * a + 1) (by omega) (by omega)) _)
    rw [PowerSeries.coeff_X_pow, ite_eq_left rfl]

end

end OpenSuperstringRowOddColumnGap
