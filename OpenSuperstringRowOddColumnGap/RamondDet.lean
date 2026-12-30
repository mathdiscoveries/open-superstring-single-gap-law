/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.GradedProduct
public import OpenSuperstringRowOddColumnGap.Bounds

/-!
# The determinant of the Ramond sector with counted factors

For `r ≥ 1` and a weakly decreasing `λ`, the determinant formula of the Ramond sector is written with
`q = X²` in terms of infinite products, before common factors are cancelled. `RamondFormula` derives the
product formula for twice the multiplicity series from it, and weak growth from the exponents. This route
replaces the use of complete reducibility for `Sp(2r)` in Section 3 of the written proof.
`ModeKernel` shows that the mode-shifting derivation has kernel exactly the constants and is injective
in each positive degree `N ≥ 1`.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

noncomputable section

variable {r : ℕ}

/-- The vector `shifted 2 λ` lists twice the numbers `λ_a + r - a + 1`, which play the part of the `L_a`
in the Ramond sector. Its positivity is a hypothesis of `det_infProd`. -/
theorem shifted_two_pos (lam : Fin r → ℕ) (i : Fin r) : 1 ≤ shifted 2 lam i := by
  rw [shifted]; omega

theorem shifted_two_even (lam : Fin r → ℕ) (i : Fin r) : shifted 2 lam i % 2 = 0 := by
  rw [shifted]; omega

/-- The sum behind the numerator exponents. -/
def raSum (r : ℕ) (lam : Fin r → ℕ) (m : ℕ) : ℕ := ∑ i, Ncount r (shifted 2 lam i) (2 * m)

/-- How many of the numbers `λ_a + r - a + 1` are equal to `m`. -/
def hit (lam : Fin r → ℕ) (m : ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin r => shifted 2 lam i / 2 = m).card

/-- The sum behind the denominator exponents. -/
def rbSum (r : ℕ) (lam : Fin r → ℕ) (m : ℕ) : ℕ :=
  Ccount r m + Dm (shifted 2 lam) m + Dp (shifted 2 lam) m + hit lam m

/-- The number of the `λ_a + r - a + 1` that are at most `r`. -/
def zeroCount (lam : Fin r → ℕ) : ℕ :=
  ∑ i, (Finset.univ.filter fun j : Fin r => shifted 2 lam i = 2 * (j.val + 1)).card

theorem hit_le_one {lam : Fin r → ℕ} (hlam : Antitone lam) (m : ℕ) : hit lam m ≤ 1 := by
  refine Finset.card_le_one.2 fun i hi j hj => (shifted_strictMono 2 hlam).injective ?_
  have h1 := (mem_filter.1 hi).2
  have h2 := (mem_filter.1 hj).2
  have := shifted_two_even lam i
  have := shifted_two_even lam j
  omega

theorem raSum_le (lam : Fin r → ℕ) (m : ℕ) : raSum r lam m ≤ 2 * r := by
  have := Finset.sum_le_card_nsmul univ (fun i => Ncount r (shifted 2 lam i) (2 * m)) 2
    fun i _ => by rw [Ncount_eq]; split_ifs <;> omega
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  rw [raSum]; omega

/-- The series `t` of the Ramond sector after `q = X²`. -/
theorem tot_eq_ramond : dbl (tot (F1 1 1)) * infProd wf ^ 2 = infProd (uf 0) ^ 2 := by
  have h1 : Unip fun m => (1 + X ^ m : PowerSeries ℤ) := fun _ _ => by simp
  have h2 : Unip fun m => (1 - X ^ m : PowerSeries ℤ) := fun _ _ => by simp
  have e1 : tot (F1 1 1) * infProd (fun m => (1 - X ^ m : PowerSeries ℤ)) ^ 2 =
      infProd (fun m => (1 + X ^ m : PowerSeries ℤ)) ^ 2 := by
    have h3 : tot (F1 1 1) = infProd (fun m => (1 + X ^ m : PowerSeries ℤ)) ^ 2 *
        inv1 (infProd fun m => (1 - X ^ m : PowerSeries ℤ)) ^ 2 := by
      rw [tot_F1 le_rfl le_rfl, ← infProd_inv1 h2, ← infProd_const_pow h1,
        ← infProd_const_pow h2.inv, ← infProd_mul (h1.pow _) (h2.inv.pow _)]
      refine infProd_congr fun m hm => ?_
      rw [show 1 + 1 * (m - 1) = m by omega, one_mul]
    rw [h3]
    have h4 := inv1_mul_self (constantCoeff_infProd fun m => (1 - X ^ m : PowerSeries ℤ))
    linear_combination (infProd fun m => (1 + X ^ m : PowerSeries ℤ)) ^ 2 *
      (inv1 (infProd fun m => (1 - X ^ m : PowerSeries ℤ)) *
        infProd (fun m => (1 - X ^ m : PowerSeries ℤ)) + 1) * h4
  have e2 := congrArg dbl e1
  rw [map_mul, map_pow, map_pow, dbl_infProd h1, dbl_infProd h2] at e2
  have f1 : infProd (fun m => dbl (1 + X ^ m : PowerSeries ℤ)) = infProd (uf 0) :=
    infProd_congr fun m _ => by rw [map_add, map_one, map_pow, dbl_X, uf, ← pow_mul, Nat.sub_zero]
  have f2 : infProd (fun m => dbl (1 - X ^ m : PowerSeries ℤ)) = infProd wf :=
    infProd_congr fun m _ => by rw [map_sub, map_one, map_pow, dbl_X, wf, ← pow_mul]
  rwa [f1, f2] at e2

/-- The determinant formula with the counts, before the factors are cancelled. -/
theorem ramond_det (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) {E : ℕ}
    (hE : ∑ i, ∑ j : Fin r, max (shifted 2 lam i) (2 * (j.val + 1)) =
      ∑ j : Fin r, 2 * (j.val + 1) +
        ∑ i, ∑ j ∈ Ioi i, (shifted 2 lam j + 2 * (j.val + 1)) + E) :
    dbl (PowerSeries.mk (mR2 r lam)) * (2 ^ zeroCount lam * infProd fun m => uf 0 m ^ raSum r lam m) *
        infProd wf ^ (2 * r) =
      2 ^ r * X ^ E * (infProd fun k => wf k ^ rbSum r lam k) * infProd (uf 0) ^ (2 * r) := by
  have hdet := det_infProd hr (o := 0) (by norm_num) (shifted_strictMono 2 hlam)
    (shifted_two_pos lam) (shifted_two_even lam)
    (f := fun i j => dbl (psi gR (2 * lam (Fin.rev i) + 1 + rho2 r (Fin.rev i)) j))
    (t := dbl (2 * tot (F1 1 1))) (E := E) (fun i j => by
      have := congrArg dbl (psi_gR (lam (Fin.rev i) + i.val + 1) j.val)
      simp only [map_mul, map_add, map_sub, map_one, map_pow, dbl_X, ← pow_mul] at this
      have h : (2 * (lam (Fin.rev i) : ℤ) + 1 + rho2 r (Fin.rev i)) =
          2 * ((lam (Fin.rev i) + i.val + 1 : ℕ) : ℤ) := by
        rw [rho2, Fin.val_rev]
        have := i.2
        push_cast [Nat.cast_sub (show i.val + 1 ≤ r by omega)]
        ring
      rw [h, map_mul, shifted, show 2 * (lam (Fin.rev i) + i.val) + 2 =
        2 * (lam (Fin.rev i) + i.val + 1) by ring]
      exact this) hE
  have hM : (Matrix.of fun i j : Fin r =>
      dbl (psi gR (2 * lam (Fin.rev i) + 1 + rho2 r (Fin.rev i)) j)).det =
      dbl (PowerSeries.mk (mR2 r lam)) := by
    rw [MR2_eq_det, AlgHom.map_det]
    rfl
  rw [hM] at hdet
  have hv : (∏ i, (1 - X ^ shifted 2 lam i : PowerSeries ℤ)) = infProd fun k => wf k ^ hit lam k := by
    have h : ∀ i ∈ (univ : Finset (Fin r)), (1 - X ^ shifted 2 lam i : PowerSeries ℤ) =
        wf (shifted 2 lam i / 2) := fun i _ => by
      have := shifted_two_even lam i
      rw [wf]; congr 2; omega
    rw [Finset.prod_congr rfl h]
    exact prod_eq_infProd univ (fun i => shifted 2 lam i / 2) (fun i _ => by
      have := shifted_two_even lam i; have := shifted_two_pos lam i; omega) unip_wf
  have hB : (infProd fun k => wf k ^ hit lam k) *
      (infProd fun k => wf k ^ (Ccount r k + Dm (shifted 2 lam) k + Dp (shifted 2 lam) k)) =
      infProd fun k => wf k ^ rbSum r lam k := by
    rw [← infProd_mul (unip_wf.pow _) (unip_wf.pow _)]
    exact infProd_congr fun k _ => by rw [← pow_add, rbSum]; congr 1; ring
  have ht := congrArg (· ^ r) tot_eq_ramond
  simp only [mul_pow, ← pow_mul] at ht
  have h2 : dbl (2 : PowerSeries ℤ) = 2 := map_ofNat _ 2
  rw [hv, map_mul, mul_pow, h2] at hdet
  simp only [Nat.sub_zero] at hdet
  have hz : zeroCount lam =
    ∑ i, (Finset.univ.filter fun j : Fin r => shifted 2 lam i = 2 * (j.val + 1)).card := rfl
  rw [← hz] at hdet
  rw [← hB]
  change dbl (PowerSeries.mk (mR2 r lam)) * (2 ^ zeroCount lam *
    infProd fun m => uf 0 m ^ raSum r lam m) = _ at hdet
  linear_combination infProd wf ^ (2 * r) * hdet + (2 ^ r * X ^ E *
    (infProd fun k => wf k ^ hit lam k) *
    (infProd fun k => wf k ^ (Ccount r k + Dm (shifted 2 lam) k + Dp (shifted 2 lam) k))) * ht

end

end OpenSuperstringRowOddColumnGap
