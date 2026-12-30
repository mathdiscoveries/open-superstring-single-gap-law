/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.Bounds

/-!
# The product formula of the Neveu-Schwarz sector

The determinant formula, the counts and the bounds are put together. The result is the product formula
for the multiplicity series for `r ≥ 1` and every weakly decreasing `λ`, with the correction factor `1 - u`
if `λ = 0`.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

noncomputable section

variable {r : ℕ}

theorem ell_eq_shifted (lam : Fin r → ℕ) : ell r lam = shifted 1 lam := rfl

theorem Dminus_eq (lam : Fin r → ℕ) (k : ℕ) : Dminus r lam k = Dm (ell r lam) k := by
  refine Finset.card_bij' (fun p _ => (Fin.rev p.2, Fin.rev p.1))
    (fun p _ => (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ (fun p _ => by simp) (fun p _ => by simp)
  · intro p hp
    obtain ⟨h1, h2⟩ := (mem_filter.1 hp).2
    exact mem_filter.2 ⟨mem_univ _, Fin.rev_lt_rev.2 h1, by simpa [ell_eq] using h2⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := (mem_filter.1 hp).2
    exact mem_filter.2 ⟨mem_univ _, Fin.rev_lt_rev.2 h1, by simpa [ell_eq] using h2⟩

theorem Dplus_eq (lam : Fin r → ℕ) (k : ℕ) : Dplus r lam k = Dp (ell r lam) k := by
  refine Finset.card_bij' (fun p _ => (Fin.rev p.2, Fin.rev p.1))
    (fun p _ => (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ (fun p _ => by simp) (fun p _ => by simp)
  · intro p hp
    obtain ⟨h1, h2⟩ := (mem_filter.1 hp).2
    exact mem_filter.2 ⟨mem_univ _, Fin.rev_lt_rev.2 h1, by
      have h3 : Lval r lam p.2 + Lval r lam p.1 = 2 * k := by rw [add_comm]; exact h2
      simpa [ell_eq] using h3⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := (mem_filter.1 hp).2
    exact mem_filter.2 ⟨mem_univ _, Fin.rev_lt_rev.2 h1, by
      have h3 : ell r lam p.2 + ell r lam p.1 = 2 * k := by rw [add_comm]; exact h2
      simpa [ell_eq] using h3⟩

theorem sum_Ncount_rev (lam : Fin r → ℕ) (M : ℕ) :
    ∑ i, Ncount r (ell r lam i) M = ∑ i, Ncount r (Lval r lam i) M := by
  simp only [ell_eq]
  exact Equiv.sum_comp Fin.revPerm fun i => Ncount r (Lval r lam i) M

theorem Ncount_le_two (r L M : ℕ) : Ncount r L M ≤ 2 := by
  rw [Ncount_eq]; split_ifs <;> omega

theorem Lval_injective {lam : Fin r → ℕ} (h : Antitone lam) : Function.Injective (Lval r lam) := by
  intro i j hij
  have h1 := (shifted_strictMono 1 h).injective (a₁ := Fin.rev i) (a₂ := Fin.rev j) (by
    rw [← ell_eq_shifted, ell_eq, ell_eq, Fin.rev_rev, Fin.rev_rev, hij])
  exact Fin.rev_injective h1

theorem mem_Lstar {lam : Fin r → ℕ} {L : ℕ} : L ∈ Lstar r lam ↔
    ∃ i : Fin r, (lam = 0 → i.val + 1 < r) ∧ Lval r lam i = L := by
  simp [Lstar]

/-- The sum behind `α̃`: `α̃_m = 2r - Asum r λ m`. -/
def Asum (r : ℕ) (lam : Fin r → ℕ) (m : ℕ) : ℕ :=
  ∑ i, Ncount r (Lval r lam i) (2 * m - 1) + if 2 * m - 1 ∈ Lstar r lam then 1 else 0

/-- The sum behind `β̃`: `β̃_k = 2r - Bsum r λ k`. -/
def Bsum (r : ℕ) (lam : Fin r → ℕ) (k : ℕ) : ℕ :=
  Ccount r k + Dm (ell r lam) k + Dp (ell r lam) k + if k ∈ Lstar r lam then 1 else 0

theorem alphaT_eq (r : ℕ) (lam : Fin r → ℕ) (m : ℕ) : alphaT r lam m = 2 * r - Asum r lam m := by
  rw [alphaT, Asum, Finset.sum_sub_distrib]
  push_cast
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem betaT_eq (r : ℕ) (lam : Fin r → ℕ) (k : ℕ) : betaT r lam k = 2 * r - Bsum r lam k := by
  rw [betaT, Bsum, Dminus_eq, Dplus_eq]
  push_cast
  ring

/-- The inequality `α̃_m ≥ 0` of Lemma 1.1 of the written proof, through `alphaT_eq`. -/
theorem Asum_le (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (m : ℕ) :
    Asum r lam m ≤ 2 * r := by
  rw [Asum]
  have h1 : ∑ i ∈ univ.erase (⟨0, hr⟩ : Fin r), Ncount r (Lval r lam i) (2 * m - 1) ≤ 2 * (r - 1) := by
    refine (Finset.sum_le_card_nsmul _ _ 2 fun i _ => Ncount_le_two _ _ _).trans ?_
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have h2 := Finset.add_sum_erase univ (fun i => Ncount r (Lval r lam i) (2 * m - 1))
    (mem_univ (⟨0, hr⟩ : Fin r))
  rw [← h2]
  have h3 := Ncount_le_two r (Lval r lam ⟨0, hr⟩) (2 * m - 1)
  split_ifs with h
  · have h4 : Ncount r (Lval r lam ⟨0, hr⟩) (2 * m - 1) ≤ 1 := by
      obtain ⟨i, hi, hiL⟩ := mem_Lstar.1 h
      have h5 : 2 * r < Lval r lam ⟨0, hr⟩ + (2 * m - 1) := by
        by_cases h0 : lam = 0
        · have := hi h0
          have h6 : lam i = 0 := congrFun h0 i
          have h7 : lam ⟨0, hr⟩ = 0 := congrFun h0 _
          rw [← hiL, Lval, Lval, h6, h7]; simp only; omega
        · have := lam_top_pos hr hlam h0
          rw [Lval]; simp only; omega
      rw [Ncount_eq]; split_ifs <;> omega
    omega
  · omega

theorem one_mem_Lstar (hr : 1 ≤ r) {lam : Fin r → ℕ} (h0 : lam ≠ 0) :
    1 ∈ Lstar r lam ↔ lam (Fin.rev ⟨0, hr⟩) = 0 := by
  rw [mem_Lstar]
  constructor
  · rintro ⟨i, -, hi⟩
    rw [Lval] at hi
    have h1 : i = Fin.rev ⟨0, hr⟩ := Fin.ext (by rw [Fin.val_rev]; simp only; omega)
    rw [← h1]; omega
  · intro h
    refine ⟨Fin.rev ⟨0, hr⟩, fun h1 => absurd h1 h0, ?_⟩
    rw [Lval, h, Fin.val_rev]; simp only; omega

theorem ell_pos (lam : Fin r → ℕ) (i : Fin r) : 1 ≤ ell r lam i := by rw [ell]; omega

theorem ell_odd (lam : Fin r → ℕ) (i : Fin r) : ell r lam i % 2 = 1 := by rw [ell]; omega

theorem Bsum_one (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h0 : lam ≠ 0) :
    Bsum r lam 1 + numParts lam = 2 * r + 1 := by
  have h1 := parts_count hr 1 hlam
  have h2 := Dp_one (shifted_strictMono 1 hlam) (ell_pos lam)
  have h3 : Ccount r 1 = r + 1 := by rw [Ccount, ite_eq_left hr]; omega
  rw [Bsum, ell_eq_shifted, h2, h3]
  simp only [one_mem_Lstar hr h0]
  omega

theorem Bsum_one_zero (hr : 1 ≤ r) : Bsum r 0 1 = 2 * r := by
  have h1 := parts_count hr 1 (lam := (0 : Fin r → ℕ)) fun _ _ _ => le_rfl
  have h2 := Dp_one (shifted_strictMono 1 (lam := (0 : Fin r → ℕ)) fun _ _ _ => le_rfl) (ell_pos 0)
  have h3 : Ccount r 1 = r + 1 := by rw [Ccount, ite_eq_left hr]; omega
  have h4 : numParts (0 : Fin r → ℕ) = 0 := by
    rw [numParts, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro v hv
    obtain ⟨h5, h6⟩ := mem_erase.1 hv
    obtain ⟨i, -, hi⟩ := mem_image.1 h6
    exact h5 hi.symm
  have h5 : 1 ∉ Lstar r (0 : Fin r → ℕ) := fun h => by
    obtain ⟨i, hi, hL⟩ := mem_Lstar.1 h
    have := hi rfl
    rw [Lval] at hL
    omega
  rw [Bsum, ell_eq_shifted, h2, h3]
  simp only [h5, ite_false]
  simp only [Pi.zero_apply, ite_true] at h1
  omega

/-- The inequality `β̃_k ≥ 0` of Lemma 1.2 of the written proof, through `betaT_eq`; `Bsum_le` adds `k = 1`. -/
theorem Bsum_two_le (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) {k : ℕ} (hk : 2 ≤ k) :
    Bsum r lam k ≤ 2 * r := by
  have := total_lt hr (shifted_strictMono 1 hlam) (ell_pos lam) (ell_odd lam) hk
  rw [Bsum, ell_eq_shifted]
  split_ifs <;> omega

theorem Bsum_le (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) {k : ℕ} (hk : 1 ≤ k) :
    Bsum r lam k ≤ 2 * r := by
  rcases Nat.lt_or_ge k 2 with h | h
  · obtain rfl : k = 1 := by omega
    by_cases h0 : lam = 0
    · rw [h0, Bsum_one_zero hr]
    · have := Bsum_one hr hlam h0
      have := numParts_pos h0
      omega
  · exact Bsum_two_le hr hlam h

theorem tot_eq : tot (F1 1 2) * infProd wf ^ 2 = infProd (uf 1) ^ 2 := by
  have h1 : tot (F1 1 2) = infProd (uf 1) ^ 2 * inv1 (infProd wf) ^ 2 := by
    rw [tot_F1 le_rfl (by norm_num), ← infProd_inv1 unip_wf, ← infProd_const_pow (unip_uf le_rfl),
      ← infProd_const_pow unip_wf.inv, ← infProd_mul ((unip_uf le_rfl).pow _) (unip_wf.inv.pow _)]
    refine infProd_congr fun m hm => ?_
    rw [uf, wf, show 1 + 2 * (m - 1) = 2 * m - 1 by omega]
  rw [h1]
  linear_combination (infProd (uf 1)) ^ 2 * (inv1 (infProd wf) * infProd wf + 1) *
    inv1_mul_self (constantCoeff_infProd wf)

/-- The correction factor: `1 - u` for `λ = 0`, and `1` otherwise. -/
def scalarFactor (lam : Fin r → ℕ) : PowerSeries ℤ := if lam = 0 then 1 - X else 1

theorem star_prod (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) :
    (∏ i, (1 - X ^ ell r lam i : PowerSeries ℤ)) *
      infProd (fun m => uf 1 m ^ (if 2 * m - 1 ∈ Lstar r lam then 1 else 0)) =
    scalarFactor lam * infProd fun k => wf k ^ (if k ∈ Lstar r lam then 1 else 0) := by
  have hodd : ∀ L ∈ Lstar r lam, L % 2 = 1 := fun L hL => by
    obtain ⟨i, -, rfl⟩ := mem_Lstar.1 hL
    rw [Lval]; omega
  have h1 : infProd (fun m => uf 1 m ^ (if 2 * m - 1 ∈ Lstar r lam then 1 else 0)) =
      ∏ L ∈ Lstar r lam, (1 + X ^ L) := by
    have h : ∀ L ∈ Lstar r lam, (1 + X ^ L : PowerSeries ℤ) = uf 1 ((L + 1) / 2) := fun L hL => by
      have := hodd L hL
      rw [uf]; congr 2; omega
    rw [Finset.prod_congr rfl h, prod_eq_infProd _ _ (fun L hL => by have := hodd L hL; omega)
      (unip_uf le_rfl)]
    refine infProd_congr fun m hm => ?_
    congr 1
    split_ifs with h2
    · refine (Finset.card_eq_one.2 ⟨2 * m - 1, ?_⟩).symm
      ext L
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨h3, h4⟩; have := hodd L h3; omega
      · rintro rfl; exact ⟨h2, by omega⟩
    · refine (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun L h3 h4 => h2 ?_)).symm
      have := hodd L h3
      rwa [show 2 * m - 1 = L by omega]
  have h2 : (infProd fun k => wf k ^ (if k ∈ Lstar r lam then 1 else 0)) =
      ∏ L ∈ Lstar r lam, (1 - X ^ L) * (1 + X ^ L) := by
    have h : ∀ L ∈ Lstar r lam, ((1 - X ^ L) * (1 + X ^ L) : PowerSeries ℤ) = wf L := fun L _ => by
      rw [wf]; ring
    rw [Finset.prod_congr rfl h, prod_eq_infProd _ _ (fun L hL => by have := hodd L hL; omega)
      unip_wf]
    refine infProd_congr fun k hk => ?_
    congr 1
    rw [Finset.filter_eq']
    split_ifs <;> simp
  have h3 : (∏ i, (1 - X ^ ell r lam i : PowerSeries ℤ)) =
      scalarFactor lam * ∏ L ∈ Lstar r lam, (1 - X ^ L) := by
    have h4 : (∏ i, (1 - X ^ ell r lam i : PowerSeries ℤ)) = ∏ i, (1 - X ^ Lval r lam i) := by
      simp only [ell_eq]
      exact Equiv.prod_comp Fin.revPerm fun i => (1 - X ^ Lval r lam i : PowerSeries ℤ)
    rw [h4, Lstar, Finset.prod_image fun i _ j _ h => Lval_injective hlam h,
      ← Finset.prod_filter_mul_prod_filter_not univ fun i : Fin r => lam = 0 → i.val + 1 < r,
      mul_comm]
    congr 1
    rw [scalarFactor]
    split_ifs with h0
    · rw [show (Finset.univ.filter fun i : Fin r => ¬ (lam = 0 → i.val + 1 < r)) =
          {Fin.rev ⟨0, hr⟩} by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_singleton, h0, forall_true_left,
          Fin.ext_iff, Fin.val_rev]
        have := i.2; omega, Finset.prod_singleton, Lval, h0, Fin.val_rev]
      simp
    · rw [show (Finset.univ.filter fun i : Fin r => ¬ (lam = 0 → i.val + 1 < r)) = ∅ by
        ext i; simp [h0], Finset.prod_empty]
  rw [h1, h2, h3, Finset.prod_mul_distrib]
  ring

/-- Theorem 1 of the written proof, with the correction factor of the scalar. -/
theorem MNS_eq (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) :
    MNS r lam = X ^ leadExp r lam * scalarFactor lam * nsProduct r lam := by
  have hu := unip_uf (o := 1) le_rfl
  have hdet := det_infProd hr (o := 1) le_rfl (shifted_strictMono 1 hlam) (ell_pos lam) (ell_odd lam)
    (f := fun i j => psi gNS (2 * lam (Fin.rev i) + rho2 r (Fin.rev i)) j) (t := tot (F1 1 2))
    (E := leadExp r lam) (fun i j => by
      have := psi_gNS (lam (Fin.rev i) + i.val) j.val
      have h : (2 * (lam (Fin.rev i) : ℤ) + rho2 r (Fin.rev i)) =
          2 * ((lam (Fin.rev i) + i.val : ℕ) : ℤ) + 1 := by
        rw [rho2, Fin.val_rev]
        have := i.2
        push_cast [Nat.cast_sub (show i.val + 1 ≤ r by omega)]
        ring
      rw [h]; exact this) (exponent_NS r lam)
  rw [← MNS_eq_det] at hdet
  have hz : (∑ i, (Finset.univ.filter fun j : Fin r => shifted 1 lam i = 2 * (j.val + 1)).card) =
      0 := Finset.sum_eq_zero fun i _ => Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2
        fun j _ => by rw [shifted]; omega)
  rw [hz, pow_zero, one_mul] at hdet
  have hs := star_prod hr hlam
  have ht := congrArg (· ^ r) tot_eq
  simp only [mul_pow, ← pow_mul] at ht
  set PA := infProd fun m => uf 1 m ^ (alphaT r lam m).toNat with hPA
  set PB := infProd fun k => wf k ^ (betaT r lam k).toNat with hPB
  set PN := infProd fun m => uf 1 m ^ ∑ i, Ncount r (shifted 1 lam i) (2 * m - 1)
  set PD := infProd fun k => wf k ^ (Ccount r k + Dm (shifted 1 lam) k + Dp (shifted 1 lam) k)
  set US := infProd fun m => uf 1 m ^ (if 2 * m - 1 ∈ Lstar r lam then 1 else 0)
  set WS := infProd fun k => wf k ^ (if k ∈ Lstar r lam then 1 else 0)
  have e1 : PA * PN * US = infProd (uf 1) ^ (2 * r) := by
    rw [← infProd_const_pow hu, ← infProd_mul (hu.pow _) (hu.pow _),
      ← infProd_mul ((hu.pow _).mul (hu.pow _)) (hu.pow _)]
    refine infProd_congr fun m hm => ?_
    rw [← pow_add, ← pow_add]
    congr 1
    have h1 := Asum_le hr hlam m
    have h2 := alphaT_eq r lam m
    have h3 := sum_Ncount_rev lam (2 * m - 1)
    rw [ell_eq_shifted] at h3
    rw [h3]
    rw [Asum] at h1 h2
    omega
  have e2 : PB * PD * WS = infProd wf ^ (2 * r) := by
    rw [← infProd_const_pow unip_wf, ← infProd_mul (unip_wf.pow _) (unip_wf.pow _),
      ← infProd_mul ((unip_wf.pow _).mul (unip_wf.pow _)) (unip_wf.pow _)]
    refine infProd_congr fun k hk => ?_
    rw [← pow_add, ← pow_add]
    congr 1
    have h1 := Bsum_le hr hlam hk
    have h2 := betaT_eq r lam k
    rw [Bsum, ell_eq_shifted] at h1 h2
    omega
  have hns : nsProduct r lam * PB = PA := by
    have : nsProduct r lam = PA * inv1 PB := rfl
    rw [this, mul_assoc, inv1_mul_self (constantCoeff_infProd _), mul_one]
  have hne : PN * US * PB * infProd wf ^ (2 * r) ≠ 0 := fun h => by
    have := congrArg constantCoeff h
    simp only [map_mul, map_pow, PN, US, PB, constantCoeff_infProd, map_zero] at this
    norm_num at this
  apply mul_right_cancel₀ hne
  rw [ell_eq_shifted] at hs
  linear_combination (US * PB * infProd wf ^ (2 * r)) * hdet +
    (tot (F1 1 2) ^ r * X ^ leadExp r lam * PD * PB * infProd wf ^ (2 * r)) * hs +
    (tot (F1 1 2) ^ r * X ^ leadExp r lam * scalarFactor lam * infProd wf ^ (2 * r)) * e2 +
    (X ^ leadExp r lam * scalarFactor lam * infProd wf ^ (2 * r)) * ht -
    (X ^ leadExp r lam * scalarFactor lam * PN * US * infProd wf ^ (2 * r)) * hns -
    (X ^ leadExp r lam * scalarFactor lam * infProd wf ^ (2 * r)) * e1

end

end OpenSuperstringRowOddColumnGap
