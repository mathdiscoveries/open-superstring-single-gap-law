/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.RamondExp

/-!
# The product formula and growth in the Ramond sector

For `r ≥ 1` and a weakly decreasing `λ`, twice the Ramond multiplicity series is a power of two times a
power of `q` times a graded product. For `λ ≠ 0` a factor `1 / (1 - q)` can be taken out. For `λ = 0` the
growth lemma for graded products applies.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

noncomputable section

variable {r : ℕ}

/-! ## The product formula -/

theorem dbl_injective {f g : PowerSeries ℤ} (h : dbl f = dbl g) : f = g := by
  ext n
  rw [← coeff_dbl, h, coeff_dbl]

theorem dbl_gprod (A B : ℕ → ℕ) : dbl (gprod A B) * (infProd fun k => wf k ^ B k) =
    infProd fun m => uf 0 m ^ A m := by
  have h : ∀ m, 1 ≤ m → dbl (block m (A m) (B m)) = uf 0 m ^ A m * inv1 (wf m ^ B m) := by
    intro m hm
    have c1 : constantCoeff (1 - X ^ m : PowerSeries ℤ) = 1 := by simp [(show m ≠ 0 by omega)]
    have c2 : dbl (1 - X ^ m : PowerSeries ℤ) = wf m := by
      rw [map_sub, map_one, map_pow, dbl_X, wf, ← pow_mul]
    have c3 : constantCoeff (wf m) = 1 := by rw [wf]; simp [(show m ≠ 0 by omega)]
    have c4 : dbl (inv1 (1 - X ^ m : PowerSeries ℤ)) = inv1 (wf m) := by
      refine inv1_unique c3 ?_
      rw [← c2, ← map_mul, inv1_mul_self c1, map_one]
    rw [block, map_mul, map_pow, map_pow, c4, inv1_pow c3, map_add, map_one, map_pow, dbl_X, uf,
      ← pow_mul, Nat.sub_zero]
  rw [gprod, dbl_infProd (unip_block A B), infProd_congr h,
    infProd_mul ((unip_uf (by norm_num)).pow _) (unip_wf.pow _).inv, infProd_inv1 (unip_wf.pow _),
    mul_assoc, inv1_mul_self (constantCoeff_infProd _), mul_one]

theorem cancel_infProd {f : ℕ → PowerSeries ℤ} (hf : Unip f) (a b c : ℕ → ℕ)
    (h : ∀ m, 1 ≤ m → a m + b m = c m) :
    (infProd fun m => f m ^ a m) * (infProd fun m => f m ^ b m) = infProd fun m => f m ^ c m := by
  rw [← infProd_mul (hf.pow _) (hf.pow _)]
  exact infProd_congr fun m hm => by rw [← pow_add, h m hm]

theorem even_exponent {lam : Fin r → ℕ} {E : ℕ}
    (hE : ∑ i, ∑ j : Fin r, max (shifted 2 lam i) (2 * (j.val + 1)) =
      ∑ j : Fin r, 2 * (j.val + 1) +
        ∑ i, ∑ j ∈ Ioi i, (shifted 2 lam j + 2 * (j.val + 1)) + E) : E % 2 = 0 := by
  have h1 : 2 ∣ ∑ i, ∑ j : Fin r, max (shifted 2 lam i) (2 * (j.val + 1)) :=
    Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => by
      have := shifted_two_even lam i; omega
  have h2 : 2 ∣ ∑ j : Fin r, 2 * (j.val + 1) := Finset.dvd_sum fun j _ => dvd_mul_right _ _
  have h3 : 2 ∣ ∑ i, ∑ j ∈ Ioi i, (shifted 2 lam j + 2 * (j.val + 1)) :=
    Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => by
      have := shifted_two_even lam j; omega
  omega

/-- The product formula of the Ramond sector for a nonzero weight. -/
theorem ramond_formula (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h0 : lam ≠ 0) :
    ∃ e, PowerSeries.mk (mR2 r lam) =
      2 ^ (r - zeroCount lam) * (X ^ e * gprod (rA r lam) (rB r lam)) := by
  obtain ⟨E, hE⟩ := exponent_exists (shifted 2 lam)
  obtain ⟨e, he⟩ : ∃ e, E = 2 * e := ⟨E / 2, by have := even_exponent hE; omega⟩
  refine ⟨e, dbl_injective ?_⟩
  have h := ramond_det hr hlam hE
  have hz := zeroCount_lt hr hlam h0
  have e1 := cancel_infProd (unip_uf (o := 0) (by norm_num)) (rA r lam) (raSum r lam)
    (fun _ => 2 * r) fun m _ => by have := raSum_le lam m; rw [rA]; omega
  have e2 := cancel_infProd unip_wf (rB r lam) (rbSum r lam) (fun _ => 2 * r) fun m hm => by
    have h1 : rbSum r lam m ≤ 2 * r := by
      rcases Nat.lt_or_ge m 2 with h | h
      · obtain rfl : m = 1 := by omega
        have := rbSum_one hr hlam; have := numParts_pos h0; omega
      · exact rbSum_le hr hlam h
    rw [rB]; omega
  rw [infProd_const_pow (unip_uf (by norm_num))] at e1
  rw [infProd_const_pow unip_wf] at e2
  have e3 := dbl_gprod (rA r lam) (rB r lam)
  have h2 : dbl (2 : PowerSeries ℤ) = 2 := map_ofNat _ 2
  have h3 : (2 : PowerSeries ℤ) ^ r = 2 ^ (r - zeroCount lam) * 2 ^ zeroCount lam := by
    rw [← pow_add]; congr 1; omega
  have hne : (2 : PowerSeries ℤ) ^ zeroCount lam * (infProd fun m => uf 0 m ^ raSum r lam m) *
      (infProd fun m => wf m ^ rB r lam m) * infProd wf ^ (2 * r) ≠ 0 := fun h => by
    have := congrArg constantCoeff h
    simp only [map_mul, map_pow, constantCoeff_infProd, map_zero, map_ofNat, one_pow, mul_one] at this
    exact pow_ne_zero _ two_ne_zero this
  apply mul_right_cancel₀ hne
  rw [map_mul, map_pow, h2, map_mul, map_pow, dbl_X, ← pow_mul, ← he]
  rw [h3] at h
  linear_combination (infProd fun m => wf m ^ rB r lam m) * h +
    (2 ^ (r - zeroCount lam) * 2 ^ zeroCount lam * X ^ E * infProd (uf 0) ^ (2 * r)) * e2 -
    (2 ^ (r - zeroCount lam) * 2 ^ zeroCount lam * X ^ E * infProd wf ^ (2 * r) *
      (infProd fun m => uf 0 m ^ raSum r lam m)) * e3 -
    (2 ^ (r - zeroCount lam) * 2 ^ zeroCount lam * X ^ E * infProd wf ^ (2 * r)) * e1

/-- A numerator factor can be taken out. -/
theorem gprod_split_A (A B : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (h : 1 ≤ A k) :
    gprod A B = (1 + X ^ k) * gprod (Function.update A k (A k - 1)) B := by
  have hg : Unip fun m => (1 + X ^ m : PowerSeries ℤ) := fun m _ => by simp
  have h1 : (1 + X ^ k : PowerSeries ℤ) = infProd fun m => (1 + X ^ m) ^
      (({k} : Finset ℕ).filter fun i => i = m).card := by
    rw [← prod_eq_infProd _ _ (fun i hi => by rw [mem_singleton.1 hi]; exact hk) hg,
      Finset.prod_singleton]
  rw [h1, gprod, gprod, ← infProd_mul (hg.pow _) (unip_block _ _)]
  refine infProd_congr fun m _ => ?_
  rw [Finset.card_filter, Finset.sum_singleton]
  by_cases hm : k = m
  · subst hm
    obtain ⟨b, hb⟩ : ∃ b, A k = b + 1 := ⟨A k - 1, by omega⟩
    rw [ite_eq_left rfl, Function.update_self, hb, Nat.add_sub_cancel, block, block, pow_succ]
    ring
  · rw [ite_eq_right hm, pow_zero, one_mul, Function.update_of_ne (Ne.symm hm)]

/-- Growth from the factors `(1 + q) / (1 - q²) = 1 / (1 - q)`. -/
theorem gprod_step_pair (A B : ℕ → ℕ) (hA : 1 ≤ A 1) (hB : 1 ≤ B 2) (n : ℕ) :
    coeff n (gprod A B) ≤ coeff (n + 1) (gprod A B) := by
  set G := gprod (Function.update A 1 (A 1 - 1)) (Function.update B 2 (B 2 - 1)) with hG
  have h1 : gprod A B = (1 + X ^ 1) * (inv1 (1 - X ^ 2) * G) := by
    rw [gprod_split_A A B le_rfl hA, gprod_split _ B (show 1 ≤ 2 by norm_num) hB]
  have h2 : gprod A B = G + X * gprod A B := by
    have c : constantCoeff (1 - X ^ 2 : PowerSeries ℤ) = 1 := by simp
    rw [h1]
    linear_combination G * inv1_mul_self c
  have h3 := congrArg (coeff (n + 1)) h2
  rw [map_add, PowerSeries.coeff_succ_X_mul] at h3
  have := nn_gprod (Function.update A 1 (A 1 - 1)) (Function.update B 2 (B 2 - 1)) (n + 1)
  rw [← hG] at this
  linarith

theorem ramond_gprod_growth (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h0 : lam ≠ 0)
    (n : ℕ) : coeff n (gprod (rA r lam) (rB r lam)) ≤ coeff (n + 1) (gprod (rA r lam) (rB r lam)) := by
  by_cases h : 2 ≤ numParts lam
  · refine gprod_step _ _ le_rfl ?_ n
    have := rbSum_one hr hlam
    rw [rB]; omega
  · rcases trichotomy hlam with h1 | ⟨k, l, -, -, -, rfl⟩ | h1
    · exact absurd h1 h0
    · refine gprod_step_pair _ _ ?_ ?_ n
      · have := raSum_one hr hlam h0; rw [rA]; omega
      · have := rbSum_two hr k l; rw [rB]; omega
    · exact absurd h1 h

theorem coeff_two_pow_mul (d n : ℕ) (f : PowerSeries ℤ) : coeff n (2 ^ d * f) = 2 ^ d * coeff n f := by
  have : (2 : PowerSeries ℤ) ^ d = PowerSeries.C (2 ^ d) := by
    rw [map_pow]; simp
  rw [this, PowerSeries.coeff_C_mul]

/-- The Ramond statements for a nonzero weight, for twice the multiplicity. -/
theorem ramond_nonzero (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h0 : lam ≠ 0) :
    (∀ N, 0 ≤ mR2 r lam N) ∧ (∃ N, 1 ≤ N ∧ 0 < mR2 r lam N) ∧
      ∀ N, mR2 r lam N ≤ mR2 r lam (N + 1) := by
  obtain ⟨e, he⟩ := ramond_formula hr hlam h0
  have hc : ∀ N, mR2 r lam N = 2 ^ (r - zeroCount lam) *
      if e ≤ N then coeff (N - e) (gprod (rA r lam) (rB r lam)) else 0 := fun N => by
    have : coeff N (PowerSeries.mk (mR2 r lam)) = mR2 r lam N := PowerSeries.coeff_mk _ _
    rw [← this, he, coeff_two_pow_mul, PowerSeries.coeff_X_pow_mul']
  have hp : (0 : ℤ) < 2 ^ (r - zeroCount lam) := by positivity
  have hg : ∀ N, mR2 r lam N ≤ mR2 r lam (N + 1) := fun N => by
    rw [hc, hc]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    split_ifs with h1 h2 h2
    · rw [show N + 1 - e = N - e + 1 by omega]
      exact ramond_gprod_growth hr hlam h0 _
    · omega
    · exact nn_gprod _ _ _
    · exact le_rfl
  refine ⟨fun N => ?_, ⟨e + 1, by omega, ?_⟩, hg⟩
  · rw [hc]
    refine mul_nonneg hp.le ?_
    split_ifs
    · exact nn_gprod _ _ _
    · exact le_rfl
  · refine lt_of_lt_of_le ?_ (hg e)
    rw [hc, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_gprod]
    linarith

/-! ## The weight zero -/

/-- The product formula of the Ramond sector for the weight zero. -/
theorem ramond_zero_formula (hr : 1 ≤ r) :
    PowerSeries.mk (mR2 r 0) = gprod (zA r) (zB r) := by
  apply dbl_injective
  have h := ramond_det hr (lam := 0) antitone_zero' (E := 0) (by
    rw [shifted_zero]; exact exponent_zero)
  have a1 : rA r 0 1 = 1 := by rw [rA, raSum_zero r le_rfl]; omega
  have b2 : 1 ≤ rB r 0 2 := by
    rw [rB, rbSum_zero r (by norm_num), Ccount]; split_ifs <;> omega
  have b1 : rbSum r 0 1 = 2 * r + 1 := by
    rw [rbSum_zero r le_rfl, Ccount]; split_ifs <;> omega
  -- the graded product with all exponents
  have g1 : gprod (rA r 0) (rB r 0) = (1 + X ^ 1) * (inv1 (1 - X ^ 2) * gprod (zA r) (zB r)) := by
    rw [gprod_split_A _ _ le_rfl (by omega), gprod_split _ _ (show 1 ≤ 2 by norm_num) b2]
    congr 3
    · funext m
      by_cases hm : m = 1
      · subst hm; rw [Function.update_self, zA, ite_eq_left rfl, a1]
      · rw [Function.update_of_ne hm, zA, ite_eq_right hm]
    · funext m
      by_cases hm : m = 2
      · subst hm; rw [Function.update_self, zB, ite_eq_left rfl]
      · rw [Function.update_of_ne hm, zB, ite_eq_right hm]
  have g2 : (1 - X) * gprod (rA r 0) (rB r 0) = gprod (zA r) (zB r) := by
    have c : constantCoeff (1 - X ^ 2 : PowerSeries ℤ) = 1 := by simp
    rw [g1]
    linear_combination gprod (zA r) (zB r) * inv1_mul_self c
  rw [← g2]
  have e1 := cancel_infProd (unip_uf (o := 0) (by norm_num)) (rA r 0) (raSum r 0)
    (fun _ => 2 * r) fun m _ => by have := raSum_le (0 : Fin r → ℕ) m; rw [rA]; omega
  have w1 : wf 1 = infProd fun m => wf m ^ (({1} : Finset ℕ).filter fun i => i = m).card := by
    rw [← prod_eq_infProd _ _ (fun i hi => by rw [mem_singleton.1 hi]) unip_wf,
      Finset.prod_singleton]
  have e2 : (infProd fun m => wf m ^ rB r 0 m) * (infProd fun m => wf m ^ rbSum r 0 m) =
      wf 1 * infProd wf ^ (2 * r) := by
    rw [w1, ← infProd_const_pow unip_wf, cancel_infProd unip_wf (rB r 0) (rbSum r 0) _ fun _ _ => rfl,
      cancel_infProd unip_wf _ (fun _ => 2 * r) _ fun _ _ => rfl]
    refine infProd_congr fun m hm => ?_
    congr 1
    rw [Finset.card_filter, Finset.sum_singleton]
    split_ifs with h1
    · subst h1; rw [rB, b1]; omega
    · have := rbSum_le hr (lam := 0) antitone_zero' (show 2 ≤ m by omega)
      rw [rB]; omega
  rw [infProd_const_pow (unip_uf (by norm_num))] at e1
  have e3 := dbl_gprod (rA r 0) (rB r 0)
  have hw : dbl (1 - X : PowerSeries ℤ) = wf 1 := by rw [map_sub, map_one, dbl_X, wf]
  have hne : (2 : PowerSeries ℤ) ^ r * (infProd fun m => uf 0 m ^ raSum r 0 m) *
      (infProd fun m => wf m ^ rB r 0 m) * infProd wf ^ (2 * r) ≠ 0 := fun h => by
    have := congrArg constantCoeff h
    simp only [map_mul, map_pow, constantCoeff_infProd, map_zero, map_ofNat, one_pow, mul_one] at this
    exact pow_ne_zero _ two_ne_zero this
  apply mul_right_cancel₀ hne
  rw [map_mul, hw]
  rw [zeroCount_zero, pow_zero, mul_one] at h
  linear_combination (infProd fun m => wf m ^ rB r 0 m) * h +
    (2 ^ r * infProd (uf 0) ^ (2 * r)) * e2 -
    (2 ^ r * wf 1 * infProd wf ^ (2 * r) * (infProd fun m => uf 0 m ^ raSum r 0 m)) * e3 -
    (2 ^ r * wf 1 * infProd wf ^ (2 * r)) * e1

/-- The Ramond statements for the weight zero, for twice the multiplicity. -/
theorem ramond_zero (hr : 1 ≤ r) :
    (∀ N, 0 ≤ mR2 r 0 N) ∧ mR2 r 0 1 = 0 ∧ 0 < mR2 r 0 2 ∧
      ∀ N, 1 ≤ N → mR2 r 0 N ≤ mR2 r 0 (N + 1) := by
  have hc : ∀ N, mR2 r 0 N = coeff N (gprod (zA r) (zB r)) := fun N => by
    rw [← ramond_zero_formula hr, PowerSeries.coeff_mk]
  have hz := z_one hr
  refine ⟨fun N => ?_, ?_, ?_, fun N hN => ?_⟩
  · rw [hc]; exact nn_gprod _ _ N
  · rw [hc, coeff_gprod _ _ le_rfl, partialBlock, Icc_self, Finset.prod_singleton,
      show zA r 1 = 0 by omega, show zB r 1 = 0 by omega, block_zero, PowerSeries.coeff_one,
      ite_eq_right (by norm_num)]
  · rw [hc]
    have h1 := part_le_gprod (zA r) (zB r) (show 1 ≤ 2 by norm_num)
    have h2 := z_two hr
    omega
  · rw [hc, hc]
    exact coeff_growth hz (z_mono hr) hN

end

end OpenSuperstringRowOddColumnGap
