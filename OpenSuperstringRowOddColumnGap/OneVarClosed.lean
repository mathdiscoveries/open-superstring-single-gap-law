/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.OneVar
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Closed form of the coefficients of the one-variable factor

The recurrences of `F1_relations` are solved in both sectors, and the constant is found by summing
over all powers of `x`, which replaces the evaluation at `x = 1` on the annulus.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

theorem one_add_X_pow_ne_zero (n : ℕ) : (1 + X ^ n : PowerSeries ℤ) ≠ 0 := fun h => by
  have := congrArg constantCoeff h
  rcases n with _ | n <;> simp at this

/-- Equation (3) of the written proof for positive indices. -/
theorem ns_closed (k : ℕ) :
    ev (k + 1 : ℕ) (F1 1 2) * ((1 + X ^ (2 * k + 1)) * (1 + X ^ (2 * k + 3))) =
      X ^ (2 * k + 1) * (1 + X) ^ 2 * ev 0 (F1 1 2) := by
  obtain ⟨p, hp⟩ := F1_relations (b := 1) (s := 2) (by norm_num) (by norm_num)
  have hrec : ∀ j : ℕ, (1 + X ^ (2 * j + 3)) * ev (j + 1 : ℕ) (F1 1 2) =
      (X ^ 2 + X ^ (2 * j + 1)) * ev j (F1 1 2) := fun j => by
    linear_combination X ^ (2 * j + 1) * (hp j).1 - (hp j).2
  induction k with
  | zero =>
    have := hrec 0
    simp only [Nat.cast_zero, mul_zero, zero_add] at this ⊢
    linear_combination (1 + X) * this
  | succ k ih =>
    have := hrec (k + 1)
    linear_combination (1 + X ^ (2 * k + 3)) * this + X ^ 2 * ih

theorem ns_partial_sum (K : ℕ) :
    (1 - X) * (1 + X ^ (2 * K + 1)) *
        (ev 0 (F1 1 2) + 2 * ∑ k ∈ range K, ev (k + 1 : ℕ) (F1 1 2)) =
      (1 + X) * (1 - X ^ (2 * K + 1)) * ev 0 (F1 1 2) := by
  induction K with
  | zero => simp only [range_zero, sum_empty]; ring
  | succ K ih =>
    refine mul_left_cancel₀ (one_add_X_pow_ne_zero (2 * K + 1)) ?_
    rw [Finset.sum_range_succ]
    linear_combination (1 + X ^ (2 * K + 3)) * ih + 2 * (1 - X) * ns_closed K

/-- The analogue of equation (3) in the Ramond sector, for the sums of two neighbours that the
spinor factor produces. -/
theorem r_closed (j : ℕ) :
    (ev (j + 1 : ℕ) (F1 1 1) + ev j (F1 1 1)) * ((1 + X ^ j) * (1 + X ^ (j + 1))) =
      2 * X ^ j * (1 + X) * (ev (1 : ℕ) (F1 1 1) + ev 0 (F1 1 1)) := by
  obtain ⟨p, hp⟩ := F1_relations (b := 1) (s := 1) le_rfl le_rfl
  have hrec : ∀ j : ℕ, (1 + X ^ (j + 2)) * (ev (j + 1 + 1 : ℕ) (F1 1 1) + ev (j + 1 : ℕ) (F1 1 1)) =
      (X + X ^ (j + 1)) * (ev (j + 1 : ℕ) (F1 1 1) + ev j (F1 1 1)) := fun j => by
    have h1 := hp j
    have h2 := hp (j + 1)
    linear_combination X ^ (j + 1) * (h1.1 + h2.1) - h1.2 - h2.2
  induction j with
  | zero => simp; ring
  | succ j ih => linear_combination (1 + X ^ (j + 1)) * hrec j + X * ih

theorem r_partial_sum (J : ℕ) :
    (1 - X) * (1 + X ^ J) * ∑ j ∈ range J, (ev (j + 1 : ℕ) (F1 1 1) + ev j (F1 1 1)) =
      (1 + X) * (1 - X ^ J) * (ev (1 : ℕ) (F1 1 1) + ev 0 (F1 1 1)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    refine mul_left_cancel₀ (one_add_X_pow_ne_zero J) ?_
    rw [Finset.sum_range_succ]
    linear_combination (1 + X ^ (J + 1)) * ih + (1 - X) * r_closed J

/-- The sum of all coefficients of a Laurent polynomial, that is, its value at `x = 1`. -/
noncomputable def eps : A1 →+* ℤ :=
  (AddMonoidAlgebra.lift ℤ ℤ ℤ (1 : Multiplicative ℤ →* ℤ)).toRingHom

theorem eps_mo (a c : ℤ) : eps (mo a c) = c := by
  rw [eps, mo]
  exact (AddMonoidAlgebra.lift_single _ _ _).trans (by simp)

theorem eps_eq_sum (p : A1) (s : Finset ℤ) (hs : p.coeff.support ⊆ s) :
    eps p = ∑ t ∈ s, p.coeff t := by
  have : eps p = p.coeff.sum fun _ c => c := by
    simp [eps, AddMonoidAlgebra.lift_apply]
  rw [this, Finsupp.sum]
  exact Finset.sum_subset hs fun t _ ht => by simpa using ht

/-- The value at `x = 1`, coefficient by coefficient. -/
noncomputable def tot : PowerSeries A1 →+* PowerSeries ℤ := PowerSeries.map eps

/-- The value at `x = 1` is the limit of the symmetric partial sums. -/
theorem exists_tail (g : PowerSeries A1) (n : ℕ) : ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K →
    (X : PowerSeries ℤ) ^ n ∣ tot g - ∑ t ∈ Icc (-(K : ℤ)) K, ev t g := by
  classical
  let U : Finset ℤ := (range n).biUnion fun i => (coeff i g).coeff.support
  refine ⟨U.sup Int.natAbs, fun K hK => dvd_of_coeff_eq fun i hi => ?_⟩
  rw [tot, PowerSeries.coeff_map, map_sum]
  simp only [coeff_ev]
  refine eps_eq_sum _ _ fun t ht => ?_
  have h1 : t ∈ U := Finset.mem_biUnion.2 ⟨i, mem_range.2 hi, ht⟩
  have h2 : t.natAbs ≤ K := (Finset.le_sup (f := Int.natAbs) h1).trans hK
  rw [Finset.mem_Icc]; omega

theorem sum_Icc_symm (f : ℤ → PowerSeries ℤ) (hf : ∀ t, f (-t) = f t) (K : ℕ) :
    ∑ t ∈ Icc (-(K : ℤ)) K, f t = f 0 + 2 * ∑ k ∈ range K, f (k + 1 : ℕ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have : Icc (-((K + 1 : ℕ) : ℤ)) (K + 1 : ℕ) =
        insert (-((K + 1 : ℕ) : ℤ)) (insert ((K + 1 : ℕ) : ℤ) (Icc (-(K : ℤ)) K)) := by
      ext t; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [this, Finset.sum_insert, Finset.sum_insert, ih, hf, Finset.sum_range_succ]
    · ring
    · simp
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

/-- The coefficients of high powers of `x` start in high degree. -/
theorem exists_ev_small (g : PowerSeries A1) (n : ℕ) : ∃ K0 : ℕ, ∀ K : ℕ, K0 ≤ K →
    (X : PowerSeries ℤ) ^ n ∣ ev K g := by
  classical
  let U : Finset ℤ := (range n).biUnion fun i => (coeff i g).coeff.support
  refine ⟨U.sup Int.natAbs + 1, fun K hK => PowerSeries.X_pow_dvd_iff.2 fun i hi => ?_⟩
  rw [coeff_ev]
  by_contra ht
  have h1 : (K : ℤ) ∈ U := Finset.mem_biUnion.2 ⟨i, mem_range.2 hi, Finsupp.mem_support_iff.2 ht⟩
  have h2 := Finset.le_sup (f := Int.natAbs) h1
  simp only [Int.natAbs_natCast] at h2
  omega

/-- The substitution `x ↦ x⁻¹`. -/
noncomputable def rev : PowerSeries A1 →+* PowerSeries A1 :=
  PowerSeries.map (AddMonoidAlgebra.mapDomainRingHom ℤ (negAddMonoidHom : ℤ →+ ℤ))

theorem ev_rev (t : ℤ) (g : PowerSeries A1) : ev t (rev g) = ev (-t) g := by
  ext n
  rw [coeff_ev, coeff_ev, rev, PowerSeries.coeff_map]
  have := Finsupp.mapDomain_apply_of_injective (f := fun a : ℤ => -a) neg_injective
    (coeff n g).coeff (-t)
  simp only [neg_neg] at this
  exact this

theorem rev_lf (a c : ℤ) (n : ℕ) : rev (lf a c n) = lf (-a) c n := by
  have h : AddMonoidAlgebra.mapDomainRingHom ℤ (negAddMonoidHom : ℤ →+ ℤ) (mo a c) = mo (-a) c :=
    AddMonoidAlgebra.mapDomain_single
  rw [rev, lf, map_add, map_one, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, h, lf]

theorem rev_infProd_hf {b s : ℕ} (hs : 1 ≤ s) (a : ℤ) :
    rev (infProd (hf b s a)) = infProd (hf b s (-a)) := by
  rw [rev, map_infProd]
  refine infProd_congr fun m hm => ?_
  have h1 : 1 ≤ s * m := Nat.mul_pos hs hm
  rw [hf, map_mul, map_inv1 _ (constantCoeff_lf _ _ h1)]
  · change rev _ * inv1 (rev _) = _
    rw [rev_lf, rev_lf, hf]
  · change constantCoeff (rev _) = 1
    rw [rev_lf, constantCoeff_lf _ _ h1]

theorem ev_neg_F1 {b s : ℕ} (hs : 1 ≤ s) (t : ℤ) : ev (-t) (F1 b s) = ev t (F1 b s) := by
  rw [← ev_rev, F1, map_mul, rev_infProd_hf hs, rev_infProd_hf hs, neg_neg, mul_comm]

/-- The constant in the Neveu-Schwarz sector. -/
theorem ns_const : (1 + X) * ev 0 (F1 1 2) = (1 - X) * tot (F1 1 2) := by
  refine eq_of_forall_dvd fun n => ?_
  obtain ⟨K0, hK⟩ := exists_tail (F1 1 2) (n + 1)
  have h1 := hK (K0 + n) (by omega)
  rw [sum_Icc_symm (fun t => ev t (F1 1 2)) (ev_neg_F1 (by norm_num))] at h1
  have h2 := ns_partial_sum (K0 + n)
  have h3 : (X : PowerSeries ℤ) ^ (n + 1) ∣ X ^ (2 * (K0 + n) + 1) := pow_dvd_pow _ (by omega)
  obtain ⟨c, hc⟩ := h1
  obtain ⟨d, hd⟩ := h3
  set S := ev 0 (F1 1 2) + 2 * ∑ k ∈ range (K0 + n), ev (k + 1 : ℕ) (F1 1 2)
  refine ⟨-(1 - X) * c + (1 + X) * d * ev 0 (F1 1 2) + (1 - X) * d * S, ?_⟩
  linear_combination -(1 - X) * hc - h2 + ((1 + X) * ev 0 (F1 1 2) + (1 - X) * S) * hd

/-- The constant in the Ramond sector. -/
theorem r_const : (1 + X) * (ev (1 : ℕ) (F1 1 1) + ev 0 (F1 1 1)) = (1 - X) * tot (F1 1 1) := by
  refine eq_of_forall_dvd fun n => ?_
  obtain ⟨K0, hK⟩ := exists_tail (F1 1 1) (n + 1)
  obtain ⟨K1, hK1⟩ := exists_ev_small (F1 1 1) (n + 1)
  have h1 := hK (K0 + K1 + n + 1) (by omega)
  rw [sum_Icc_symm (fun t => ev t (F1 1 1)) (ev_neg_F1 le_rfl)] at h1
  have h2 := r_partial_sum (K0 + K1 + n + 1)
  have h3 : (X : PowerSeries ℤ) ^ (n + 1) ∣ X ^ (K0 + K1 + n + 1) := pow_dvd_pow _ (by omega)
  have h4 := hK1 (K0 + K1 + n + 1) (by omega)
  have h5 : ∀ J : ℕ, ∑ j ∈ range J, (ev (j + 1 : ℕ) (F1 1 1) + ev j (F1 1 1)) =
      ev 0 (F1 1 1) + 2 * ∑ k ∈ range J, ev (k + 1 : ℕ) (F1 1 1) - ev J (F1 1 1) := fun J => by
    induction J with
    | zero => simp
    | succ J ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  rw [h5] at h2
  generalize K0 + K1 + n + 1 = J at *
  obtain ⟨c, hc⟩ := h1
  obtain ⟨d, hd⟩ := h3
  obtain ⟨a, ha⟩ := h4
  set S := ev 0 (F1 1 1) + 2 * ∑ k ∈ range J, ev (k + 1 : ℕ) (F1 1 1)
  set G := ev (1 : ℕ) (F1 1 1) + ev 0 (F1 1 1)
  refine ⟨-(1 - X) * c - (1 - X) * a + (1 + X) * d * G + (1 - X) * d * (S - ev J (F1 1 1)), ?_⟩
  linear_combination -(1 - X) * hc - h2 - (1 - X) * ha +
    ((1 + X) * G + (1 - X) * (S - ev J (F1 1 1))) * hd

/-- The value of `F` at `x = 1`. -/
theorem tot_F1 {b s : ℕ} (hb : 1 ≤ b) (hs : 1 ≤ s) : tot (F1 b s) =
    infProd fun m => (1 + X ^ (b + s * (m - 1))) ^ 2 * inv1 (1 - X ^ (s * m)) ^ 2 := by
  have h1 : ∀ (a c : ℤ) (n : ℕ), tot (lf a c n) = 1 + PowerSeries.C c * X ^ n := fun a c n => by
    rw [tot, lf, map_add, map_one, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, eps_mo]
  have h2 : ∀ a, tot (infProd (hf b s a)) =
      infProd fun m => (1 + X ^ (b + s * (m - 1))) * inv1 (1 - X ^ (s * m)) := fun a => by
    rw [tot, map_infProd]
    refine infProd_congr fun m hm => ?_
    have h3 : 1 ≤ s * m := Nat.mul_pos hs hm
    have h4 : constantCoeff (tot (lf a (-1) (s * m))) = 1 := by
      rw [h1]; simp [(show s * m ≠ 0 by omega)]
    change tot (hf b s a m) = _
    rw [hf, map_mul, map_inv1 tot (constantCoeff_lf _ _ h3) h4, h1, h1]
    simp [sub_eq_add_neg]
  have hu : Unip fun m => (1 + X ^ (b + s * (m - 1)) : PowerSeries ℤ) * inv1 (1 - X ^ (s * m)) := by
    have := (unip_hf hb hs 1).map eps
    intro m hm
    have h := this m hm
    have h3 : 1 ≤ s * m := Nat.mul_pos hs hm
    have h4 : constantCoeff (tot (lf 1 (-1) (s * m))) = 1 := by
      rw [h1]; simp [(show s * m ≠ 0 by omega)]
    change _ ∣ tot (hf b s 1 m) - 1 at h
    rw [hf, map_mul, map_inv1 tot (constantCoeff_lf _ _ h3) h4, h1, h1] at h
    simpa [sub_eq_add_neg] using h
  rw [F1, map_mul, h2, h2, ← infProd_mul hu hu]
  exact infProd_congr fun m _ => by ring

/-- Equation (3) with the constant evaluated, at the indices `k ≥ 0`. -/
theorem ns_values : ev 0 (F1 1 2) * (1 + X) = (1 - X) * tot (F1 1 2) ∧
    ∀ k : ℕ, ev (k + 1 : ℕ) (F1 1 2) * ((1 + X ^ (2 * k + 1)) * (1 + X ^ (2 * k + 3))) =
      X ^ (2 * k + 1) * (1 - X ^ 2) * tot (F1 1 2) :=
  ⟨by linear_combination ns_const, fun k => by
    linear_combination ns_closed k + X ^ (2 * k + 1) * (1 + X) * ns_const⟩

/-- The analogue in the Ramond sector, at the indices `j ≥ 0`. -/
theorem r_values (j : ℕ) :
    (ev (j + 1 : ℕ) (F1 1 1) + ev j (F1 1 1)) * ((1 + X ^ j) * (1 + X ^ (j + 1))) =
      2 * X ^ j * (1 - X) * tot (F1 1 1) := by
  linear_combination r_closed j + 2 * X ^ j * r_const

end OpenSuperstringRowOddColumnGap
