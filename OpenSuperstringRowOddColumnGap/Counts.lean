/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.DetProduct

/-!
# Counting the factors

The finite products of the determinant formula are rewritten as infinite products over the size of a
factor. The exponents are the counting functions `N_a(M)`, `C(r, k)`, `D_-` and `D_+` of the written
proof. Both sectors are treated at once: `o = 1` for the odd numbers of the Neveu-Schwarz sector,
`o = 0` for the even numbers of the Ramond sector with `q = X ^ 2`.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

noncomputable section

variable {r : ℕ}

/-- The numerator factors `1 + X^(2m - o)`. -/
def uf (o m : ℕ) : PowerSeries ℤ := 1 + X ^ (2 * m - o)

/-- The denominator factors `1 - X^(2k)`. -/
def wf (k : ℕ) : PowerSeries ℤ := 1 - X ^ (2 * k)

theorem unip_uf {o : ℕ} (ho : o ≤ 1) : Unip (uf o) := fun m hm => by
  simpa [uf] using pow_dvd_pow (X : PowerSeries ℤ) (show m ≤ 2 * m - o by omega)

theorem unip_wf : Unip wf := fun m hm => by
  simpa [wf] using pow_dvd_pow (X : PowerSeries ℤ) (show m ≤ 2 * m by omega)

/-- The number of pairs `i < j` with `a j - a i = 2k`. -/
def Dm (a : Fin r → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2 ∧ a p.2 = a p.1 + 2 * k).card

/-- The number of pairs `i < j` with `a i + a j = 2k`. -/
def Dp (a : Fin r → ℕ) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2 ∧ a p.1 + a p.2 = 2 * k).card

theorem card_fin_filter (r : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin r => P j.val).card = ((range r).filter P).card := by
  rw [Finset.card_filter, Finset.card_filter,
    Fin.sum_univ_eq_sum_range (fun i => if P i then 1 else 0) r]

theorem card_fin_eq (r c : ℕ) : (Finset.univ.filter fun j : Fin r => j.val + 1 = c).card =
    if 1 ≤ c ∧ c ≤ r then 1 else 0 := by
  rw [card_fin_filter r fun j => j + 1 = c]
  split_ifs with h
  · rw [show (range r).filter (fun j => j + 1 = c) = {c - 1} by
      ext j; simp only [mem_filter, mem_range, mem_singleton]; omega, card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j hj
    have := mem_range.1 hj
    omega

theorem Ncount_eq (r L M : ℕ) : Ncount r L M =
    if L + M ≤ 2 * r then 2 else if L ≤ M + 2 * r ∧ M ≤ L + 2 * r then 1 else 0 := by
  have : |(L : ℤ) - (M : ℤ)| ≤ 2 * (r : ℤ) ↔ L ≤ M + 2 * r ∧ M ≤ L + 2 * r := by
    rw [abs_le]; omega
  simp only [Ncount, this]

/-- The count behind the definition of `N_a(M)`. -/
theorem Ncount_count {o a m : ℕ} (ho : o ≤ 1) (ha : 1 ≤ a) (hp : a % 2 = o) (hm : 1 ≤ m) :
    (if (a + o) / 2 = m then 1 else 0) +
      ((Finset.univ.filter fun j : Fin r => ¬ a = 2 * (j.val + 1)).filter fun j =>
        (((a - 2 * (j.val + 1)) + (2 * (j.val + 1) - a)) + o) / 2 = m).card +
      (Finset.univ.filter fun j : Fin r => (a + 2 * (j.val + 1) + o) / 2 = m).card =
      Ncount r a (2 * m - o) := by
  have h1 : (Finset.univ.filter fun j : Fin r => (a + 2 * (j.val + 1) + o) / 2 = m) =
      Finset.univ.filter fun j : Fin r => j.val + 1 = m - (a + o) / 2 := by
    ext j; simp only [mem_filter, mem_univ, true_and]; omega
  have h2 : ((Finset.univ.filter fun j : Fin r => ¬ a = 2 * (j.val + 1)).filter fun j =>
        (((a - 2 * (j.val + 1)) + (2 * (j.val + 1) - a)) + o) / 2 = m).card =
      (Finset.univ.filter fun j : Fin r => j.val + 1 = (a - (2 * m - o)) / 2).card +
        (Finset.univ.filter fun j : Fin r => j.val + 1 = (a + (2 * m - o)) / 2).card := by
    rw [Finset.filter_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> omega
  rw [h1, h2, card_fin_eq, card_fin_eq, card_fin_eq, Ncount_eq]
  split_ifs <;> omega

theorem one_add_eq_infProd {o a : ℕ} (ho : o ≤ 1) (ha : 1 ≤ a) (hp : a % 2 = o) :
    (1 + X ^ a : PowerSeries ℤ) = infProd fun m => uf o m ^ (if (a + o) / 2 = m then 1 else 0) := by
  have := prod_eq_infProd ({()} : Finset Unit) (fun _ => (a + o) / 2) (fun _ _ => by omega)
    (unip_uf ho)
  rw [Finset.prod_singleton] at this
  rw [show (1 + X ^ a : PowerSeries ℤ) = uf o ((a + o) / 2) by rw [uf]; congr 2; omega, this]
  refine infProd_congr fun m _ => ?_
  congr 1
  rw [Finset.card_filter, Finset.sum_singleton]

theorem cross_row {o a : ℕ} (ho : o ≤ 1) (ha : 1 ≤ a) (hp : a % 2 = o) :
    (1 + X ^ a) * ∏ j : Fin r, ((1 + X ^ ((a - 2 * (j.val + 1)) + (2 * (j.val + 1) - a))) *
      (1 + X ^ (a + 2 * (j.val + 1)))) =
    2 ^ (Finset.univ.filter fun j : Fin r => a = 2 * (j.val + 1)).card *
      infProd fun m => uf o m ^ Ncount r a (2 * m - o) := by
  have hu := unip_uf ho
  have h1 : ∏ j : Fin r, (1 + X ^ (a + 2 * (j.val + 1)) : PowerSeries ℤ) = infProd fun m =>
      uf o m ^ (Finset.univ.filter fun j : Fin r => (a + 2 * (j.val + 1) + o) / 2 = m).card := by
    rw [← prod_eq_infProd _ _ (fun j _ => by omega) hu]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [uf]; congr 2; omega
  have h2 : ∏ j : Fin r, (1 + X ^ ((a - 2 * (j.val + 1)) + (2 * (j.val + 1) - a)) : PowerSeries ℤ) =
      2 ^ (Finset.univ.filter fun j : Fin r => a = 2 * (j.val + 1)).card * infProd fun m =>
      uf o m ^ ((Finset.univ.filter fun j : Fin r => ¬ a = 2 * (j.val + 1)).filter fun j =>
        (((a - 2 * (j.val + 1)) + (2 * (j.val + 1) - a)) + o) / 2 = m).card := by
    rw [← prod_eq_infProd _ _ (fun j hj => by have := (mem_filter.1 hj).2; omega) hu,
      ← Finset.prod_filter_mul_prod_filter_not univ fun j : Fin r => a = 2 * (j.val + 1)]
    congr 1
    · rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun j hj => ?_
      have := (mem_filter.1 hj).2
      rw [show (a - 2 * (j.val + 1)) + (2 * (j.val + 1) - a) = 0 by omega, pow_zero]
      norm_num
    · refine Finset.prod_congr rfl fun j hj => ?_
      have := (mem_filter.1 hj).2
      rw [uf]; congr 2; omega
  rw [Finset.prod_mul_distrib, h1, h2, one_add_eq_infProd ho ha hp]
  have h3 : ∀ x y z w : PowerSeries ℤ, x * (y * z * w) = y * (x * z * w) := fun x y z w => by ring
  rw [h3, ← infProd_mul (hu.pow _) (hu.pow _), ← infProd_mul ((hu.pow _).mul (hu.pow _)) (hu.pow _)]
  congr 1
  refine infProd_congr fun m hm => ?_
  rw [← pow_add, ← pow_add, Ncount_count ho ha hp hm]

/-- The product of the factors `1 + X^n` of the determinant formula. -/
theorem crossProd_eq {o : ℕ} (ho : o ≤ 1) {a : Fin r → ℕ} (ha : ∀ i, 1 ≤ a i)
    (hp : ∀ i, a i % 2 = o) : crossProd a =
    2 ^ (∑ i, (Finset.univ.filter fun j : Fin r => a i = 2 * (j.val + 1)).card) *
      infProd fun m => uf o m ^ ∑ i, Ncount r (a i) (2 * m - o) := by
  rw [crossProd, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun i _ => cross_row ho (ha i) (hp i), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← infProd_prod _ fun i _ => (unip_uf ho).pow _]
  congr 1
  exact infProd_congr fun m _ => Finset.prod_pow_eq_pow_sum _ _ _

theorem prod_pairs (F : Fin r → Fin r → PowerSeries ℤ) :
    ∏ i, ∏ j ∈ Ioi i, F i j =
      ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2), F p.1 p.2 := by
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext j; simp

theorem pairProd_eq {o : ℕ} {a : Fin r → ℕ} (hm : StrictMono a) (ha : ∀ i, 1 ≤ a i)
    (hp : ∀ i, a i % 2 = o) : pairProd a = infProd fun k => wf k ^ (Dm a k + Dp a k) := by
  rw [pairProd, prod_pairs, Finset.prod_mul_distrib]
  have h1 : ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
      (1 - X ^ (a p.2 - a p.1) : PowerSeries ℤ) = infProd fun k => wf k ^ Dm a k := by
    have h : ∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        1 ≤ (a p.2 - a p.1) / 2 := fun p hp' => by
      have := hm (mem_filter.1 hp').2
      have := hp p.1; have := hp p.2; omega
    calc _ = ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
          wf ((a p.2 - a p.1) / 2) := Finset.prod_congr rfl fun p hp' => by
            have := hp p.1; have := hp p.2
            rw [wf]; congr 2; omega
      _ = _ := by
        rw [prod_eq_infProd _ _ h unip_wf]
        refine infProd_congr fun k hk => ?_
        rw [Dm, Finset.filter_filter]
        congr 2
        ext p
        simp only [mem_filter, mem_univ, true_and]
        refine and_congr_right fun hlt => ?_
        have := hm hlt; have := hp p.1; have := hp p.2; omega
  have h2 : ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
      (1 - X ^ (a p.1 + a p.2) : PowerSeries ℤ) = infProd fun k => wf k ^ Dp a k := by
    have h : ∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
        1 ≤ (a p.1 + a p.2) / 2 := fun p hp' => by
      have := ha p.1; have := ha p.2; omega
    calc _ = ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
          wf ((a p.1 + a p.2) / 2) := Finset.prod_congr rfl fun p hp' => by
            have := hp p.1; have := hp p.2
            rw [wf]; congr 2; omega
      _ = _ := by
        rw [prod_eq_infProd _ _ h unip_wf]
        refine infProd_congr fun k hk => ?_
        rw [Dp, Finset.filter_filter]
        congr 2
        ext p
        simp only [mem_filter, mem_univ, true_and]
        refine and_congr_right fun hlt => ?_
        have := hp p.1; have := hp p.2; omega
  rw [h1, h2, ← infProd_mul (unip_wf.pow _) (unip_wf.pow _)]
  exact infProd_congr fun k _ => (pow_add _ _ _).symm

theorem card_pairs (P : ℕ → ℕ → Prop) [∀ i, DecidablePred (P i)] (c : ℕ → ℕ)
    (h : ∀ i j, i < r → j < r → (P i j ↔ j + 1 = c i)) :
    (Finset.univ.filter fun p : Fin r × Fin r => P p.1.val p.2.val).card =
      ((range r).filter fun i => 1 ≤ c i ∧ c i ≤ r).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type, ← card_fin_filter r fun i => 1 ≤ c i ∧ c i ≤ r,
    Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← card_fin_eq r (c i), Finset.card_filter]
  exact Finset.sum_congr rfl fun j _ => by simp only [h i j i.2 j.2]

theorem Dm_col (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Dm (fun j : Fin r => 2 * (j.val + 1)) k = r - k := by
  have := card_pairs (r := r) (fun i j => i < j ∧ 2 * (j + 1) = 2 * (i + 1) + 2 * k)
    (fun i => i + k + 1) fun i j _ _ => by omega
  rw [Dm]
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · rw [show (range r).filter (fun i => 1 ≤ i + k + 1 ∧ i + k + 1 ≤ r) = range (r - k) by
      ext i; simp only [mem_filter, mem_range]; omega, card_range]

theorem Dp_col (r k : ℕ) :
    Dp (fun j : Fin r => 2 * (j.val + 1)) k = (k - 1) / 2 - (k - r - 1) := by
  have := card_pairs (r := r) (fun i j => i < j ∧ 2 * (i + 1) + 2 * (j + 1) = 2 * k)
    (fun i => if 2 * (i + 1) < k then k - i - 1 else 0) fun i j _ _ => by
      constructor
      · rintro ⟨h1, h2⟩
        rw [ite_eq_left (by omega)]; omega
      · intro h
        split_ifs at h <;> omega
  rw [Dp]
  refine Eq.trans ?_ (this.trans ?_)
  · rfl
  · rw [show (range r).filter (fun i => 1 ≤ (if 2 * (i + 1) < k then k - i - 1 else 0) ∧
        (if 2 * (i + 1) < k then k - i - 1 else 0) ≤ r) = Ico (k - r - 1) ((k - 1) / 2) by
      ext i; simp only [mem_filter, mem_range, mem_Ico]; split_ifs <;> omega, Nat.card_Ico]

/-- The count behind the definition of `C(r, k)`. -/
theorem Ccount_count (r : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    2 * (Finset.univ.filter fun j : Fin r => j.val + 1 = k).card +
      (Dm (fun j : Fin r => 2 * (j.val + 1)) k + Dp (fun j : Fin r => 2 * (j.val + 1)) k) =
      if r = 0 then 0 else Ccount r k := by
  rw [Dm_col r hk, Dp_col, card_fin_eq, Ccount]
  split_ifs <;> omega

/-- The part of the determinant formula that depends on `r` only. -/
theorem column_eq (hr : 1 ≤ r) : (∏ j : Fin r, (1 - X ^ (2 * (j.val + 1)) : PowerSeries ℤ) ^ 2) *
    pairProd (fun j : Fin r => 2 * (j.val + 1)) = infProd fun k => wf k ^ Ccount r k := by
  rw [pairProd_eq (o := 0) (fun i j hij => by have := Fin.lt_def.1 hij; show 2 * (i.val + 1) < 2 * (j.val + 1); omega)
    (fun i => by omega) (fun i => by omega), Finset.prod_pow]
  have h1 : ∏ j : Fin r, (1 - X ^ (2 * (j.val + 1)) : PowerSeries ℤ) =
      infProd fun k => wf k ^ (Finset.univ.filter fun j : Fin r => j.val + 1 = k).card :=
    prod_eq_infProd univ (fun j : Fin r => j.val + 1) (fun _ _ => by omega) unip_wf
  rw [h1, ← infProd_const_pow (unip_wf.pow _), ← infProd_mul ((unip_wf.pow _).pow _) (unip_wf.pow _)]
  refine infProd_congr fun k hk => ?_
  have := Ccount_count r hk
  rw [ite_eq_right (by omega)] at this
  rw [← this, ← pow_mul, ← pow_add, mul_comm 2]

/-- The determinant in terms of infinite products. -/
theorem det_infProd (hr : 1 ≤ r) {o : ℕ} (ho : o ≤ 1) {a : Fin r → ℕ} (hm : StrictMono a)
    (ha : ∀ i, 1 ≤ a i) (hp : ∀ i, a i % 2 = o)
    {f : Fin r → Fin r → PowerSeries ℤ} {t : PowerSeries ℤ} {E : ℕ}
    (hf : ∀ i j, f i j * ((1 + X ^ a i) * ((X ^ a i + X ^ (2 * (j.val + 1))) *
      (1 + X ^ a i * X ^ (2 * (j.val + 1))))) =
        t * (X ^ a i * (1 - X ^ a i) * (1 - X ^ (2 * (j.val + 1))) ^ 2))
    (hE : ∑ i, ∑ j : Fin r, max (a i) (2 * (j.val + 1)) =
      ∑ j : Fin r, 2 * (j.val + 1) + ∑ i, ∑ j ∈ Ioi i, (a j + 2 * (j.val + 1)) + E) :
    (Matrix.of f).det *
      (2 ^ (∑ i, (Finset.univ.filter fun j : Fin r => a i = 2 * (j.val + 1)).card) *
        infProd fun m => uf o m ^ ∑ i, Ncount r (a i) (2 * m - o)) =
      t ^ r * X ^ E * (∏ i, (1 - X ^ a i)) *
        infProd fun k => wf k ^ (Ccount r k + Dm a k + Dp a k) := by
  rw [← crossProd_eq ho ha hp, det_product hm hf hE, column_eq hr, pairProd_eq hm ha hp,
    ← infProd_mul (unip_wf.pow _) (unip_wf.pow _)]
  congr 1
  exact infProd_congr fun k _ => by rw [← pow_add, add_assoc]

end

end OpenSuperstringRowOddColumnGap
