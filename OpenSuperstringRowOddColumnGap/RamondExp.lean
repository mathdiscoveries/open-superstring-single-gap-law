/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.RamondDet
public import OpenSuperstringRowOddColumnGap.NSGaps

/-!
# The exponents of the Ramond product

Bounds and special values of the exponents of `1 + q^m` and `1 / (1 - q^m)` in the product formula of the
Ramond sector for `r ≥ 1` and weakly decreasing `λ`, and closed forms of the exponents for `λ = 0`.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

noncomputable section

variable {r : ℕ}

/-! ## Exponents for a nonzero weight -/

theorem hit_eq_one {lam : Fin r → ℕ} (hr : 1 ≤ r) :
    hit lam 1 = if lam (Fin.rev ⟨0, hr⟩) = 0 then 1 else 0 := by
  rw [hit]
  split_ifs with h
  · refine Finset.card_eq_one.2 ⟨⟨0, hr⟩, ?_⟩
    ext i
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨-, h1⟩
      rw [shifted] at h1
      exact Fin.ext (by simp only; omega)
    · rintro rfl
      refine ⟨mem_univ _, ?_⟩
      rw [shifted, h]; simp
  · refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ h1 => h ?_)
    rw [shifted] at h1
    rw [← show i = ⟨0, hr⟩ from Fin.ext (by simp only; omega)]
    omega

theorem rbSum_one (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) :
    rbSum r lam 1 + numParts lam = 2 * r + 1 := by
  have h1 := parts_count hr 2 hlam
  have h2 := Dp_one (shifted_strictMono 2 hlam) (shifted_two_pos lam)
  have h3 : Ccount r 1 = r + 1 := by rw [Ccount, ite_eq_left hr]; omega
  rw [rbSum, h2, h3, hit_eq_one hr]
  omega

theorem rbSum_le (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) {m : ℕ} (hm : 2 ≤ m) :
    rbSum r lam m ≤ 2 * r := by
  have := total_lt hr (shifted_strictMono 2 hlam) (shifted_two_pos lam) (shifted_two_even lam) hm
  have := hit_le_one hlam m
  rw [rbSum]; omega

theorem raSum_one (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h0 : lam ≠ 0) :
    raSum r lam 1 + 1 ≤ 2 * r := by
  have hi : (⟨r - 1, by omega⟩ : Fin r) ∈ univ := mem_univ _
  have h1 := Finset.add_sum_erase univ (fun i => Ncount r (shifted 2 lam i) (2 * 1)) hi
  have h2 := Finset.sum_le_card_nsmul (univ.erase (⟨r - 1, by omega⟩ : Fin r))
    (fun i => Ncount r (shifted 2 lam i) (2 * 1)) 2
    fun i _ => by rw [Ncount_eq]; split_ifs <;> omega
  rw [Finset.card_erase_of_mem hi, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 := lam_top_pos hr hlam h0
  have h4 : Ncount r (shifted 2 lam ⟨r - 1, by omega⟩) (2 * 1) ≤ 1 := by
    have h5 : Fin.rev (⟨r - 1, by omega⟩ : Fin r) = ⟨0, hr⟩ := Fin.ext (by
      rw [Fin.val_rev]; simp only; omega)
    rw [Ncount_eq, shifted, h5]
    simp only
    split_ifs <;> omega
  rw [raSum, ← h1]
  omega

/-- Needed for rectangles: there `1 / (1 - q)` has the exponent zero, and growth comes from the factors
`1 + q` and `1 / (1 - q²)`. -/
theorem rbSum_two (hr : 1 ≤ r) (k h : ℕ) :
    rbSum r (rect r k h) 2 + 1 ≤ 2 * r := by
  have hlam := rect_antitone r k h
  have hm := shifted_strictMono 2 hlam
  have hpos := shifted_two_pos (rect r k h)
  have hev := shifted_two_even (rect r k h)
  have h1 := total_lt hr hm hpos hev (le_refl 2)
  have h2 := hit_le_one hlam 2
  rw [rbSum]
  rcases Nat.eq_zero_or_pos (hit (rect r k h) 2) with h3 | h3
  · omega
  obtain ⟨i, hi⟩ := Finset.card_pos.1 h3
  have hi4 : shifted 2 (rect r k h) i = 4 := by
    have := (mem_filter.1 hi).2; have := hev i; omega
  have hDp : Dp (shifted 2 (rect r k h)) 2 = 0 := by
    rw [Dp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p - ⟨h4, h5⟩
    have := hm h4; have := hpos p.1; have := hev p.1; have := hev p.2; omega
  rcases Nat.lt_or_ge r 2 with hr2 | hr2
  · obtain rfl : r = 1 := by omega
    have h6 := Dm_succ_le le_rfl hm (show 1 ≤ 2 by norm_num)
    have h7 : Ccount 1 2 = 0 := by decide
    omega
  have hC : Ccount r 2 = r := by rw [Ccount, ite_eq_left hr2]; omega
  obtain ⟨j, hij, hj⟩ : ∃ j, i ≠ j ∧ ∀ l, shifted 2 (rect r k h) j ≠
      shifted 2 (rect r k h) l + 2 * 2 := by
    rcases Nat.eq_zero_or_pos i.val with h0 | h0
    · refine ⟨⟨1, hr2⟩, fun h => by have := congrArg Fin.val h; simp only at this; omega,
        fun l => ?_⟩
      have h6 := hm.monotone (show i ≤ l from Fin.le_def.2 (by omega))
      have h7 : rect r k h (Fin.rev i) = 1 := by rw [shifted] at hi4; omega
      have h8 : k = 1 ∧ r - 1 < h := by
        rw [rect, Fin.val_rev] at h7
        split_ifs at h7 with h9
        · exact ⟨h7, by omega⟩
      have h9 : shifted 2 (rect r k h) ⟨1, hr2⟩ = 6 := by
        rw [shifted, rect, Fin.val_rev]
        simp only
        rw [ite_eq_left (by omega)]; omega
      omega
    · refine ⟨⟨i.val - 1, by omega⟩, fun h => by have := congrArg Fin.val h; simp only at this; omega,
        fun l => ?_⟩
      have h6 := hm (show (⟨i.val - 1, by omega⟩ : Fin r) < i from Fin.lt_def.2 (by simp only; omega))
      have := hpos l; omega
  have h8 := Dm_add_card hm (k := 2) {i, j} fun x hx l => by
    rcases mem_insert.1 hx with rfl | hx
    · have := hpos l; omega
    · rw [mem_singleton.1 hx]; exact hj l
  rw [Finset.card_pair hij] at h8
  omega

theorem zeroCount_eq (lam : Fin r → ℕ) :
    zeroCount lam = (Finset.univ.filter fun i : Fin r => shifted 2 lam i ≤ 2 * r).card := by
  rw [zeroCount, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := card_fin_eq r (shifted 2 lam i / 2)
  have h1 := shifted_two_even lam i
  have h2 := shifted_two_pos lam i
  rw [show (Finset.univ.filter fun j : Fin r => shifted 2 lam i = 2 * (j.val + 1)) =
    Finset.univ.filter fun j : Fin r => j.val + 1 = shifted 2 lam i / 2 by
      ext j; simp only [mem_filter, mem_univ, true_and]; omega, h]
  split_ifs <;> omega

theorem zeroCount_lt (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h0 : lam ≠ 0) :
    zeroCount lam + 1 ≤ r := by
  rw [zeroCount_eq]
  have h1 : (Finset.univ.filter fun i : Fin r => shifted 2 lam i ≤ 2 * r) ⊆
      univ.erase ⟨r - 1, by omega⟩ := fun i hi => by
    refine mem_erase.2 ⟨?_, mem_univ _⟩
    rintro rfl
    have h2 := (mem_filter.1 hi).2
    have h3 := lam_top_pos hr hlam h0
    have h5 : Fin.rev (⟨r - 1, by omega⟩ : Fin r) = ⟨0, hr⟩ := Fin.ext (by
      rw [Fin.val_rev]; simp only; omega)
    rw [shifted, h5] at h2
    simp only at h2
    omega
  have := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin] at this
  omega

/-- The numerator exponents. -/
def rA (r : ℕ) (lam : Fin r → ℕ) (m : ℕ) : ℕ := 2 * r - raSum r lam m

/-- The denominator exponents. -/
def rB (r : ℕ) (lam : Fin r → ℕ) (m : ℕ) : ℕ := 2 * r - rbSum r lam m

/-! ## The weight zero -/

theorem raSum_zero (r : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    raSum r 0 m = (r - m) + (r - (m - 1 - r)) := by
  have h2 : raSum r 0 m =
      ((range r).filter fun i => i + 1 + m ≤ r).card +
        ((range r).filter fun i => m ≤ i + 1 + r).card := by
    rw [raSum, ← card_fin_filter r fun i => i + 1 + m ≤ r,
      ← card_fin_filter r fun i => m ≤ i + 1 + r, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := i.2
    rw [Ncount_eq, shifted, Pi.zero_apply]
    split_ifs <;> omega
  have h3 : (range r).filter (fun i => i + 1 + m ≤ r) = range (r - m) := by
    ext i; simp only [mem_filter, mem_range]; omega
  have h4 : (range r).filter (fun i => m ≤ i + 1 + r) = Ico (m - 1 - r) r := by
    ext i; simp only [mem_filter, mem_range, mem_Ico]; omega
  rw [h2, h3, h4, card_range, Nat.card_Ico]

theorem shifted_zero (r : ℕ) : shifted 2 (0 : Fin r → ℕ) = fun j : Fin r => 2 * (j.val + 1) := by
  funext j
  rw [shifted, Pi.zero_apply]; ring

theorem rbSum_zero (r : ℕ) {m : ℕ} (hm : 1 ≤ m) : rbSum r 0 m =
    Ccount r m + (r - m) + ((m - 1) / 2 - (m - r - 1)) + if m ≤ r then 1 else 0 := by
  have h : hit (0 : Fin r → ℕ) m = if m ≤ r then 1 else 0 := by
    rw [hit, shifted_zero]
    have := card_fin_eq r m
    simp only [hm, true_and] at this
    rw [← this]
    congr 1
    ext j
    simp only [mem_filter, mem_univ, true_and]; omega
  rw [rbSum, h, shifted_zero, Dm_col r hm, Dp_col]

/-- The numerator exponents for the weight zero, after one factor `1 + q` has been taken out. -/
def zA (r m : ℕ) : ℕ := if m = 1 then 0 else rA r 0 m

/-- The denominator exponents for the weight zero, after one factor `1 / (1 - q²)` has been taken
out. -/
def zB (r m : ℕ) : ℕ := if m = 2 then rB r 0 2 - 1 else rB r 0 m

theorem rA_zero (r : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    rA r 0 m = if m ≤ r then m else min (2 * r) (m - 1) := by
  rw [rA, raSum_zero r hm]
  split_ifs <;> omega

theorem rB_zero (r : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    rB r 0 m = if m ≤ r then m - 1 - m % 2 else min (2 * r) (m - m % 2) := by
  rw [rB, rbSum_zero r (by omega), Ccount]
  split_ifs <;> omega

theorem rB_zero_one (hr : 1 ≤ r) : rB r 0 1 = 0 := by
  rw [rB, rbSum_zero r le_rfl, Ccount]
  split_ifs
  omega

theorem z_one (hr : 1 ≤ r) : zA r 1 + zB r 1 = 0 := by
  rw [zA, zB, ite_eq_left rfl, ite_eq_right (by norm_num), rB_zero_one hr]

theorem z_mono (hr : 1 ≤ r) (m : ℕ) (hm : 1 ≤ m) :
    zA r m + zB r m ≤ zA r (m + 1) + zB r (m + 1) := by
  obtain rfl | rfl | h : m = 1 ∨ m = 2 ∨ 3 ≤ m := by omega
  · rw [z_one hr]; exact Nat.zero_le _
  · rw [zA, zA, zB, zB, ite_eq_right (by norm_num), ite_eq_left rfl, ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), rA_zero r (by norm_num), rA_zero r (by norm_num),
      rB_zero r (by norm_num), rB_zero r (by norm_num)]
    split_ifs <;> omega
  · rw [zA, zA, zB, zB, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), rA_zero r (by omega), rA_zero r (by omega),
      rB_zero r (by omega), rB_zero r (by omega)]
    split_ifs <;> omega

theorem z_two (hr : 1 ≤ r) : 1 ≤ zA r 2 := by
  rw [zA, ite_eq_right (by norm_num), rA, raSum_zero r (by norm_num)]; omega

theorem zeroCount_zero (r : ℕ) : zeroCount (0 : Fin r → ℕ) = r := by
  rw [zeroCount_eq, shifted_zero, Finset.filter_true_of_mem fun i _ => by simp only; omega,
    Finset.card_univ, Fintype.card_fin]

end

end OpenSuperstringRowOddColumnGap
