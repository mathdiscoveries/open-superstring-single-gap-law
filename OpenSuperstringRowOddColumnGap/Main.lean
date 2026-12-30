/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.RamondLaw
public import OpenSuperstringRowOddColumnGap.Expansion
public import OpenSuperstringRowOddColumnGap.ModeKernel

/-!
# The gap law for the open superstring character family

The main theorems, assembled from the modules of this library. Let `D = 2r + 2` with `r ≥ 1`. In the
Neveu-Schwarz sector the multiplicity series of every dominant weight of `SO(2r+1)` is an infinite
product, and the gap sets are read off from its exponents. In the Ramond sector every multiplicity is
weakly increasing over the massive levels. Two compared theorems are proved elsewhere, `ramond_derivation` in
`ModeKernel` and `ramond_growth_by_derivation` in `HighestWeightSpace`.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

/-- **The product formula for `λ ≠ 0`.** For `r ≥ 1` and every weakly decreasing `λ ≠ 0`, all
exponents `α̃_m` (`m ≥ 1`) and `β̃_k` (`k ≥ 1`) are nonnegative, and
`M(λ; u) = u^E ∏_{m ≥ 1} (1 + u^(2m-1))^(α̃_m) / ∏_{k ≥ 1} (1 - u^(2k))^(β̃_k)` with `E = E(r, λ)`.
Moreover `β̃_1 = d(λ) - 1` and `β̃_2 ≥ 1`. -/
theorem ns_factorization (r : ℕ) (hr : 1 ≤ r) (lam : Fin r → ℕ) (hlam : Antitone lam)
    (hne : lam ≠ 0) :
    (∀ m, 1 ≤ m → 0 ≤ alphaT r lam m) ∧ (∀ k, 1 ≤ k → 0 ≤ betaT r lam k) ∧
    MNS r lam = PowerSeries.X ^ leadExp r lam * nsProduct r lam ∧
    betaT r lam 1 = (numParts lam : ℤ) - 1 ∧ 1 ≤ betaT r lam 2 := by
  refine ⟨fun m _ => ?_, fun k hk => ?_, ?_, betaT_one hr hlam hne, betaT_two hr hlam⟩
  · have := Asum_le hr hlam m
    rw [alphaT_eq]; omega
  · have := Bsum_le hr hlam hk
    rw [betaT_eq]; omega
  · rw [MNS_eq hr hlam, scalarFactor, ite_eq_right hne, mul_one]

/-- **The product formula for the scalar `λ = 0`.** For `r ≥ 1`,
`M(0; u) = (1 - u) ∏_m (1 + u^(2m-1))^(α̃_m) / ∏_k (1 - u^(2k))^(β̃_k)`. Here `α̃_1 = β̃_1 = 0`, so both
products effectively start at `2`. The other exponents are `α̃_m = m - 2` for `2 ≤ m ≤ r` and
`α̃_m = min(2r, m - 1)` for `m ≥ r + 1`; `β̃_k = 2⌊k/2⌋ - 1` for `2 ≤ k ≤ r`, `β̃_k = 2⌊k/2⌋` for
`r + 1 ≤ k ≤ 2r - 1` with `k ≥ 2`, and `β̃_k = 2r` for `k ≥ 2r`. They interlace:
`α̃_k ≤ β̃_k ≤ α̃_(k+1)` for all `k ≥ 2`. All of them are nonnegative. -/
theorem ns_scalar_factorization (r : ℕ) (hr : 1 ≤ r) :
    MNS r 0 = (1 - PowerSeries.X) * nsProduct r 0 ∧
    (∀ m, 1 ≤ m → 0 ≤ alphaT r 0 m) ∧ (∀ k, 1 ≤ k → 0 ≤ betaT r 0 k) ∧
    alphaT r 0 1 = 0 ∧ (∀ m : ℕ, 2 ≤ m → m ≤ r → alphaT r 0 m = (m : ℤ) - 2) ∧
    (∀ m : ℕ, r + 1 ≤ m → alphaT r 0 m = min (2 * (r : ℤ)) ((m : ℤ) - 1)) ∧
    betaT r 0 1 = 0 ∧
    (∀ k : ℕ, 2 ≤ k → k ≤ r → betaT r 0 k = 2 * ((k / 2 : ℕ) : ℤ) - 1) ∧
    (∀ k : ℕ, 2 ≤ k → r + 1 ≤ k → k ≤ 2 * r - 1 → betaT r 0 k = 2 * ((k / 2 : ℕ) : ℤ)) ∧
    (∀ k : ℕ, 2 * r ≤ k → betaT r 0 k = 2 * (r : ℤ)) ∧
    ∀ k : ℕ, 2 ≤ k → alphaT r 0 k ≤ betaT r 0 k ∧ betaT r 0 k ≤ alphaT r 0 (k + 1) := by
  refine ⟨?_, fun m _ => ?_, fun k hk => ?_, alphaT_zero_one hr, fun m h1 h2 => alphaT_zero_small h1 h2,
    fun m hm => alphaT_zero_large hr hm, betaT_zero_one hr, fun k h1 h2 => betaT_zero_small h1 h2,
    fun k h1 h2 h3 => betaT_zero_middle h1 h2 h3, fun k hk => betaT_zero_large hr hk,
    fun k hk => interlacing hr hk⟩
  · rw [MNS_zero hr, nsProduct_eq]
  · have := Asum_le hr (antitone_zero' (r := r)) m
    rw [alphaT_eq]; omega
  · have := Bsum_le hr (antitone_zero' (r := r)) hk
    rw [betaT_eq]; omega

/-- **Nonnegativity.** For `r ≥ 1` and `λ` weakly decreasing, `c_D(λ, n) ≥ 0` for every `n ≥ 2`, and
for every `n ≥ 0` if `λ ≠ 0`. In particular every multiplicity at a massive level `N ≥ 1` is
nonnegative. -/
theorem ns_nonneg (r : ℕ) (hr : 1 ≤ r) (lam : Fin r → ℕ) (hlam : Antitone lam) :
    (∀ n, 2 ≤ n → 0 ≤ cNS r lam n) ∧ (lam ≠ 0 → ∀ n, 0 ≤ cNS r lam n) ∧
    ∀ N, 1 ≤ N → 0 ≤ mNS r lam N := by
  have h : ∀ n, 2 ≤ n → 0 ≤ cNS r lam n := fun n hn => by
    by_cases h0 : lam = 0
    · rw [h0]; exact cNS_zero_nonneg hr hn
    · exact nonneg_c hr hlam h0 n
  exact ⟨h, fun h0 => nonneg_c hr hlam h0, fun N hN => h _ (by omega)⟩

/-- **The massless level.** Let `r ≥ 1` and let `λ` be weakly decreasing. At level `N = 0` the
multiplicity is `-1` for the scalar, `1` for the vector `(1)`, and `0` for every other weight. If only
the massive levels `N ≥ 1` are counted, the vector first occurs at level `2` and has no gap, while the
first level and the gap set of every other weight are unchanged. -/
theorem ns_massless_level (r : ℕ) (hr : 1 ≤ r) (lam : Fin r → ℕ) (hlam : Antitone lam) :
    mNS r lam 0 = (if lam = 0 then -1 else if lam = row r 1 then 1 else 0) ∧
    (lam = row r 1 → IsFirstLevel 1 (mNS r lam) 2 ∧ gapSet 1 (mNS r lam) = ∅) ∧
    (lam ≠ row r 1 → (∀ N0, IsFirstLevel 1 (mNS r lam) N0 ↔ IsFirstLevel 0 (mNS r lam) N0) ∧
      gapSet 1 (mNS r lam) = gapSet 0 (mNS r lam)) := by
  exact ⟨level_zero hr hlam, fun h => by rw [h]; exact vector_massive hr, massive_same hr hlam⟩

/-- **Classification of the Neveu-Schwarz gap sets, case by case.** Let `r ≥ 1`.

* Every weakly decreasing `λ` is `0`, a rectangle `(k^h)` with `k ≥ 1` and `1 ≤ h ≤ r`, or has at
  least two distinct nonzero parts.
* The scalar first occurs at level `1` if `r = 1`, at level `2` if `r = 2` and at level `3` if
  `r ≥ 3`. Its gap set is empty for `r = 2` and `r = 4` and is `{1}` for every other `r`.
* The row `(k)`, `k ≥ 1`, has gap set `{1}` if `r ≥ 2`. If `r = 1`, the gap set is `{1}` for `k = 1`
  and empty for `k ≥ 2`.
* The column `(1^h)`, `2 ≤ h ≤ r`, has gap set `{1}` if `h` is odd and no gap if `h` is even.
* The rectangle `(k^h)` with `k ≥ 2` and `2 ≤ h ≤ r` has no gap.
* A weakly decreasing `λ` with at least two distinct nonzero parts has no gap. -/
theorem ns_gap_classification (r : ℕ) (hr : 1 ≤ r) :
    (∀ lam : Fin r → ℕ, Antitone lam →
      lam = 0 ∨ (∃ k h, 1 ≤ k ∧ 1 ≤ h ∧ h ≤ r ∧ lam = rect r k h) ∨ 2 ≤ numParts lam) ∧
    IsFirstLevel 0 (mNS r 0) (min r 3) ∧
    gapSet 0 (mNS r 0) = (if r = 2 ∨ r = 4 then ∅ else {1}) ∧
    (2 ≤ r → ∀ k, 1 ≤ k → gapSet 0 (mNS r (row r k)) = {1}) ∧
    (r = 1 → gapSet 0 (mNS r (row r 1)) = {1} ∧
      ∀ k, 2 ≤ k → gapSet 0 (mNS r (row r k)) = ∅) ∧
    (∀ h, 2 ≤ h → h ≤ r → (Odd h → gapSet 0 (mNS r (col r h)) = {1}) ∧
      (Even h → gapSet 0 (mNS r (col r h)) = ∅)) ∧
    (∀ k h, 2 ≤ k → 2 ≤ h → h ≤ r → gapSet 0 (mNS r (rect r k h)) = ∅) ∧
    ∀ lam : Fin r → ℕ, Antitone lam → 2 ≤ numParts lam → gapSet 0 (mNS r lam) = ∅ := by
  refine ⟨fun lam hlam => trichotomy hlam, (scalar_gap hr).1, (scalar_gap hr).2,
    fun h2 k hk => gap_row hr hk fun h => by omega, ?_, fun h h2 hhr => ⟨fun ho => ?_, fun he => ?_⟩,
    fun k h hk hh hhr => gap_rect hk hh hhr, fun lam hlam h => gap_two_parts hr hlam h⟩
  · rintro rfl
    exact ⟨gap_row le_rfl le_rfl fun _ => rfl, fun k hk => gap_row_one hk⟩
  · obtain ⟨e, he⟩ := ho
    exact (gap_odd_col_full (by omega) hhr he).2.2.2
  · exact gap_even_col h2 hhr he

/-- **Growth in the Neveu-Schwarz sector.** Let `r ≥ 1` and let `λ` be weakly decreasing. If `λ` has
at least two distinct nonzero parts, its multiplicity is weakly increasing in the level `N ≥ 0`. If
`λ ≠ 0`, the multiplicity at level `N + 2` is at least that at level `N`, for every `N ≥ 0`. -/
theorem ns_growth (r : ℕ) (hr : 1 ≤ r) (lam : Fin r → ℕ) (hlam : Antitone lam) :
    (2 ≤ numParts lam → ∀ N, mNS r lam N ≤ mNS r lam (N + 1)) ∧
    (lam ≠ 0 → ∀ N, mNS r lam N ≤ mNS r lam (N + 2)) := by
  exact ⟨fun h N => growth_one hr hlam h N, fun h0 N => growth_two hr hlam h0 N⟩

/-- **The scalar.** For `r ≥ 1`: `c_D(0, 0) = 1`, `c_D(0, 1) = -1` and `c_D(0, n) ≥ 0` for `n ≥ 2`.
The multiplicities at the levels `1, 2, 3, 4` are `1, 0, 2, 1` for `r = 1`, `0, 1, 1, 1` for `r = 2`,
`0, 0, 2, 0` for `r = 3`, `0, 0, 1, 1` for `r = 4` and `0, 0, 1, 0` for every `r ≥ 5`. At every level
`N ≥ 5` the multiplicity is at least `1`. -/
theorem ns_scalar_levels (r : ℕ) (hr : 1 ≤ r) :
    cNS r 0 0 = 1 ∧ cNS r 0 1 = -1 ∧ (∀ n, 2 ≤ n → 0 ≤ cNS r 0 n) ∧
    (r = 1 → mNS r 0 1 = 1 ∧ mNS r 0 2 = 0 ∧ mNS r 0 3 = 2 ∧ mNS r 0 4 = 1) ∧
    (r = 2 → mNS r 0 1 = 0 ∧ mNS r 0 2 = 1 ∧ mNS r 0 3 = 1 ∧ mNS r 0 4 = 1) ∧
    (r = 3 → mNS r 0 1 = 0 ∧ mNS r 0 2 = 0 ∧ mNS r 0 3 = 2 ∧ mNS r 0 4 = 0) ∧
    (r = 4 → mNS r 0 1 = 0 ∧ mNS r 0 2 = 0 ∧ mNS r 0 3 = 1 ∧ mNS r 0 4 = 1) ∧
    (5 ≤ r → mNS r 0 1 = 0 ∧ mNS r 0 2 = 0 ∧ mNS r 0 3 = 1 ∧ mNS r 0 4 = 0) ∧
    ∀ N, 5 ≤ N → 1 ≤ mNS r 0 N := by
  refine ⟨cNS_zero_zero hr, cNS_zero_one hr, fun n hn => cNS_zero_nonneg hr hn, ?_, ?_, ?_, ?_,
    fun h => levels_five h, fun N hN => scalar_tail hr hN⟩
  · rintro rfl; exact levels_one
  · rintro rfl; exact levels_two
  · rintro rfl; exact levels_three
  · rintro rfl; exact levels_four

/-- **The Ramond sector.** Let `r ≥ 1` and let `λ` be weakly decreasing. At every massive level
`N ≥ 1` the multiplicity of the highest weight `λ + (1/2, ..., 1/2)` is a natural number, and it is
weakly increasing in `N ≥ 1`. The weight occurs at some massive level; for the basic spinor, `λ = 0`,
the first one is `N = 2`. The gap set is empty. -/
theorem ramond_law (r : ℕ) (hr : 1 ≤ r) (lam : Fin r → ℕ) (hlam : Antitone lam) :
    (∀ N, 1 ≤ N → ∃ n : ℕ, mR r lam N = n) ∧
    (∃ N0, IsFirstLevel 1 (mR r lam) N0) ∧
    (lam = 0 → IsFirstLevel 1 (mR r lam) 2) ∧
    (∀ N, 1 ≤ N → mR r lam N ≤ mR r lam (N + 1)) ∧
    gapSet 1 (mR r lam) = ∅ := by
  refine ⟨fun N hN => mR_nat hr hlam hN, ?_, ?_, fun N hN => mR_growth hr hlam hN,
    gapSet_growth fun N hN => mR_growth hr hlam hN⟩
  · classical
    have h := mR_occurs hr hlam
    exact ⟨Nat.find h, Nat.find_spec h, fun N hN => Nat.find_min' h hN⟩
  · rintro rfl
    obtain ⟨-, h1, h2, -⟩ := ramond_zero hr
    refine ⟨⟨by norm_num, (mR_pos_iff _ _).2 h2⟩, fun N hN => ?_⟩
    by_contra hc
    have h3 : N = 1 := by have := hN.1; omega
    have h4 := (mR_pos_iff _ _).1 hN.2
    rw [h3, h1] at h4
    exact lt_irrefl _ h4

/-- **The gap law for the open superstring character family.** Let `D = 2r + 2` with `r ≥ 1`, so
that `D = 4, 6, 10` are `r = 1, 2, 4`, and let `λ` be a dominant weight of `SO(2r+1)`, that is, a
weakly decreasing vector of `r` natural numbers.

Neveu-Schwarz sector, levels `N ≥ 0`: the weight `λ` occurs. Its gap set is empty or `{1}`, and it is
`{1}` exactly for the single rows `(k)` with `k ≥ 1` (only `k = 1` if `D = 4`), the odd columns `(1^h)`
with `3 ≤ h ≤ r`, and the scalar `λ = 0` if `D` is neither `6` nor `10`.

Ramond sector, massive levels `N ≥ 1`: the weight `λ + (1/2, ..., 1/2)` occurs, its multiplicity is
weakly increasing in `N`, and its gap set is empty. -/
theorem open_superstring_gap_law (r : ℕ) (hr : 1 ≤ r) (lam : Fin r → ℕ) (hlam : Antitone lam) :
    (∃ N, 0 < mNS r lam N) ∧
    (gapSet 0 (mNS r lam) = ∅ ∨ gapSet 0 (mNS r lam) = {1}) ∧
    (gapSet 0 (mNS r lam) = {1} ↔
      (∃ k, 1 ≤ k ∧ (r = 1 → k = 1) ∧ lam = row r k) ∨
      (∃ h, Odd h ∧ 3 ≤ h ∧ h ≤ r ∧ lam = col r h) ∨
      (lam = 0 ∧ r ≠ 2 ∧ r ≠ 4)) ∧
    (∃ N, 1 ≤ N ∧ 0 < mR r lam N) ∧
    (∀ N, 1 ≤ N → mR r lam N ≤ mR r lam (N + 1)) ∧
    gapSet 1 (mR r lam) = ∅ := by
  obtain ⟨-, -, hscalar, hrow, hrow1, hcol, hrect, hparts⟩ := ns_gap_classification r hr
  have hempty : (∅ : Set ℕ) ≠ {1} := fun h => by
    have : (1 : ℕ) ∈ (∅ : Set ℕ) := by rw [h]; rfl
    exact this.elim
  refine ⟨?_, ?_, ?_, mR_occurs hr hlam, fun N hN => mR_growth hr hlam hN,
    gapSet_growth fun N hN => mR_growth hr hlam hN⟩
  · by_cases h0 : lam = 0
    · refine ⟨5, ?_⟩
      have := scalar_tail hr (le_refl 5)
      rw [h0]; omega
    · exact occurs hr hlam h0
  · rcases trichotomy hlam with rfl | ⟨k, h, hk, hh, hhr, rfl⟩ | h2
    · rw [hscalar]; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases Nat.lt_or_ge 1 h with h1 | h1
      · rcases Nat.lt_or_ge 1 k with h3 | h3
        · exact Or.inl (hrect k h h3 h1 hhr)
        · obtain rfl : k = 1 := by omega
          rcases Nat.even_or_odd h with h4 | h4
          · exact Or.inl ((hcol h h1 hhr).2 h4)
          · exact Or.inr ((hcol h h1 hhr).1 h4)
      · obtain rfl : h = 1 := by omega
        rcases Nat.lt_or_ge 1 r with h3 | h3
        · exact Or.inr (hrow h3 k hk)
        · rcases Nat.lt_or_ge 1 k with h4 | h4
          · exact Or.inl ((hrow1 (by omega)).2 k h4)
          · obtain rfl : k = 1 := by omega
            exact Or.inr (hrow1 (by omega)).1
    · exact Or.inl (hparts lam hlam h2)
  · constructor
    · intro hg
      rcases trichotomy hlam with rfl | ⟨k, h, hk, hh, hhr, rfl⟩ | h2
      · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
        rw [hscalar] at hg
        split_ifs at hg with h1
        · exact absurd hg hempty
        · exact not_or.1 h1
      · rcases Nat.lt_or_ge 1 h with h1 | h1
        · rcases Nat.lt_or_ge 1 k with h3 | h3
          · rw [hrect k h h3 h1 hhr] at hg; exact absurd hg hempty
          · obtain rfl : k = 1 := by omega
            rcases Nat.even_or_odd h with h4 | h4
            · have h5 := (hcol h h1 hhr).2 h4
              rw [col] at h5
              rw [h5] at hg; exact absurd hg hempty
            · obtain ⟨c, hc⟩ := id h4
              exact Or.inr (Or.inl ⟨h, h4, by omega, hhr, rfl⟩)
        · obtain rfl : h = 1 := by omega
          refine Or.inl ⟨k, hk, fun h3 => ?_, rfl⟩
          by_contra h4
          have h5 := (hrow1 h3).2 k (by omega)
          rw [row] at h5
          rw [h5] at hg; exact hempty hg
      · rw [hparts lam hlam h2] at hg; exact absurd hg hempty
    · rintro (⟨k, hk, h1, rfl⟩ | ⟨h, h1, h2, h3, rfl⟩ | ⟨rfl, h1, h2⟩)
      · exact gap_row hr hk h1
      · exact (hcol h (by omega) h3).1 h1
      · rw [hscalar, ite_eq_right (not_or.2 ⟨h1, h2⟩)]

/-- **The critical dimension `D = 10`, `r = 4`.** Let `λ` be a dominant weight of `SO(9)`. In the
Neveu-Schwarz sector its gap set is empty or `{1}`, and it is `{1}` exactly if `λ` is a single row `(k)`
with `k ≥ 1` or the 3-form `(1, 1, 1)`. The 3-form first occurs at level `1`, is absent at level `2` and
occurs at every level `N ≥ 3`. The scalar first occurs at level `3`, has multiplicity `1` at the levels
`3` and `4`, and has no gap. In the Ramond sector the multiplicity of `λ + (1/2, 1/2, 1/2, 1/2)` is
weakly increasing over the massive levels `N ≥ 1`, and its gap set is empty. -/
theorem critical_dimension_law (lam : Fin 4 → ℕ) (hlam : Antitone lam) :
    (gapSet 0 (mNS 4 lam) = ∅ ∨ gapSet 0 (mNS 4 lam) = {1}) ∧
    (gapSet 0 (mNS 4 lam) = {1} ↔ (∃ k, 1 ≤ k ∧ lam = row 4 k) ∨ lam = col 4 3) ∧
    (IsFirstLevel 0 (mNS 4 (col 4 3)) 1 ∧ mNS 4 (col 4 3) 2 = 0 ∧
      ∀ N, 3 ≤ N → 0 < mNS 4 (col 4 3) N) ∧
    (IsFirstLevel 0 (mNS 4 0) 3 ∧ mNS 4 0 3 = 1 ∧ mNS 4 0 4 = 1 ∧ gapSet 0 (mNS 4 0) = ∅) ∧
    (∀ N, 1 ≤ N → mR 4 lam N ≤ mR 4 lam (N + 1)) ∧
    gapSet 1 (mR 4 lam) = ∅ := by
  obtain ⟨-, h1, h2, -, h3, h4⟩ := open_superstring_gap_law 4 (by norm_num) lam hlam
  obtain ⟨-, l4⟩ := scalar_gap (r := 4) (by norm_num)
  obtain ⟨e1, e2, e3, -⟩ := gap_odd_col_full (r := 4) (h := 3) (e := 1) le_rfl (by norm_num) rfl
  refine ⟨h1, h2.trans ⟨?_, ?_⟩, ⟨e1, e2, e3⟩,
    ⟨(scalar_gap (by norm_num)).1, levels_four.2.2.1, levels_four.2.2.2, ?_⟩, h3, h4⟩
  · rintro (⟨k, hk, -, rfl⟩ | ⟨h, ⟨c, hc⟩, h5, h6, rfl⟩ | ⟨-, -, h5⟩)
    · exact Or.inl ⟨k, hk, rfl⟩
    · obtain rfl : h = 3 := by omega
      exact Or.inr rfl
    · exact absurd rfl h5
  · rintro (⟨k, hk, rfl⟩ | rfl)
    · exact Or.inl ⟨k, hk, fun h => absurd h (by norm_num), rfl⟩
    · exact Or.inr (Or.inl ⟨3, by decide, le_rfl, by norm_num, rfl⟩)
  · rw [l4, ite_eq_left (Or.inr rfl)]

/-- **The multiplicities are the coefficients of the expansion in irreducible characters.** By Weyl's
character formula the irreducible character of `Spin(2r+1)` with highest weight `μ / 2` is
`weylNum r μ / weylDen r`.

* The numerator for the weight `0` is the denominator (Weyl's denominator formula).
* For weakly decreasing vectors `μ` and `ν` of nonnegative integers, the coefficient of `exp(ν / 2)` in
  `weylNum r μ` is `1` if `μ = ν` and `0` otherwise, so an expansion determines its coefficients.
* For every `n`, the coefficient of `u^n` in the Neveu-Schwarz series times the denominator is the
  finite sum of `cNS r λ n` times the numerator for `λ`, over weakly decreasing `λ`.
* For every `N`, the coefficient of `q^N` in twice the Ramond series times the denominator is the finite
  sum of `mR2 r λ N` times the numerator for `λ + (1/2, ..., 1/2)`, over weakly decreasing `λ`.

In the last two items `S` contains every weakly decreasing `λ` with a nonzero coefficient. -/
theorem character_expansion (r : ℕ) :
    weylNum r 0 = weylDen r ∧
    (∀ μ ν : Fin r → ℤ, Antitone μ → Antitone ν → 0 ≤ μ → 0 ≤ ν →
      (weylNum r μ).coeff ν = if μ = ν then 1 else 0) ∧
    (∀ n, ∃ S : Finset (Fin r → ℕ), (∀ lam ∈ S, Antitone lam) ∧
      (∀ lam, Antitone lam → lam ∉ S → cNS r lam n = 0) ∧
      PowerSeries.coeff n (ZNS r) * weylDen r =
        ∑ lam ∈ S, cNS r lam n • weylNum r (fun i => 2 * (lam i : ℤ))) ∧
    ∀ N, ∃ S : Finset (Fin r → ℕ), (∀ lam ∈ S, Antitone lam) ∧
      (∀ lam, Antitone lam → lam ∉ S → mR2 r lam N = 0) ∧
      PowerSeries.coeff N (ZR2 r) * weylDen r =
        ∑ lam ∈ S, mR2 r lam N • weylNum r (fun i => 2 * (lam i : ℤ) + 1) := by
  exact ⟨weylNum_zero r, fun μ ν hμ hν h0 h1 => weylNum_coeff hμ hν h0 h1, fun n => expansion_NS r n,
    fun N => expansion_R r N⟩

/-- **The infinite products are limits of their partial products.** For `K ≥ n`, the coefficient of
degree `n` of the product over `1 ≤ m ≤ K` is that of the infinite product. This holds for the
Neveu-Schwarz series, for twice the Ramond series, and for the two products in `nsProduct`. -/
theorem partial_products_stable (r : ℕ) (lam : Fin r → ℕ) (n K : ℕ) (hK : n ≤ K) :
    PowerSeries.coeff n (∏ m ∈ Finset.Icc 1 K, nsFactor r m) = PowerSeries.coeff n (ZNS r) ∧
    PowerSeries.coeff n (PowerSeries.C (spinor r) * ∏ m ∈ Finset.Icc 1 K, rFactor r m) =
      PowerSeries.coeff n (ZR2 r) ∧
    PowerSeries.coeff n (∏ m ∈ Finset.Icc 1 K,
        (1 + PowerSeries.X ^ (2 * m - 1) : PowerSeries ℤ) ^ (alphaT r lam m).toNat) =
      PowerSeries.coeff n
        (infProd fun m => (1 + PowerSeries.X ^ (2 * m - 1) : PowerSeries ℤ) ^
          (alphaT r lam m).toNat) ∧
    PowerSeries.coeff n (∏ k ∈ Finset.Icc 1 K,
        (1 - PowerSeries.X ^ (2 * k) : PowerSeries ℤ) ^ (betaT r lam k).toNat) =
      PowerSeries.coeff n
        (infProd fun k => (1 - PowerSeries.X ^ (2 * k) : PowerSeries ℤ) ^
          (betaT r lam k).toNat) := by
  have hu : Unip fun m => (1 + PowerSeries.X ^ (2 * m - 1) : PowerSeries ℤ) := unip_uf (o := 1) le_rfl
  have hw : Unip fun m => (1 - PowerSeries.X ^ (2 * m) : PowerSeries ℤ) := unip_wf
  refine ⟨(unip_nsFactor r).coeff_prod hK, ?_, (hu.pow _).coeff_prod hK, (hw.pow _).coeff_prod hK⟩
  rw [ZR2, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, (unip_rFactor r).coeff_prod hK]

end OpenSuperstringRowOddColumnGap
