/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.Growth

/-!
# Graded products with nonnegative exponents

Lower bounds for the coefficients of `∏_{m ≥ 1} (1 + X^m)^(A m) / (1 - X^m)^(B m)`, and the regrouping of
a product over odd and even sizes into one product over all sizes.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

noncomputable section

/-- The graded product with exponents `A` and `B`. -/
def gprod (A B : ℕ → ℕ) : PowerSeries ℤ := infProd fun m => block m (A m) (B m)

theorem nn_gprod (A B : ℕ → ℕ) : Nn (gprod A B) := Nn.infProd fun _ hm => nn_block hm _ _

theorem one_le_prod_blocks (A B : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ m ∈ s, 1 ≤ m) :
    Nn (∏ m ∈ s, block m (A m) (B m) - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro n; simp
  | insert a s ha ih =>
    have h1 := one_le_block (hs a (mem_insert_self a s)) (A a) (B a)
    have h2 := ih fun m hm => hs m (mem_insert_of_mem hm)
    have h3 := Nn.prod s (f := fun m => block m (A m) (B m))
      fun m hm => nn_block (hs m (mem_insert_of_mem hm)) _ _
    have := (h1.mul h3).add h2
    convert this using 1
    rw [Finset.prod_insert ha]
    ring

/-- Finitely many blocks give a lower bound. -/
theorem prod_le_gprod (A B : ℕ → ℕ) (s : Finset ℕ) (hs : ∀ m ∈ s, 1 ≤ m) :
    Le (∏ m ∈ s, block m (A m) (B m)) (gprod A B) := fun n => by
  classical
  set K := max n (s.sup id) with hK
  have hsub : s ⊆ Icc 1 K := fun m hm =>
    mem_Icc.2 ⟨hs m hm, (Finset.le_sup (f := id) hm).trans (le_max_right _ _)⟩
  rw [gprod, ← (unip_block A B).coeff_prod (le_max_left n (s.sup id)), ← hK,
    ← Finset.prod_sdiff hsub]
  have h1 := one_le_prod_blocks A B (Icc 1 K \ s) fun m hm => (mem_Icc.1 (mem_sdiff.1 hm).1).1
  have h2 := Nn.prod s (f := fun m => block m (A m) (B m)) fun m hm => nn_block (hs m hm) _ _
  have h3 := (h1.mul h2) n
  rw [sub_mul, one_mul, map_sub, sub_nonneg] at h3
  exact h3

/-- A denominator factor can be taken out. -/
theorem gprod_split (A B : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (h : 1 ≤ B k) :
    gprod A B = inv1 (1 - X ^ k) * gprod A (Function.update B k (B k - 1)) := by
  have hg : Unip fun m => inv1 (1 - X ^ m : PowerSeries ℤ) :=
    Unip.inv (f := fun m => (1 - X ^ m : PowerSeries ℤ)) fun m _ => by simp
  have h1 : inv1 (1 - X ^ k : PowerSeries ℤ) = infProd fun m => inv1 (1 - X ^ m) ^
      (({k} : Finset ℕ).filter fun i => i = m).card := by
    rw [← prod_eq_infProd _ _ (fun i hi => by rw [mem_singleton.1 hi]; exact hk) hg,
      Finset.prod_singleton]
  rw [h1, gprod, gprod, ← infProd_mul (hg.pow _) (unip_block _ _)]
  refine infProd_congr fun m _ => ?_
  rw [Finset.card_filter, Finset.sum_singleton]
  by_cases hm : k = m
  · subst hm
    obtain ⟨b, hb⟩ : ∃ b, B k = b + 1 := ⟨B k - 1, by omega⟩
    rw [ite_eq_left rfl, Function.update_self, hb, Nat.add_sub_cancel, block, block, pow_succ]
    ring
  · rw [ite_eq_right hm, pow_zero, one_mul, Function.update_of_ne (Ne.symm hm)]

/-- Growth in steps of `k`. -/
theorem gprod_step (A B : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (h : 1 ≤ B k) (n : ℕ) :
    coeff n (gprod A B) ≤ coeff (n + k) (gprod A B) := by
  have h1 : gprod A B = gprod A (Function.update B k (B k - 1)) + X ^ k * gprod A B := by
    conv_lhs => rw [gprod_split A B hk h, geom_eq hk]
    conv_rhs => rw [gprod_split A B hk h]
    ring
  have h2 := congrArg (coeff (n + k)) h1
  rw [map_add, PowerSeries.coeff_X_pow_mul] at h2
  have := nn_gprod A (Function.update B k (B k - 1)) (n + k)
  linarith

theorem gprod_step_mul (A B : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) (h : 1 ≤ B k) (n i : ℕ) :
    coeff n (gprod A B) ≤ coeff (n + k * i) (gprod A B) := by
  induction i with
  | zero => simp
  | succ i ih => exact ih.trans (by simpa [mul_add, add_assoc] using gprod_step A B hk h (n + k * i))

theorem coeff_gprod (A B : ℕ → ℕ) {n K : ℕ} (h : n ≤ K) :
    coeff n (gprod A B) = coeff n (partialBlock A B K) := ((unip_block A B).coeff_prod h).symm

theorem coeff_zero_gprod (A B : ℕ → ℕ) : coeff 0 (gprod A B) = 1 := coeff_zero_infProd _

theorem choose_eq_coeff (n k : ℕ) : coeff k ((1 + X) ^ n : PowerSeries ℤ) = n.choose k := by
  have h : ((1 + X) ^ n : PowerSeries ℤ) = (((1 + Polynomial.X) ^ n : Polynomial ℤ) : PowerSeries ℤ) := by
    simp
  rw [h, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]

theorem coeff_block_one (n k : ℕ) : coeff k (block 1 n 0) = n.choose k := by
  rw [block, pow_one, pow_zero, mul_one, choose_eq_coeff]

/-- The coefficients from the parts of size one. -/
theorem choose_le_gprod (A B : ℕ → ℕ) (h : B 1 = 0) (k : ℕ) :
    ((A 1).choose k : ℤ) ≤ coeff k (gprod A B) := by
  have := prod_le_gprod A B {1} (by simp) k
  rwa [Finset.prod_singleton, h, coeff_block_one] at this

/-- One part of size `k`. -/
theorem part_le_gprod (A B : ℕ → ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ((A k + B k : ℕ) : ℤ) ≤ coeff k (gprod A B) := by
  have h1 := prod_le_gprod A B {k} (by simpa using hk) k
  rw [Finset.prod_singleton] at h1
  have h2 := block_first hk (A k) (B k) k
  rw [map_sub, map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), PowerSeries.coeff_mul_X_pow',
    ite_eq_left le_rfl, Nat.sub_self] at h2
  have h3 : coeff 0 ((A k + B k : ℕ) : PowerSeries ℤ) = ((A k + B k : ℕ) : ℤ) := by simp
  rw [h3] at h2
  linarith

/-- Two sizes with a denominator factor. -/
theorem two_sizes_le_gprod (A B : ℕ → ℕ) {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hBk : 1 ≤ B k)
    (hBl : 1 ≤ B l) (i j : ℕ) : 1 ≤ coeff (k * i + l * j) (gprod A B) := by
  have h1 := gprod_step_mul A B hk hBk 0 i
  have h2 := gprod_step_mul A B hl hBl (k * i) j
  rw [coeff_zero_gprod, zero_add] at h1
  exact h1.trans h2

/-- The low coefficients if there is no part of size two. -/
theorem coeff_gprod_le_two (A B : ℕ → ℕ) (h1 : B 1 = 0) (h2 : A 2 = 0) (h3 : B 2 = 0) {n : ℕ}
    (hn : n ≤ 2) : coeff n (gprod A B) = (A 1).choose n := by
  rw [coeff_gprod A B hn, partialBlock, show Icc 1 2 = {1, 2} by decide,
    Finset.prod_pair (by norm_num), h1, h2, h3, block_zero, mul_one, coeff_block_one]

/-! ## Regrouping -/

theorem prod_odd_even (G H : ℕ → PowerSeries ℤ) (K : ℕ) :
    ∏ s ∈ Icc 1 (2 * K), (if s % 2 = 1 then G ((s + 1) / 2) else H (s / 2)) =
      ∏ m ∈ Icc 1 K, (G m * H m) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) = 2 * K + 1 + 1 by ring, Finset.prod_Icc_succ_top (by omega),
      Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_Icc_succ_top (by omega),
      ite_eq_left (by omega), ite_eq_right (by omega), show (2 * K + 1 + 1) / 2 = K + 1 by omega,
      mul_assoc]

/-- The exponents over all sizes, from those over the odd sizes. -/
def oddExp (a : ℕ → ℕ) (s : ℕ) : ℕ := if s % 2 = 1 then a ((s + 1) / 2) else 0

/-- The exponents over all sizes, from those over the even sizes. -/
def evenExp (b : ℕ → ℕ) (s : ℕ) : ℕ := if s % 2 = 1 then 0 else b (s / 2)

theorem inv1_pow {f : PowerSeries ℤ} (hf : constantCoeff f = 1) (n : ℕ) :
    inv1 (f ^ n) = inv1 f ^ n :=
  (inv1_unique (by rw [map_pow, hf, one_pow]) (by
    rw [← mul_pow, inv1_mul_self hf, one_pow])).symm

theorem regroup (a b : ℕ → ℕ) :
    infProd (fun m => (1 + X ^ (2 * m - 1) : PowerSeries ℤ) ^ a m) *
      inv1 (infProd fun k => (1 - X ^ (2 * k) : PowerSeries ℤ) ^ b k) =
      gprod (oddExp a) (evenExp b) := by
  have hu : Unip fun m => (1 + X ^ (2 * m - 1) : PowerSeries ℤ) := fun m hm => by
    simpa using pow_dvd_pow (X : PowerSeries ℤ) (show m ≤ 2 * m - 1 by omega)
  have hw : Unip fun m => (1 - X ^ (2 * m) : PowerSeries ℤ) := fun m hm => by
    simpa using pow_dvd_pow (X : PowerSeries ℤ) (show m ≤ 2 * m by omega)
  rw [← infProd_inv1 (hw.pow b), ← infProd_mul (hu.pow a) (hw.pow b).inv]
  refine (eq_of_forall_dvd fun n => ?_).symm
  have h1 := (unip_block (oddExp a) (evenExp b)).dvd_infProd (show n ≤ 2 * n by omega)
  have h2 := ((hu.pow a).mul (hw.pow b).inv).dvd_infProd (le_refl n)
  have h3 : ∏ m ∈ Icc 1 (2 * n), block m (oddExp a m) (evenExp b m) =
      ∏ m ∈ Icc 1 n, ((1 + X ^ (2 * m - 1) : PowerSeries ℤ) ^ a m * inv1 ((1 - X ^ (2 * m)) ^ b m)) := by
    rw [← prod_odd_even]
    refine Finset.prod_congr rfl fun s hs => ?_
    have := (mem_Icc.1 hs).1
    rw [block, oddExp, evenExp]
    split_ifs with h
    · rw [pow_zero, mul_one, show 2 * ((s + 1) / 2) - 1 = s by omega]
    · rw [pow_zero, one_mul, show 2 * (s / 2) = s by omega,
        inv1_pow (by simp [(show s ≠ 0 by omega)])]
  rw [h3] at h1
  have := dvd_sub h1 h2
  simpa [gprod] using this

end

end OpenSuperstringRowOddColumnGap
