/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.Products
public import Mathlib.Tactic.Linarith

/-!
# Growth of the coefficients of a graded product

Let `P = ∏_{m ≥ 1} (1 + X^m)^(A m) / (1 - X^m)^(B m)` with `A 1 = B 1 = 0` and `A m + B m` weakly
increasing. Then the coefficients of `P` are weakly increasing from degree `1` on. This replaces the
colored-partition injection of Lemma 2.1 of the written proof, and it is also used for the Ramond scalar.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

noncomputable section

/-- Coefficientwise comparison of power series. -/
def Le (f g : PowerSeries ℤ) : Prop := ∀ n, coeff n f ≤ coeff n g

/-- Power series with nonnegative coefficients. -/
def Nn (f : PowerSeries ℤ) : Prop := ∀ n, 0 ≤ coeff n f

theorem le_iff {f g : PowerSeries ℤ} : Le f g ↔ Nn (g - f) :=
  forall_congr' fun n => by rw [map_sub, sub_nonneg]

theorem Nn.add {f g : PowerSeries ℤ} (hf : Nn f) (hg : Nn g) : Nn (f + g) := fun n => by
  rw [map_add]; exact add_nonneg (hf n) (hg n)

theorem Nn.mul {f g : PowerSeries ℤ} (hf : Nn f) (hg : Nn g) : Nn (f * g) := fun n => by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hf p.1) (hg p.2)

theorem nn_one : Nn 1 := fun n => by rw [PowerSeries.coeff_one]; split_ifs <;> norm_num

theorem nn_X_pow (k : ℕ) : Nn (X ^ k) := fun n => by
  rw [PowerSeries.coeff_X_pow]; split_ifs <;> norm_num

theorem nn_natCast (k : ℕ) : Nn (k : PowerSeries ℤ) := by
  induction k with
  | zero => intro n; simp
  | succ k ih => rw [Nat.cast_succ]; exact ih.add nn_one

theorem Nn.pow {f : PowerSeries ℤ} (hf : Nn f) (k : ℕ) : Nn (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact nn_one
  | succ k ih => rw [pow_succ]; exact ih.mul hf

theorem Nn.prod {ι : Type*} (s : Finset ι) {f : ι → PowerSeries ℤ} (hf : ∀ i ∈ s, Nn (f i)) :
    Nn (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact nn_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem Nn.infProd {f : ℕ → PowerSeries ℤ} (hf : ∀ m, 1 ≤ m → Nn (f m)) :
    Nn (OpenSuperstringRowOddColumnGap.infProd f) := fun n => by
  rw [OpenSuperstringRowOddColumnGap.infProd, PowerSeries.coeff_mk]
  exact Nn.prod _ (fun m hm => hf m (mem_Icc.1 hm).1) n

/-- The factor `(1 + X^m)^A / (1 - X^m)^B`. -/
def block (m A B : ℕ) : PowerSeries ℤ := (1 + X ^ m) ^ A * inv1 (1 - X ^ m) ^ B

theorem geom_eq {m : ℕ} (hm : 1 ≤ m) :
    inv1 (1 - X ^ m : PowerSeries ℤ) = 1 + X ^ m * inv1 (1 - X ^ m) := by
  have h : constantCoeff (1 - X ^ m : PowerSeries ℤ) = 1 := by simp [(show m ≠ 0 by omega)]
  linear_combination inv1_mul_self h

theorem coeff_geom {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    coeff n (inv1 (1 - X ^ m : PowerSeries ℤ)) = if m ∣ n then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [geom_eq hm, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul']
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; omega
    · by_cases h : m ≤ n
      · have h1 : m ∣ n - m ↔ m ∣ n := by
          rw [Nat.dvd_sub_iff_left h dvd_rfl]
        rw [ite_eq_right (by omega), ite_eq_left h, ih _ (by omega), zero_add]
        simp only [h1]
      · rw [ite_eq_right (by omega), ite_eq_right h,
          ite_eq_right (fun hd => h (Nat.le_of_dvd hn hd)), add_zero]

theorem nn_geom {m : ℕ} (hm : 1 ≤ m) : Nn (inv1 (1 - X ^ m)) := fun n => by
  rw [coeff_geom hm]; split_ifs <;> norm_num

theorem nn_block {m : ℕ} (hm : 1 ≤ m) (A B : ℕ) : Nn (block m A B) :=
  ((nn_one.add (nn_X_pow m)).pow A).mul ((nn_geom hm).pow B)

/-- Allows blocks to be dropped from a product in a lower bound. -/
theorem one_le_block {m : ℕ} (hm : 1 ≤ m) (A B : ℕ) : Nn (block m A B - 1) := by
  induction A with
  | zero =>
    induction B with
    | zero => intro n; simp [block]
    | succ B ih =>
      have : block m 0 (B + 1) - 1 = (block m 0 B - 1) +
          X ^ m * (inv1 (1 - X ^ m) * block m 0 B) := by
        rw [block, block, pow_succ]
        linear_combination (inv1 (1 - X ^ m : PowerSeries ℤ)) ^ B * geom_eq hm
      rw [this]
      exact ih.add ((nn_X_pow m).mul ((nn_geom hm).mul (nn_block hm _ _)))
  | succ A ih =>
    have : block m (A + 1) B - 1 = (block m A B - 1) + X ^ m * block m A B := by
      rw [block, block, pow_succ]; ring
    rw [this]
    exact ih.add ((nn_X_pow m).mul (nn_block hm _ _))

/-- The upper estimate `b - 1 ≤ (A + B) X^m b`. -/
theorem block_upper {m : ℕ} (hm : 1 ≤ m) (A B : ℕ) :
    Nn (((A + B : ℕ) : PowerSeries ℤ) * X ^ m * block m A B - (block m A B - 1)) := by
  induction A with
  | zero =>
    induction B with
    | zero => intro n; simp [block]
    | succ B ih =>
      have : ((0 + (B + 1) : ℕ) : PowerSeries ℤ) * X ^ m * block m 0 (B + 1) -
          (block m 0 (B + 1) - 1) =
          (((0 + B : ℕ) : PowerSeries ℤ) * X ^ m * block m 0 B - (block m 0 B - 1)) +
          ((B : ℕ) : PowerSeries ℤ) * X ^ m * (X ^ m * (inv1 (1 - X ^ m) * block m 0 B)) := by
        rw [block, block, pow_succ]
        push_cast
        linear_combination ((B : PowerSeries ℤ) * X ^ m - 1) *
          (inv1 (1 - X ^ m : PowerSeries ℤ)) ^ B * geom_eq hm
      rw [this]
      exact ih.add (((nn_natCast B).mul (nn_X_pow m)).mul
        ((nn_X_pow m).mul ((nn_geom hm).mul (nn_block hm _ _))))
  | succ A ih =>
    have : ((A + 1 + B : ℕ) : PowerSeries ℤ) * X ^ m * block m (A + 1) B -
        (block m (A + 1) B - 1) =
        (((A + B : ℕ) : PowerSeries ℤ) * X ^ m * block m A B - (block m A B - 1)) +
        ((A + 1 + B : ℕ) : PowerSeries ℤ) * X ^ m * (X ^ m * block m A B) := by
      rw [block, block, pow_succ]
      push_cast
      ring
    rw [this]
    exact ih.add (((nn_natCast _).mul (nn_X_pow m)).mul ((nn_X_pow m).mul (nn_block hm _ _)))

theorem block_zero (m : ℕ) : block m 0 0 = 1 := by simp [block]

theorem block_succ_A (m A B : ℕ) : block m (A + 1) B = block m A B + X ^ m * block m A B := by
  rw [block, block, pow_succ]; ring

theorem block_succ_B {m : ℕ} (hm : 1 ≤ m) (A B : ℕ) :
    block m A (B + 1) = block m A B + X ^ m * block m A (B + 1) := by
  rw [block, block, pow_succ]
  linear_combination (1 + X ^ m : PowerSeries ℤ) ^ A * inv1 (1 - X ^ m : PowerSeries ℤ) ^ B * geom_eq hm

/-- The first two terms of a block. -/
theorem block_first {m : ℕ} (hm : 1 ≤ m) (A B : ℕ) :
    Nn (block m A B - 1 - ((A + B : ℕ) : PowerSeries ℤ) * X ^ m) := by
  induction A with
  | zero =>
    induction B with
    | zero => intro n; simp [block]
    | succ B ih =>
      have : block m 0 (B + 1) - 1 - ((0 + (B + 1) : ℕ) : PowerSeries ℤ) * X ^ m =
          (block m 0 B - 1 - ((0 + B : ℕ) : PowerSeries ℤ) * X ^ m) +
            X ^ m * (block m 0 (B + 1) - 1) := by
        push_cast
        linear_combination block_succ_B hm 0 B
      rw [this]
      exact ih.add ((nn_X_pow m).mul (one_le_block hm _ _))
  | succ A ih =>
    have : block m (A + 1) B - 1 - ((A + 1 + B : ℕ) : PowerSeries ℤ) * X ^ m =
        (block m A B - 1 - ((A + B : ℕ) : PowerSeries ℤ) * X ^ m) +
          X ^ m * (block m A B - 1) := by
      push_cast
      linear_combination block_succ_A m A B
    rw [this]
    exact ih.add ((nn_X_pow m).mul (one_le_block hm _ _))

/-- Two parts of size `m` in the numerator. -/
theorem block_two_A {m : ℕ} (hm : 1 ≤ m) {A B : ℕ} (h : 2 ≤ A) :
    Nn (block m A B - 1 - ((A + B : ℕ) : PowerSeries ℤ) * X ^ m - X ^ (2 * m)) := by
  obtain ⟨A, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, A + B = c + 1 := ⟨A + B - 1, by omega⟩
  have : block m (A + 1) B - 1 - ((A + 1 + B : ℕ) : PowerSeries ℤ) * X ^ m - X ^ (2 * m) =
      (block m A B - 1 - ((A + B : ℕ) : PowerSeries ℤ) * X ^ m) +
        X ^ m * ((block m A B - 1 - ((A + B : ℕ) : PowerSeries ℤ) * X ^ m) +
          (c : PowerSeries ℤ) * X ^ m) := by
    rw [show A + 1 + B = c + 2 by omega, hc]
    push_cast
    linear_combination block_succ_A m A B
  rw [this]
  exact (block_first hm _ _).add ((nn_X_pow m).mul ((block_first hm _ _).add
    ((nn_natCast c).mul (nn_X_pow m))))

/-- Two parts of size `m` in the denominator. -/
theorem block_two_B {m : ℕ} (hm : 1 ≤ m) {A B : ℕ} (h : 1 ≤ B) :
    Nn (block m A B - 1 - ((A + B : ℕ) : PowerSeries ℤ) * X ^ m - X ^ (2 * m)) := by
  obtain ⟨B, rfl⟩ : ∃ a, B = a + 1 := ⟨B - 1, by omega⟩
  have : block m A (B + 1) - 1 - ((A + (B + 1) : ℕ) : PowerSeries ℤ) * X ^ m - X ^ (2 * m) =
      (block m A B - 1 - ((A + B : ℕ) : PowerSeries ℤ) * X ^ m) +
        X ^ m * ((block m A (B + 1) - 1 - ((A + (B + 1) : ℕ) : PowerSeries ℤ) * X ^ m) +
          ((A + B : ℕ) : PowerSeries ℤ) * X ^ m) := by
    push_cast
    linear_combination block_succ_B hm A B
  rw [this]
  exact (block_first hm _ _).add ((nn_X_pow m).mul ((block_first hm _ _).add
    ((nn_natCast _).mul (nn_X_pow m))))

/-- The upper estimate with a gain. -/
theorem block_upper_gain {m : ℕ} (hm : 1 ≤ m) {A : ℕ} (B : ℕ) (h : 1 ≤ A) :
    Nn (((A + B : ℕ) : PowerSeries ℤ) * X ^ m * block m A B - (block m A B - 1) - X ^ (2 * m)) := by
  obtain ⟨A, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  have : ((A + 1 + B : ℕ) : PowerSeries ℤ) * X ^ m * block m (A + 1) B -
      (block m (A + 1) B - 1) - X ^ (2 * m) =
      (((A + B : ℕ) : PowerSeries ℤ) * X ^ m * block m A B - (block m A B - 1)) +
      (((A + B : ℕ) : PowerSeries ℤ) * X ^ m * (X ^ m * block m A B) +
        X ^ (2 * m) * (block m A B - 1)) := by
    push_cast
    linear_combination (((A : PowerSeries ℤ) + 1 + B) * X ^ m - 1) * block_succ_A m A B
  rw [this]
  exact (block_upper hm A B).add ((((nn_natCast _).mul (nn_X_pow m)).mul
    ((nn_X_pow m).mul (nn_block hm _ _))).add ((nn_X_pow _).mul (one_le_block hm _ _)))

/-- The product of the first blocks. -/
def partialBlock (A B : ℕ → ℕ) (K : ℕ) : PowerSeries ℤ := ∏ m ∈ Icc 1 K, block m (A m) (B m)

theorem partialBlock_succ (A B : ℕ → ℕ) (K : ℕ) :
    partialBlock A B (K + 1) = partialBlock A B K * block (K + 1) (A (K + 1)) (B (K + 1)) :=
  Finset.prod_Icc_succ_top (by omega) _

theorem nn_partialBlock (A B : ℕ → ℕ) (K : ℕ) : Nn (partialBlock A B K) :=
  Nn.prod _ fun m hm => nn_block (mem_Icc.1 hm).1 _ _

/-- The gain at size `m + 1`, for `m ≥ 1`, without the factor for the sizes below `m`. Multiplied by
`partialBlock A B (m - 1)`, it is the part of `P` whose largest part has size `m + 1`, minus `X` times the
part whose largest part has size `m`. -/
def gain (A B : ℕ → ℕ) (m : ℕ) : PowerSeries ℤ :=
  (block (m + 1) (A (m + 1)) (B (m + 1)) - 1) * block m (A m) (B m) - X * (block m (A m) (B m) - 1)

theorem gain_eq (A B : ℕ → ℕ) (m d : ℕ) (hd : A (m + 1) + B (m + 1) = A m + B m + d) :
    gain A B m =
      (block (m + 1) (A (m + 1)) (B (m + 1)) - 1 -
        ((A (m + 1) + B (m + 1) : ℕ) : PowerSeries ℤ) * X ^ (m + 1)) * block m (A m) (B m) +
      ((d : PowerSeries ℤ) * X ^ (m + 1) * block m (A m) (B m) +
      X ^ 1 * (((A m + B m : ℕ) : PowerSeries ℤ) * X ^ m * block m (A m) (B m) -
        (block m (A m) (B m) - 1))) := by
  rw [gain, hd]
  push_cast
  ring

theorem nn_gain {A B : ℕ → ℕ} (hmono : ∀ m, 1 ≤ m → A m + B m ≤ A (m + 1) + B (m + 1)) {m : ℕ}
    (hm : 1 ≤ m) : Nn (gain A B m) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hmono m hm)
  rw [gain_eq A B m d hd]
  exact ((block_first (by omega) _ _).mul (nn_block hm _ _)).add
    ((((nn_natCast d).mul (nn_X_pow _)).mul (nn_block hm _ _)).add
      ((nn_X_pow 1).mul (block_upper hm _ _)))

/-- Two largest parts of the same size: a gain. -/
theorem gain_two {A B : ℕ → ℕ} (hmono : ∀ m, 1 ≤ m → A m + B m ≤ A (m + 1) + B (m + 1)) {m : ℕ}
    (hm : 1 ≤ m) (h : 2 ≤ A (m + 1) ∨ 1 ≤ B (m + 1)) :
    Nn (gain A B m - X ^ (2 * (m + 1)) * block m (A m) (B m)) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hmono m hm)
  have h2 : Nn (block (m + 1) (A (m + 1)) (B (m + 1)) - 1 -
      ((A (m + 1) + B (m + 1) : ℕ) : PowerSeries ℤ) * X ^ (m + 1) - X ^ (2 * (m + 1))) :=
    h.elim (block_two_A (by omega)) (block_two_B (by omega))
  have := (h2.mul (nn_block hm (A m) (B m))).add
    ((((nn_natCast d).mul (nn_X_pow (m + 1))).mul (nn_block hm (A m) (B m))).add
      ((nn_X_pow 1).mul (block_upper hm (A m) (B m))))
  convert this using 1
  rw [gain_eq A B m d hd]
  ring

/-- More colours at the next size: a gain. -/
theorem gain_step {A B : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (h : A m + B m + 1 ≤ A (m + 1) + B (m + 1)) :
    Nn (gain A B m - X ^ (m + 1) * block m (A m) (B m)) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
  have := ((block_first (show 1 ≤ m + 1 by omega) (A (m + 1)) (B (m + 1))).mul
    (nn_block hm (A m) (B m))).add
    ((((nn_natCast d).mul (nn_X_pow (m + 1))).mul (nn_block hm (A m) (B m))).add
      ((nn_X_pow 1).mul (block_upper hm (A m) (B m))))
  convert this using 1
  rw [gain_eq A B m (1 + d) (by omega)]
  push_cast
  ring

/-- The gain from a numerator part of size `m`, of either parity. Case A of Lemma 2.1, part 3, uses it. -/
theorem gain_pair {A B : ℕ → ℕ} (hmono : ∀ m, 1 ≤ m → A m + B m ≤ A (m + 1) + B (m + 1)) {m : ℕ}
    (hm : 1 ≤ m) (h : 1 ≤ A m) : Nn (gain A B m - X ^ (2 * m + 1)) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hmono m hm)
  have := ((block_first (show 1 ≤ m + 1 by omega) (A (m + 1)) (B (m + 1))).mul
    (nn_block hm (A m) (B m))).add
    ((((nn_natCast d).mul (nn_X_pow (m + 1))).mul (nn_block hm (A m) (B m))).add
      ((nn_X_pow 1).mul (block_upper_gain hm (B m) h)))
  convert this using 1
  rw [gain_eq A B m d hd]
  ring

theorem telescope_blocks {A B : ℕ → ℕ} (h1 : A 1 + B 1 = 0) (K : ℕ) (hK : 1 ≤ K) :
    partialBlock A B (K + 1) - 1 - X * (partialBlock A B K - 1) =
      ∑ m ∈ Icc 1 K, partialBlock A B (m - 1) * gain A B m := by
  have hb : block 1 (A 1) (B 1) = 1 := by
    have hA : A 1 = 0 := by omega
    have hB : B 1 = 0 := by omega
    rw [hA, hB, block, pow_zero, pow_zero, one_mul]
  induction K, hK using Nat.le_induction with
  | base =>
    rw [Icc_self, Finset.sum_singleton, partialBlock_succ, gain]
    simp only [partialBlock, Icc_self, Finset.prod_singleton, hb, Nat.sub_self]
    simp
  | succ K hK ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ← ih, partialBlock_succ A B (K + 1), gain,
      Nat.add_sub_cancel, partialBlock_succ A B K]
    ring

theorem unip_block (A B : ℕ → ℕ) : Unip fun m => block m (A m) (B m) := by
  have h1 : Unip fun m => (1 + X ^ m : PowerSeries ℤ) := fun m _ => by simp
  have h2 : Unip fun m => (1 - X ^ m : PowerSeries ℤ) := fun m _ => by simp
  exact (h1.pow A).mul (h2.inv.pow B)

/-- The growth with its gain: one term of the telescoped sum is a lower bound. -/
theorem coeff_growth_gain {A B : ℕ → ℕ} (h1 : A 1 + B 1 = 0)
    (hmono : ∀ m, 1 ≤ m → A m + B m ≤ A (m + 1) + B (m + 1)) {N : ℕ} (hN : 1 ≤ N) {m : ℕ}
    (hm : 1 ≤ m) (hmN : m ≤ N) :
    coeff N (infProd fun m => block m (A m) (B m)) +
      coeff (N + 1) (partialBlock A B (m - 1) * gain A B m) ≤
      coeff (N + 1) (infProd fun m => block m (A m) (B m)) := by
  have h := congrArg (coeff (N + 1)) (telescope_blocks h1 N hN)
  have hu := unip_block A B
  have e1 : coeff (N + 1) (partialBlock A B (N + 1)) = _ := hu.coeff_prod (le_refl (N + 1))
  have e2 : coeff N (partialBlock A B N) = _ := hu.coeff_prod (le_refl N)
  rw [map_sub, map_sub, PowerSeries.coeff_succ_X_mul, map_sub, e1, e2, map_sum,
    PowerSeries.coeff_one, PowerSeries.coeff_one, ite_eq_right (by omega), ite_eq_right (by omega)]
    at h
  have h2 := Finset.single_le_sum (f := fun m =>
    coeff (N + 1) (partialBlock A B (m - 1) * gain A B m)) (s := Icc 1 N)
    (fun i hi => ((nn_partialBlock A B _).mul (nn_gain hmono (mem_Icc.1 hi).1)) _)
    (mem_Icc.2 ⟨hm, hmN⟩)
  linarith

/-- The coefficients are weakly increasing from degree `1` on. -/
theorem coeff_growth {A B : ℕ → ℕ} (h1 : A 1 + B 1 = 0)
    (hmono : ∀ m, 1 ≤ m → A m + B m ≤ A (m + 1) + B (m + 1)) {N : ℕ} (hN : 1 ≤ N) :
    coeff N (infProd fun m => block m (A m) (B m)) ≤
      coeff (N + 1) (infProd fun m => block m (A m) (B m)) := by
  have h := coeff_growth_gain h1 hmono hN le_rfl hN
  have h2 := ((nn_partialBlock A B (1 - 1)).mul (nn_gain hmono le_rfl)) (N + 1)
  linarith

end

end OpenSuperstringRowOddColumnGap
