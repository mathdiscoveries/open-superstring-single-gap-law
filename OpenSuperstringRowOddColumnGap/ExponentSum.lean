/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith

/-!
# The power of the variable

The exponents of `X` in the determinant formula are added up. In the Neveu-Schwarz sector the sum is
the leading exponent `E(r, λ)`, as in Step 1.4 of the written proof.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open Finset

variable {r : ℕ}

theorem sum_Ioi_eq (g : Fin r → ℕ) : ∑ i, ∑ j ∈ Ioi i, g j = ∑ j : Fin r, j.val * g j := by
  have h : ∀ i : Fin r, ∑ j ∈ Ioi i, g j = ∑ j, if i < j then g j else 0 := fun i => by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  congr 1
  rw [show (Finset.univ.filter fun i : Fin r => i < j) = Iio j by ext i; simp, Fin.card_Iio]

/-- The tail sum `∑_{i ≤ j < r} 2(j + 1)`. -/
def tailSum (r i : ℕ) : ℕ := ∑ j : Fin r, if i ≤ j.val then 2 * (j.val + 1) else 0

theorem exponent_split (a : Fin r → ℕ) :
    ∑ j : Fin r, 2 * (j.val + 1) + ∑ i, ∑ j ∈ Ioi i, (a j + 2 * (j.val + 1)) =
      ∑ i : Fin r, (i.val * a i + tailSum r i.val) := by
  have h : ∀ i : Fin r, tailSum r i.val = 2 * (i.val + 1) + ∑ j ∈ Ioi i, 2 * (j.val + 1) := by
    intro i
    have h1 : ∑ j ∈ Ioi i, 2 * (j.val + 1) = ∑ j : Fin r, if i < j then 2 * (j.val + 1) else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext j; simp) fun _ _ => rfl
    have h2 : 2 * (i.val + 1) = ∑ j : Fin r, if j = i then 2 * (j.val + 1) else 0 := by
      rw [Finset.sum_ite_eq' univ i]; simp
    rw [h1, h2, ← Finset.sum_add_distrib, tailSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : j = i ↔ j.val = i.val := Fin.ext_iff
    have h4 : i < j ↔ i.val < j.val := Fin.lt_def
    simp only [h3, h4]
    split_ifs <;> omega
  simp only [h, Finset.sum_add_distrib, sum_Ioi_eq]
  ring

theorem const_eq_sum (i a : ℕ) (hi : i < r) : i * a = ∑ j : Fin r, if j.val < i then a else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < i then a else 0) r, ← Finset.sum_filter,
    show (range r).filter (fun j => j < i) = range i by ext j; simp; omega]
  simp

theorem row_ge (i a : ℕ) (hi : i < r) :
    i * a + tailSum r i ≤ ∑ j : Fin r, max a (2 * (j.val + 1)) := by
  rw [const_eq_sum i a hi, tailSum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs <;> omega

theorem row_base (i a : ℕ) (hi : i < r) (h1 : 2 * i ≤ a) (h2 : a ≤ 2 * (i + 1)) :
    ∑ j : Fin r, max a (2 * (j.val + 1)) = i * a + tailSum r i := by
  rw [const_eq_sum i a hi, tailSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> omega

theorem sum_step (r c : ℕ) : (∑ j : Fin r, if j.val < c then 2 else if j.val = c then 1 else 0) =
    if c < r then 2 * c + 1 else 2 * r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, ih, Fin.val_last]
    split_ifs <;> omega

theorem row_sum (i : ℕ) (hi : i < r) (l : ℕ) :
    ∑ j : Fin r, max (2 * (l + i) + 1) (2 * (j.val + 1)) =
      i * (2 * (l + i) + 1) + tailSum r i +
        ∑ j ∈ range l, if j ≤ r - 1 - i then 2 * j + 1 else 2 * (r - 1 - i + 1) := by
  induction l with
  | zero => rw [row_base i _ hi (by omega) (by omega)]; simp
  | succ l ih =>
    have h : ∑ j : Fin r, max (2 * (l + 1 + i) + 1) (2 * (j.val + 1)) =
        ∑ j : Fin r, max (2 * (l + i) + 1) (2 * (j.val + 1)) +
          ∑ j : Fin r, if j.val < l + i then 2 else if j.val = l + i then 1 else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> omega
    rw [h, ih, sum_step, Finset.sum_range_succ]
    have h1 : i * (2 * (l + 1 + i) + 1) = i * (2 * (l + i) + 1) + 2 * i := by ring
    rw [h1]
    split_ifs <;> omega

/-- The entries of `L`, in increasing order. -/
def ell (r : ℕ) (lam : Fin r → ℕ) (i : Fin r) : ℕ := 2 * (lam (Fin.rev i) + i.val) + 1

theorem ell_eq (r : ℕ) (lam : Fin r → ℕ) (i : Fin r) : ell r lam i = Lval r lam (Fin.rev i) := by
  rw [ell, Lval, Fin.val_rev]
  have := i.2
  congr 3
  omega

/-- The exponent of the variable in the Neveu-Schwarz sector. -/
theorem exponent_NS (r : ℕ) (lam : Fin r → ℕ) :
    ∑ i, ∑ j : Fin r, max (ell r lam i) (2 * (j.val + 1)) =
      ∑ j : Fin r, 2 * (j.val + 1) + ∑ i, ∑ j ∈ Ioi i, (ell r lam j + 2 * (j.val + 1)) +
        leadExp r lam := by
  have h : leadExp r lam = ∑ i : Fin r, ∑ j ∈ range (lam (Fin.rev i)),
      if j ≤ (Fin.rev i).val then 2 * j + 1 else 2 * ((Fin.rev i).val + 1) :=
    (Equiv.sum_comp Fin.revPerm fun i : Fin r => ∑ j ∈ range (lam i),
      if j ≤ i.val then 2 * j + 1 else 2 * (i.val + 1)).symm
  rw [exponent_split, h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ell, row_sum i.val i.2]
  simp only [Fin.val_rev]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have := i.2
  split_ifs <;> omega

theorem exponent_exists (a : Fin r → ℕ) : ∃ E, ∑ i, ∑ j : Fin r, max (a i) (2 * (j.val + 1)) =
    ∑ j : Fin r, 2 * (j.val + 1) + ∑ i, ∑ j ∈ Ioi i, (a j + 2 * (j.val + 1)) + E := by
  rw [exponent_split]
  exact Nat.exists_eq_add_of_le (Finset.sum_le_sum fun i _ => row_ge i.val (a i) i.2)

theorem exponent_zero : ∑ i : Fin r, ∑ j : Fin r, max (2 * (i.val + 1)) (2 * (j.val + 1)) =
    ∑ j : Fin r, 2 * (j.val + 1) +
      ∑ i : Fin r, ∑ j ∈ Ioi i, (2 * (j.val + 1) + 2 * (j.val + 1)) + 0 := by
  rw [exponent_split fun j : Fin r => 2 * (j.val + 1), add_zero]
  exact Finset.sum_congr rfl fun i _ => row_base i.val _ i.2 (by omega) (by omega)

end OpenSuperstringRowOddColumnGap
