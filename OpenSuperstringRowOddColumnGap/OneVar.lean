/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.Products
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# The one-variable factor

The Neveu-Schwarz character series is the product over the coordinates of the series
`F(x) = ∏_{m ≥ 1} (1 + X^(b + s(m-1)) x)(1 + X^(b + s(m-1)) x⁻¹) / ((1 - X^(sm) x)(1 - X^(sm) x⁻¹))`
with `b = 1` and `s = 2`. Twice the Ramond character series is the product over the coordinates of
`(x^(1/2) + x^(-1/2)) F(x)` with `b = s = 1`. This file
proves the recurrence for the coefficients of `x^j` in `F`; `OneVarClosed` solves it and evaluates the
constant that it leaves open. The written proof compares Laurent expansions on an annulus. Here the shift `x ↦ X^s x` is
replaced by the relation `Sh` between two formal series.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

/-- Laurent polynomials in one variable. -/
abbrev A1 : Type := AddMonoidAlgebra ℤ ℤ

/-- The monomial `c x^a`. -/
noncomputable def mo (a c : ℤ) : A1 := AddMonoidAlgebra.single a c

theorem mo_mul (a b c d : ℤ) : mo a c * mo b d = mo (a + b) (c * d) :=
  AddMonoidAlgebra.single_mul_single ..

theorem mo_zero_one : mo 0 1 = 1 := rfl

theorem coeff_mo (a c t : ℤ) : (mo a c).coeff t = if a = t then c else 0 := by
  classical
  rw [mo, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem coeff_mo_mul (a c t : ℤ) (p : A1) : (mo a c * p).coeff t = c * p.coeff (t - a) := by
  exact AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff _ fun m' _ => by omega

/-- The coefficient of `x^t`, a power series in `X`. -/
noncomputable def ev (t : ℤ) (g : PowerSeries A1) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (coeff n g).coeff t

theorem coeff_ev (t : ℤ) (g : PowerSeries A1) (n : ℕ) :
    coeff n (ev t g) = (coeff n g).coeff t := by simp [ev]

theorem ev_add (t : ℤ) (f g : PowerSeries A1) : ev t (f + g) = ev t f + ev t g := by
  ext n; simp [coeff_ev]

theorem ev_sub (t : ℤ) (f g : PowerSeries A1) : ev t (f - g) = ev t f - ev t g := by
  ext n; simp [coeff_ev]

theorem ev_X_pow_mul (t : ℤ) (n : ℕ) (g : PowerSeries A1) : ev t (X ^ n * g) = X ^ n * ev t g := by
  ext k
  simp only [coeff_ev, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp [coeff_ev]

theorem ev_mo_mul (t a c : ℤ) (g : PowerSeries A1) :
    ev t (PowerSeries.C (mo a c) * g) = PowerSeries.C c * ev (t - a) g := by
  ext k
  simp only [coeff_ev, PowerSeries.coeff_C_mul, coeff_mo_mul]

theorem ev_congr {t : ℤ} {n : ℕ} {f g : PowerSeries A1} (h : (X : PowerSeries A1) ^ n ∣ f - g) :
    (X : PowerSeries ℤ) ^ n ∣ ev t f - ev t g := by
  obtain ⟨k, hk⟩ := h
  rw [← ev_sub, hk, ev_X_pow_mul]
  exact dvd_mul_right _ _

/-- The factor `1 + c X^n x^a`. -/
noncomputable def lf (a c : ℤ) (n : ℕ) : PowerSeries A1 := 1 + PowerSeries.C (mo a c) * X ^ n

theorem ev_lf_mul (t a c : ℤ) (n : ℕ) (g : PowerSeries A1) :
    ev t (lf a c n * g) = ev t g + PowerSeries.C c * X ^ n * ev (t - a) g := by
  rw [lf, add_mul, one_mul, ev_add, mul_assoc, ev_mo_mul, ev_X_pow_mul, mul_assoc]

theorem constantCoeff_lf (a c : ℤ) {n : ℕ} (hn : 1 ≤ n) : constantCoeff (lf a c n) = 1 := by
  simp [lf, (show n ≠ 0 by omega)]

theorem unip_lf (a c : ℤ) {e : ℕ → ℕ} (he : ∀ m, 1 ≤ m → m ≤ e m) : Unip fun m => lf a c (e m) :=
  unip_add_X he

/-- `Q` is the series `P` with `x` replaced by `X^s x`, stated without negative powers of `X`. -/
def Sh (s : ℕ) (Q P : PowerSeries A1) : Prop :=
  ∀ j : ℕ, ev j Q = X ^ (s * j) * ev j P ∧ ev (-j) P = X ^ (s * j) * ev (-j) Q

theorem Sh.mul_pos {s : ℕ} {Q P : PowerSeries A1} (h : Sh s Q P) (c : ℤ) (n : ℕ) :
    Sh s (lf 1 c (n + s) * Q) (lf 1 c n * P) := by
  intro j
  refine ⟨?_, ?_⟩
  · rcases j with _ | j
    · have h0 := (h 0).1
      have h1 := (h 1).2
      simp only [ev_lf_mul]
      simp only [Nat.cast_zero, Nat.cast_one, mul_zero, pow_zero, one_mul, mul_one, zero_sub]
        at h0 h1 ⊢
      rw [h0, h1]; ring
    · have h0 := (h (j + 1)).1
      have h1 := (h j).1
      simp only [ev_lf_mul, show ((j + 1 : ℕ) : ℤ) - 1 = j by push_cast; ring]
      rw [h0, h1]; ring
  · have h0 := (h j).2
    have h1 := (h (j + 1)).2
    simp only [ev_lf_mul, show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring]
    rw [h0, h1]; ring

theorem Sh.mul_neg {s : ℕ} {Q P : PowerSeries A1} (h : Sh s Q P) (c : ℤ) (n : ℕ) :
    Sh s (lf (-1) c n * Q) (lf (-1) c (n + s) * P) := by
  intro j
  refine ⟨?_, ?_⟩
  · have h0 := (h j).1
    have h1 := (h (j + 1)).1
    simp only [ev_lf_mul, show (j : ℤ) - -1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    rw [h0, h1]; ring
  · rcases j with _ | j
    · have h0 := (h 0).2
      have h1 := (h 1).1
      simp only [ev_lf_mul]
      simp only [Nat.cast_zero, Nat.cast_one, mul_zero, pow_zero, one_mul, mul_one, neg_zero,
        sub_neg_eq_add, zero_add] at h0 h1 ⊢
      rw [h0, h1]; ring
    · have h0 := (h (j + 1)).2
      have h1 := (h j).2
      simp only [ev_lf_mul, show -((j + 1 : ℕ) : ℤ) - -1 = -j by push_cast; ring]
      rw [h0, h1]; ring

theorem eq_zero_of_forall_dvd {f : PowerSeries ℤ} (h : ∀ n : ℕ, (X : PowerSeries ℤ) ^ n ∣ f) :
    f = 0 := eq_of_forall_dvd fun n => by simpa using h (n + 1)

/-- Cancels a factor, which inverts `Sh.mul_pos`. -/
theorem Sh.of_mul_pos {s : ℕ} {Q P : PowerSeries A1} {c : ℤ} {n : ℕ} (hn : 1 ≤ n)
    (h : Sh s (lf 1 c (n + s) * Q) (lf 1 c n * P)) : Sh s Q P := by
  have h1 : ∀ j : ℕ, ev (-j) P - X ^ (s * j) * ev (-j) Q =
      -(PowerSeries.C c * X ^ n) *
        (ev (-(j + 1 : ℕ)) P - X ^ (s * (j + 1)) * ev (-(j + 1 : ℕ)) Q) := fun j => by
    have := (h j).2
    simp only [ev_lf_mul, show -(j : ℤ) - 1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring] at this
    linear_combination this
  have h2 : ∀ k j : ℕ, (X : PowerSeries ℤ) ^ k ∣ ev (-j) P - X ^ (s * j) * ev (-j) Q := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [h1 j, pow_succ, mul_comm (X ^ k)]
      refine mul_dvd_mul ?_ (ih (j + 1))
      exact dvd_neg.2 ((dvd_pow_self X (by omega)).mul_left _)
  have h3 : ∀ j : ℕ, ev (-j) P = X ^ (s * j) * ev (-j) Q := fun j =>
    sub_eq_zero.1 (eq_zero_of_forall_dvd fun k => h2 k j)
  refine fun j => ⟨?_, h3 j⟩
  induction j with
  | zero => have := h3 0; simp at this ⊢; exact this.symm
  | succ j ih =>
    have := (h (j + 1)).1
    simp only [ev_lf_mul, show ((j + 1 : ℕ) : ℤ) - 1 = j by push_cast; ring] at this
    rw [ih] at this
    linear_combination this

theorem Sh.of_mul_neg {s : ℕ} {Q P : PowerSeries A1} {c : ℤ} {n : ℕ} (hn : 1 ≤ n)
    (h : Sh s (lf (-1) c n * Q) (lf (-1) c (n + s) * P)) : Sh s Q P := by
  have h1 : ∀ j : ℕ, ev j Q - X ^ (s * j) * ev j P =
      -(PowerSeries.C c * X ^ n) *
        (ev (j + 1 : ℕ) Q - X ^ (s * (j + 1)) * ev (j + 1 : ℕ) P) := fun j => by
    have := (h j).1
    simp only [ev_lf_mul, show (j : ℤ) - -1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring] at this
    linear_combination this
  have h2 : ∀ k j : ℕ, (X : PowerSeries ℤ) ^ k ∣ ev j Q - X ^ (s * j) * ev j P := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [h1 j, pow_succ, mul_comm (X ^ k)]
      refine mul_dvd_mul ?_ (ih (j + 1))
      exact dvd_neg.2 ((dvd_pow_self X (by omega)).mul_left _)
  have h3 : ∀ j : ℕ, ev j Q = X ^ (s * j) * ev j P := fun j =>
    sub_eq_zero.1 (eq_zero_of_forall_dvd fun k => h2 k j)
  refine fun j => ⟨h3 j, ?_⟩
  induction j with
  | zero => have := h3 0; simp at this ⊢; exact this.symm
  | succ j ih =>
    have := (h (j + 1)).2
    simp only [ev_lf_mul, show -((j + 1 : ℕ) : ℤ) - -1 = -j by push_cast; ring] at this
    rw [ih] at this
    linear_combination this

/-- The factor `(1 + X^(b + s(m-1)) x^a) / (1 - X^(sm) x^a)`. -/
noncomputable def hf (b s : ℕ) (a : ℤ) (m : ℕ) : PowerSeries A1 :=
  lf a 1 (b + s * (m - 1)) * inv1 (lf a (-1) (s * m))

section

variable {b s : ℕ} (hb : 1 ≤ b) (hs : 1 ≤ s)
include hb hs

theorem le_num (m : ℕ) (hm : 1 ≤ m) : m ≤ b + s * (m - 1) := by
  have := Nat.le_mul_of_pos_left (m - 1) hs
  omega

theorem unip_hf (a : ℤ) : Unip (hf b s a) :=
  (unip_lf a 1 (le_num hb hs)).mul
    (unip_lf a (-1) fun m _ => Nat.le_mul_of_pos_left m hs).inv

/-- The one-variable factor `F`. -/
noncomputable def F1 (b s : ℕ) : PowerSeries A1 :=
  infProd (hf b s 1) * infProd (hf b s (-1))

/-- The products `P` and `Q` of the two half products, one of them shifted by one index. -/
theorem sh_products :
    Sh s (infProd (fun m => hf b s 1 (m + 1)) * infProd (hf b s (-1)))
      (infProd (hf b s 1) * infProd (fun m => hf b s (-1) (m + 1))) := by
  have hsh : ∀ a, Unip fun m => hf b s a (m + 1) := fun a m _ =>
    (pow_dvd_pow _ (Nat.le_succ m)).trans (unip_hf hb hs a (m + 1) (by omega))
  have hfin : ∀ K : ℕ, Sh s
      ((∏ m ∈ Icc 1 K, hf b s 1 (m + 1)) * ∏ m ∈ Icc 1 K, hf b s (-1) m)
      ((∏ m ∈ Icc 1 K, hf b s 1 m) * ∏ m ∈ Icc 1 K, hf b s (-1) (m + 1)) := by
    intro K
    induction K with
    | zero =>
      have h1 : ∀ t : ℤ, ev t 1 = if t = 0 then 1 else 0 := fun t => by
        ext n
        rw [coeff_ev, PowerSeries.coeff_one]
        split_ifs with h h' h'
        · subst h'; simp [← mo_zero_one, coeff_mo, h]
        · simp [← mo_zero_one, coeff_mo, Ne.symm h']
        · subst h'; simp [PowerSeries.coeff_one, h]
        · simp
      intro j
      rcases j with _ | j
      · simp
      · simp [h1, show ((j : ℤ) + 1 = 0) = False by simp; omega,
          show (-1 + -(j : ℤ) = 0) = False by simp; omega]
    | succ K ih =>
      simp only [Finset.prod_Icc_succ_top (show 1 ≤ K + 1 by omega)]
      have e1 : b + s * (K + 1 + 1 - 1) = b + s * (K + 1 - 1) + s := by
        simp only [Nat.add_sub_cancel]; ring
      have e2 : s * (K + 1 + 1) = s * (K + 1) + s := by ring
      have hd : 1 ≤ s * (K + 1) := Nat.succ_le_of_lt (by positivity)
      have c1 : ∀ (a : ℤ) (n : ℕ), 1 ≤ n → inv1 (lf a (-1) n) * lf a (-1) n = 1 :=
        fun a n hn => inv1_mul_self (constantCoeff_lf a _ hn)
      refine Sh.of_mul_pos (c := -1) hd (Sh.of_mul_neg (c := -1) hd ?_)
      have := (ih.mul_pos 1 (b + s * (K + 1 - 1))).mul_neg 1 (b + s * (K + 1 - 1))
      convert this using 1
      · rw [hf, hf, e1, e2]
        linear_combination (exp := 1) (lf 1 1 (b + s * (K + 1 - 1) + s) *
          lf (-1) 1 (b + s * (K + 1 - 1)) * (∏ m ∈ Icc 1 K, hf b s 1 (m + 1)) *
          (∏ m ∈ Icc 1 K, hf b s (-1) m)) *
          (inv1 (lf (-1) (-1) (s * (K + 1))) * lf (-1) (-1) (s * (K + 1)) *
            c1 1 (s * (K + 1) + s) (by omega) + c1 (-1) _ hd)
      · rw [hf, hf, e1, e2]
        linear_combination (exp := 1) (lf 1 1 (b + s * (K + 1 - 1)) *
          lf (-1) 1 (b + s * (K + 1 - 1) + s) * (∏ m ∈ Icc 1 K, hf b s 1 m) *
          (∏ m ∈ Icc 1 K, hf b s (-1) (m + 1))) *
          (inv1 (lf (-1) (-1) (s * (K + 1) + s)) * lf (-1) (-1) (s * (K + 1) + s) *
            c1 1 _ hd + c1 (-1) (s * (K + 1) + s) (by omega))
  intro j
  have hQ := fun n => dvd_mul_sub_mul ((hsh 1).dvd_infProd (le_refl n))
    ((unip_hf hb hs (-1)).dvd_infProd (le_refl n))
  have hP := fun n => dvd_mul_sub_mul ((unip_hf hb hs 1).dvd_infProd (le_refl n))
    ((hsh (-1)).dvd_infProd (le_refl n))
  constructor
  · refine eq_of_forall_dvd fun n => ?_
    have h1 := ev_congr (t := j) (hQ n)
    have h2 := (ev_congr (t := j) (hP n)).mul_left (X ^ (s * j))
    have h3 := (hfin n j).1
    have := dvd_sub h1 h2
    convert this using 1
    rw [h3]; ring
  · refine eq_of_forall_dvd fun n => ?_
    have h1 := ev_congr (t := -j) (hP n)
    have h2 := (ev_congr (t := -j) (hQ n)).mul_left (X ^ (s * j))
    have h3 := (hfin n j).2
    have := dvd_sub h1 h2
    convert this using 1
    rw [h3]; ring

/-- The two relations that the shift gives for the coefficients of `F`, with one auxiliary
sequence `p`. -/
theorem F1_relations : ∃ p : ℕ → PowerSeries ℤ, ∀ j : ℕ,
    (p j + X ^ b * p (j + 1) = ev j (F1 b s) - X ^ s * ev (j + 1 : ℕ) (F1 b s)) ∧
    (X ^ (s * (j + 1)) * p (j + 1) + X ^ b * (X ^ (s * j) * p j) =
      ev (j + 1 : ℕ) (F1 b s) - X ^ s * ev j (F1 b s)) := by
  set P := infProd (hf b s 1) * infProd (fun m => hf b s (-1) (m + 1)) with hP
  set Q := infProd (fun m => hf b s 1 (m + 1)) * infProd (hf b s (-1)) with hQ
  have hsh : Sh s Q P := sh_products hb hs
  have c1 : ∀ a : ℤ, inv1 (lf a (-1) s) * lf a (-1) s = 1 :=
    fun a => inv1_mul_self (constantCoeff_lf a _ hs)
  have e1 : ∀ a, hf b s a 1 = lf a 1 b * inv1 (lf a (-1) s) := fun a => by simp [hf]
  have k1 : lf (-1) 1 b * P = lf (-1) (-1) s * F1 b s := by
    rw [F1, hP, ← infProd_shift (unip_hf hb hs (-1)), e1]
    linear_combination (-(lf (-1) 1 b) * infProd (hf b s 1) *
      infProd (fun m => hf b s (-1) (m + 1))) * c1 (-1)
  have k2 : lf 1 1 b * Q = lf 1 (-1) s * F1 b s := by
    rw [F1, hQ, ← infProd_shift (unip_hf hb hs 1), e1]
    linear_combination (-(lf 1 1 b) * infProd (hf b s (-1)) *
      infProd (fun m => hf b s 1 (m + 1))) * c1 1
  refine ⟨fun j => ev j P, fun j => ⟨?_, ?_⟩⟩
  · have := congrArg (ev j) k1
    simp only [ev_lf_mul, show (j : ℤ) - -1 = ((j + 1 : ℕ) : ℤ) by push_cast; ring, map_one,
      map_neg] at this
    linear_combination this
  · have := congrArg (ev (j + 1 : ℕ)) k2
    simp only [ev_lf_mul, show ((j + 1 : ℕ) : ℤ) - 1 = j by push_cast; ring, map_one,
      map_neg] at this
    linear_combination this - X ^ b * (hsh j).1 - (hsh (j + 1)).1

end

end OpenSuperstringRowOddColumnGap
