/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.LowCoeff
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Formal infinite products

Rules for `infProd f` when `f m - 1` is divisible by `X ^ m` for every `m ≥ 1`: the partial products have
the same low coefficients, and the infinite product respects products, inverses, powers and ring maps.
The file also turns a finite product `∏ g (n i)` into an infinite product with counted exponents.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

section general

variable {R : Type*} [CommRing R]

/-- The convergence condition used for every infinite product in this package. -/
def Unip (f : ℕ → PowerSeries R) : Prop := ∀ m, 1 ≤ m → (X : PowerSeries R) ^ m ∣ f m - 1

/-- Uniqueness of limits. -/
theorem eq_of_forall_dvd {f g : PowerSeries R} (h : ∀ n, (X : PowerSeries R) ^ (n + 1) ∣ f - g) :
    f = g := by
  ext n
  have := (PowerSeries.X_pow_dvd_iff.1 (h n)) n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at this

/-- Congruences modulo a fixed element multiply. -/
theorem dvd_mul_sub_mul {S : Type*} [CommRing S] {d a b a' b' : S} (h : d ∣ a - b) (h' : d ∣ a' - b') :
    d ∣ a * a' - b * b' := by
  have : a * a' - b * b' = a * (a' - b') + (a - b) * b' := by ring
  rw [this]
  exact dvd_add (h'.mul_left _) (h.mul_right _)

theorem coeff_eq_of_dvd {f g : PowerSeries R} {n i : ℕ} (h : (X : PowerSeries R) ^ n ∣ f - g)
    (hi : i < n) : coeff i f = coeff i g := by
  have := (PowerSeries.X_pow_dvd_iff.1 h) i hi
  rwa [map_sub, sub_eq_zero] at this

theorem dvd_of_coeff_eq {f g : PowerSeries R} {n : ℕ} (h : ∀ i < n, coeff i f = coeff i g) :
    (X : PowerSeries R) ^ n ∣ f - g :=
  PowerSeries.X_pow_dvd_iff.2 fun i hi => by rw [map_sub, h i hi, sub_self]

/-- Stability of partial products. -/
theorem Unip.dvd_prod {f : ℕ → PowerSeries R} (hf : Unip f) {n K : ℕ} (h : n ≤ K) :
    (X : PowerSeries R) ^ (n + 1) ∣ ∏ m ∈ Icc 1 K, f m - ∏ m ∈ Icc 1 n, f m := by
  induction K, h using Nat.le_induction with
  | base => simp
  | succ K hK ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    have h1 : (X : PowerSeries R) ^ (n + 1) ∣ f (K + 1) - 1 :=
      (pow_dvd_pow _ (by omega)).trans (hf (K + 1) (by omega))
    simpa using dvd_mul_sub_mul ih h1

theorem Unip.dvd_infProd {f : ℕ → PowerSeries R} (hf : Unip f) {n K : ℕ} (h : n ≤ K) :
    (X : PowerSeries R) ^ (n + 1) ∣ infProd f - ∏ m ∈ Icc 1 K, f m := by
  refine dvd_of_coeff_eq fun i hi => ?_
  rw [infProd, PowerSeries.coeff_mk]
  exact (coeff_eq_of_dvd (hf.dvd_prod (show i ≤ K by omega)) (Nat.lt_succ_self i)).symm

/-- The general form of `partial_products_stable`. -/
theorem Unip.coeff_prod {f : ℕ → PowerSeries R} (hf : Unip f) {n K : ℕ} (h : n ≤ K) :
    coeff n (∏ m ∈ Icc 1 K, f m) = coeff n (infProd f) :=
  (coeff_eq_of_dvd (hf.dvd_infProd h) (Nat.lt_succ_self n)).symm

theorem Unip.infProd_eq {f : ℕ → PowerSeries R} (hf : Unip f) {g : PowerSeries R}
    (hg : ∀ n, (X : PowerSeries R) ^ (n + 1) ∣ g - ∏ m ∈ Icc 1 n, f m) : infProd f = g :=
  eq_of_forall_dvd fun n => by
    have := dvd_sub (hf.dvd_infProd (le_refl n)) (hg n)
    simpa using this

theorem infProd_congr {f g : ℕ → PowerSeries R} (h : ∀ m, 1 ≤ m → f m = g m) :
    infProd f = infProd g := by
  ext n
  rw [infProd, infProd, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    Finset.prod_congr rfl fun m hm => h m (Finset.mem_Icc.1 hm).1]

theorem Unip.mul {f g : ℕ → PowerSeries R} (hf : Unip f) (hg : Unip g) :
    Unip fun m => f m * g m := fun m hm => by
  simpa using dvd_mul_sub_mul (hf m hm) (hg m hm)

theorem unip_one : Unip fun _ => (1 : PowerSeries R) := fun m _ => by simp

theorem Unip.pow {f : ℕ → PowerSeries R} (hf : Unip f) (a : ℕ → ℕ) :
    Unip fun m => f m ^ a m := fun m hm => by
  simpa using (hf m hm).trans (sub_dvd_pow_sub_pow (f m) 1 (a m))

theorem Unip.prod {ι : Type*} (s : Finset ι) {f : ι → ℕ → PowerSeries R}
    (hf : ∀ i ∈ s, Unip (f i)) : Unip fun m => ∏ i ∈ s, f i m := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using unip_one
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi => hf i (mem_insert_of_mem hi))

theorem constantCoeff_of_dvd {f : PowerSeries R} {m : ℕ} (hm : 1 ≤ m) (h : X ^ m ∣ f - 1) :
    constantCoeff f = 1 := by
  have := coeff_eq_of_dvd h hm
  simpa using this

theorem mul_inv1_self {f : PowerSeries R} (h : constantCoeff f = 1) : f * inv1 f = 1 := by
  rw [mul_comm, inv1_mul_self h]

theorem Unip.inv {f : ℕ → PowerSeries R} (hf : Unip f) : Unip fun m => inv1 (f m) := fun m hm => by
  have h := inv1_mul_self (constantCoeff_of_dvd hm (hf m hm))
  have : inv1 (f m) - 1 = -(inv1 (f m) * (f m - 1)) := by linear_combination h
  rw [this]
  exact (dvd_neg.2 ((hf m hm).mul_left _))

theorem infProd_mul {f g : ℕ → PowerSeries R} (hf : Unip f) (hg : Unip g) :
    infProd (fun m => f m * g m) = infProd f * infProd g :=
  (hf.mul hg).infProd_eq fun n => by
    rw [Finset.prod_mul_distrib]
    exact dvd_mul_sub_mul (hf.dvd_infProd le_rfl) (hg.dvd_infProd le_rfl)

theorem infProd_one : infProd (fun _ => (1 : PowerSeries R)) = 1 :=
  unip_one.infProd_eq fun n => by simp

theorem infProd_prod {ι : Type*} (s : Finset ι) {f : ι → ℕ → PowerSeries R}
    (hf : ∀ i ∈ s, Unip (f i)) :
    infProd (fun m => ∏ i ∈ s, f i m) = ∏ i ∈ s, infProd (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using infProd_one
  | insert a s ha ih =>
    have h1 : ∀ i ∈ s, Unip (f i) := fun i hi => hf i (mem_insert_of_mem hi)
    simp only [Finset.prod_insert ha]
    rw [infProd_mul (hf a (mem_insert_self a s)) (Unip.prod s h1), ih h1]

theorem infProd_const_pow {f : ℕ → PowerSeries R} (hf : Unip f) (n : ℕ) :
    infProd (fun m => f m ^ n) = infProd f ^ n := by
  have := infProd_prod (Finset.range n) (f := fun _ => f) fun _ _ => hf
  simpa using this

theorem constantCoeff_infProd (f : ℕ → PowerSeries R) : constantCoeff (infProd f) = 1 := by
  simpa using coeff_zero_infProd f

theorem infProd_inv1 {f : ℕ → PowerSeries R} (hf : Unip f) :
    infProd (fun m => inv1 (f m)) = inv1 (infProd f) := by
  have h1 : infProd (fun m => inv1 (f m)) * infProd f = 1 := by
    rw [← infProd_mul hf.inv hf, ← infProd_one]
    exact infProd_congr fun m hm => inv1_mul_self (constantCoeff_of_dvd hm (hf m hm))
  have h2 := mul_inv1_self (constantCoeff_infProd f)
  calc _ = infProd (fun m => inv1 (f m)) * (infProd f * inv1 (infProd f)) := by rw [h2, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

/-- Coefficientwise ring maps commute with the infinite product. -/
theorem map_infProd {S : Type*} [CommRing S] (φ : R →+* S) (f : ℕ → PowerSeries R) :
    PowerSeries.map φ (infProd f) = infProd fun m => PowerSeries.map φ (f m) := by
  ext n
  rw [PowerSeries.coeff_map, infProd, infProd, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ← map_prod, PowerSeries.coeff_map]

/-- Index shift, for the telescoping in Step 1.2 of the written proof. -/
theorem infProd_shift {f : ℕ → PowerSeries R} (hf : Unip f) :
    f 1 * infProd (fun m => f (m + 1)) = infProd f := by
  have hs : Unip fun m => f (m + 1) := fun m _ =>
    (pow_dvd_pow _ (Nat.le_succ m)).trans (hf (m + 1) (by omega))
  refine (hf.infProd_eq fun n => ?_).symm
  have h1 : ∀ n, f 1 * ∏ m ∈ Icc 1 n, f (m + 1) = ∏ m ∈ Icc 1 (n + 1), f m := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ih,
        Finset.prod_Icc_succ_top (show 1 ≤ n + 1 + 1 by omega)]
  have h2 : (X : PowerSeries R) ^ (n + 1) ∣
      f 1 * infProd (fun m => f (m + 1)) - ∏ m ∈ Icc 1 (n + 1), f m := by
    rw [← h1 n]
    exact dvd_mul_sub_mul (by simp) (hs.dvd_infProd le_rfl)
  have := dvd_add h2 (hf.dvd_prod (Nat.le_succ n))
  simpa using this

theorem Unip.map {S : Type*} [CommRing S] (φ : R →+* S) {f : ℕ → PowerSeries R} (hf : Unip f) :
    Unip fun m => PowerSeries.map φ (f m) := fun m hm => by
  simpa using map_dvd (PowerSeries.map φ) (hf m hm)

/-- The substitution `X ↦ X ^ 2`, used to treat both sectors with one variable. -/
noncomputable def dbl : PowerSeries R →ₐ[R] PowerSeries R := PowerSeries.expand 2 two_ne_zero

theorem dbl_X : dbl (X : PowerSeries R) = X ^ 2 := PowerSeries.expand_X _ _

theorem coeff_dbl (f : PowerSeries R) (n : ℕ) : coeff (2 * n) (dbl f) = coeff n f :=
  PowerSeries.coeff_expand_mul _ _ _ _

theorem Unip.dbl {f : ℕ → PowerSeries R} (hf : Unip f) :
    Unip fun m => OpenSuperstringRowOddColumnGap.dbl (f m) := fun m hm => by
  have := map_dvd (OpenSuperstringRowOddColumnGap.dbl (R := R)) (hf m hm)
  rw [map_pow, dbl_X, ← pow_mul, map_sub, map_one] at this
  exact (pow_dvd_pow _ (by omega)).trans this

theorem dbl_infProd {f : ℕ → PowerSeries R} (hf : Unip f) :
    dbl (infProd f) = infProd fun m => dbl (f m) :=
  (hf.dbl.infProd_eq fun n => by
    have := map_dvd (dbl (R := R)) (hf.dvd_infProd (le_refl n))
    rw [map_pow, dbl_X, ← pow_mul, map_sub, map_prod] at this
    exact (pow_dvd_pow _ (by omega)).trans this).symm

theorem map_inv1 {S : Type*} [CommRing S] (φ : PowerSeries R →+* PowerSeries S) {f : PowerSeries R}
    (hf : constantCoeff f = 1) (h : constantCoeff (φ f) = 1) : φ (inv1 f) = inv1 (φ f) := by
  have h1 : φ (inv1 f) * φ f = 1 := by rw [← map_mul, inv1_mul_self hf, map_one]
  calc _ = φ (inv1 f) * (φ f * inv1 (φ f)) := by rw [mul_inv1_self h, mul_one]
    _ = _ := by rw [← mul_assoc, h1, one_mul]

theorem inv1_unique {f g : PowerSeries R} (hf : constantCoeff f = 1) (h : g * f = 1) :
    g = inv1 f := by
  calc g = g * (f * inv1 f) := by rw [mul_inv1_self hf, mul_one]
    _ = _ := by rw [← mul_assoc, h, one_mul]

theorem unip_add_X {c : ℕ → R} {e : ℕ → ℕ} (he : ∀ m, 1 ≤ m → m ≤ e m) :
    Unip fun m => 1 + PowerSeries.C (c m) * X ^ e m := fun m hm => by
  simpa using (pow_dvd_pow (X : PowerSeries R) (he m hm)).mul_left (PowerSeries.C (c m))

/-- A finite product of factors with exponents `n i` is an infinite product with the exponents
counted. -/
theorem prod_eq_infProd {ι : Type*} (s : Finset ι) (n : ι → ℕ) (hn : ∀ i ∈ s, 1 ≤ n i)
    {g : ℕ → PowerSeries R} (hg : Unip g) :
    ∏ i ∈ s, g (n i) = infProd fun m => g m ^ (s.filter fun i => n i = m).card := by
  classical
  have h1 : ∀ i ∈ s, Unip fun m => if n i = m then g m else 1 := fun i _ m hm => by
    change _ ∣ (if n i = m then g m else 1) - 1
    split_ifs with h
    · exact hg m hm
    · simp
  have h2 : ∀ i ∈ s, infProd (fun m => if n i = m then g m else 1) = g (n i) := fun i hi =>
    (h1 i hi).infProd_eq fun k => by
      rw [Finset.prod_ite_eq]
      split_ifs with h
      · simp
      · have : k + 1 ≤ n i := by
          have := hn i hi
          rw [Finset.mem_Icc] at h; omega
        exact (pow_dvd_pow _ this).trans (hg (n i) (hn i hi))
  rw [← Finset.prod_congr rfl h2, ← infProd_prod s h1]
  refine infProd_congr fun m _ => ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

end general

end OpenSuperstringRowOddColumnGap
