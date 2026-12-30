/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.Separate
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Tactic.FieldSimp

/-!
# The determinant formulas for the multiplicity series

The Neveu-Schwarz series and twice the Ramond series are separated products. The coefficients of the
one-variable factors times the column polynomials of the Weyl denominator telescope to a closed form. The two sectors
have the same closed form up to a factor that does not depend on the entry and the substitution `q = u²`.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

noncomputable section

variable {r : ℕ}

/-- A one-variable series placed in the coordinate `a`, with `x = y²`. -/
def pa (a : Fin r) : PowerSeries A1 →+* PowerSeries (T r) :=
  (PowerSeries.map (ia a)).comp (PowerSeries.map dx)

theorem pa_lf (a : Fin r) (t c : ℤ) (k : ℕ) :
    pa a (lf t c k) = 1 + PowerSeries.monomial k (c • e (Pi.single a (2 * t))) := by
  have h : ia a (dx (mo t c)) = c • e (Pi.single a (2 * t)) := by
    rw [dx_mo, ia_mo, e, AddMonoidAlgebra.smul_single]; simp
  rw [pa, RingHom.comp_apply, lf]
  simp only [map_add, map_one, map_mul, map_pow, PowerSeries.map_X, PowerSeries.map_C, h]
  rw [PowerSeries.X_pow_eq, ← PowerSeries.monomial_zero_eq_C_apply,
    PowerSeries.monomial_mul_monomial, zero_add, mul_one]

theorem const_pa_lf (a : Fin r) (t c : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    constantCoeff (pa a (lf t c k)) = 1 := by
  rw [pa_lf]
  simpa using coeff_zero_one_add_monomial (show k ≠ 0 by omega) (c • e (Pi.single a (2 * t)))

theorem vdet_eq (r k : ℕ) (c : ℤ) : vdet r k c =
    (1 + PowerSeries.C (c : T r) * X ^ k) * ∏ a, (pa a (lf 1 c k) * pa a (lf (-1) c k)) := by
  rw [vdet, Fintype.prod_option, Fintype.prod_prod_type]
  congr 1
  · rw [vw, e_zero, PowerSeries.monomial_eq_C_mul_X_pow]
    simp
  · refine Finset.prod_congr rfl fun a _ => ?_
    simp [pa_lf, vw]

theorem inv1_mul {R : Type*} [CommRing R] {f g : PowerSeries R} (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) : inv1 (f * g) = inv1 f * inv1 g :=
  (inv1_unique (by rw [map_mul, hf, hg, one_mul]) (by
    linear_combination inv1 g * g * inv1_mul_self hf + inv1_mul_self hg)).symm

theorem inv1_prod {R ι : Type*} [CommRing R] (s : Finset ι) {f : ι → PowerSeries R}
    (hf : ∀ i ∈ s, constantCoeff (f i) = 1) : inv1 (∏ i ∈ s, f i) = ∏ i ∈ s, inv1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (inv1_unique (by simp) (by simp)).symm
  | insert a s ha ih =>
    have h1 : ∀ i ∈ s, constantCoeff (f i) = 1 := fun i hi => hf i (mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      inv1_mul (hf a (mem_insert_self a s)) (by rw [map_prod, Finset.prod_eq_one h1]), ih h1]

theorem pa_hf (a : Fin r) {b s : ℕ} (hs : 1 ≤ s) (t : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    pa a (hf b s t m) = pa a (lf t 1 (b + s * (m - 1))) * inv1 (pa a (lf t (-1) (s * m))) := by
  have h : 1 ≤ s * m := Nat.mul_pos hs hm
  rw [hf, map_mul, map_inv1 (pa a) (constantCoeff_lf _ _ h) (const_pa_lf a _ _ h)]

/-- The part of a determinant that belongs to the eigenvalue `1` cancels. -/
theorem factor_eq {b s : ℕ} (hs : 1 ≤ s) {m : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) :
    (1 - X ^ (s * m)) * inv1 (vdet r (s * m) (-1)) *
      (vdet r (b + s * (m - 1)) 1 * inv1 (1 + X ^ (b + s * (m - 1)))) =
      ∏ a : Fin r, pa a (hf b s 1 m * hf b s (-1) m) := by
  have h : 1 ≤ s * m := Nat.mul_pos hs hm
  have h' : 1 ≤ b + s * (m - 1) := by omega
  have c1 : constantCoeff (1 - X ^ (s * m) : PowerSeries (T r)) = 1 := by
    simp [(show s * m ≠ 0 by omega)]
  have c2 : constantCoeff (1 + X ^ (b + s * (m - 1)) : PowerSeries (T r)) = 1 := by
    rw [map_add, map_one, map_pow, PowerSeries.constantCoeff_X,
      zero_pow (show b + s * (m - 1) ≠ 0 by omega), add_zero]
  have c3 : ∀ a : Fin r, constantCoeff (pa a (lf 1 (-1) (s * m)) * pa a (lf (-1) (-1) (s * m))) =
      1 := fun a => by rw [map_mul, const_pa_lf _ _ _ h, const_pa_lf _ _ _ h, one_mul]
  rw [vdet_eq, vdet_eq]
  have e1 : (1 + PowerSeries.C (((-1 : ℤ)) : T r) * X ^ (s * m)) = 1 - X ^ (s * m) := by
    simp [sub_eq_add_neg]
  have e2 : (1 + PowerSeries.C (((1 : ℤ)) : T r) * X ^ (b + s * (m - 1))) =
      1 + X ^ (b + s * (m - 1)) := by simp
  rw [e1, e2, inv1_mul c1 (by rw [map_prod, Finset.prod_eq_one fun a _ => c3 a]),
    inv1_prod _ fun a _ => c3 a]
  have e3 : ∀ a : Fin r, pa a (hf b s 1 m * hf b s (-1) m) =
      inv1 (pa a (lf 1 (-1) (s * m)) * pa a (lf (-1) (-1) (s * m))) *
        (pa a (lf 1 1 (b + s * (m - 1))) * pa a (lf (-1) 1 (b + s * (m - 1)))) := fun a => by
    rw [map_mul, pa_hf a hs _ hm, pa_hf a hs _ hm,
      inv1_mul (const_pa_lf _ _ _ h) (const_pa_lf _ _ _ h)]
    ring
  have e4 : ∏ a : Fin r, pa a (hf b s 1 m * hf b s (-1) m) =
      (∏ a : Fin r, inv1 (pa a (lf 1 (-1) (s * m)) * pa a (lf (-1) (-1) (s * m)))) *
        ∏ a : Fin r, (pa a (lf 1 1 (b + s * (m - 1))) * pa a (lf (-1) 1 (b + s * (m - 1)))) := by
    rw [Finset.prod_congr rfl fun a _ => e3 a]
    exact Finset.prod_mul_distrib
  rw [e4]
  linear_combination ((∏ a : Fin r, inv1 (pa a (lf 1 (-1) (s * m)) * pa a (lf (-1) (-1) (s * m)))) *
    ∏ a : Fin r, (pa a (lf 1 1 (b + s * (m - 1))) * pa a (lf (-1) 1 (b + s * (m - 1))))) *
    ((1 + X ^ (b + s * (m - 1))) * inv1 (1 + X ^ (b + s * (m - 1))) * mul_inv1_self c1 +
      mul_inv1_self c2)

theorem unip_pa_hf (a : Fin r) {b s : ℕ} (hb : 1 ≤ b) (hs : 1 ≤ s) :
    Unip fun m => pa a (hf b s 1 m * hf b s (-1) m) :=
  (((unip_hf hb hs 1).mul (unip_hf hb hs (-1))).map dx).map (ia a)

theorem infProd_pa (a : Fin r) {b s : ℕ} (hb : 1 ≤ b) (hs : 1 ≤ s) :
    infProd (fun m => pa a (hf b s 1 m * hf b s (-1) m)) = pa a (F1 b s) := by
  rw [F1, ← infProd_mul (unip_hf hb hs 1) (unip_hf hb hs (-1)), pa, RingHom.comp_apply,
    map_infProd, map_infProd]
  rfl

/-- The one-variable factor of the Neveu-Schwarz series. -/
def gNS : PowerSeries A1 := PowerSeries.map dx (F1 1 2)

/-- The one-variable factor of twice the Ramond series, with the spinor factor. -/
def gR : PowerSeries A1 := PowerSeries.C (mo 1 1 + mo (-1) 1) * PowerSeries.map dx (F1 1 1)

theorem nsFactor_eq (r : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    nsFactor r m = ∏ a : Fin r, pa a (hf 1 2 1 m * hf 1 2 (-1) m) := by
  rw [← factor_eq (by norm_num) hm le_rfl, nsFactor, show 1 + 2 * (m - 1) = 2 * m - 1 by omega]

theorem rFactor_eq (r : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    rFactor r m = ∏ a : Fin r, pa a (hf 1 1 1 m * hf 1 1 (-1) m) := by
  rw [← factor_eq le_rfl hm le_rfl, rFactor, show 1 + 1 * (m - 1) = m by omega, one_mul]
  ring

theorem unip_congr {R : Type*} [CommRing R] {f g : ℕ → PowerSeries R} (h : ∀ m, 1 ≤ m → f m = g m)
    (hg : Unip g) : Unip f := fun m hm => by rw [h m hm]; exact hg m hm

theorem unip_nsFactor (r : ℕ) : Unip (nsFactor r) :=
  unip_congr (fun _ hm => nsFactor_eq r hm)
    (Unip.prod _ fun a _ => unip_pa_hf a le_rfl (by norm_num))

theorem unip_rFactor (r : ℕ) : Unip (rFactor r) :=
  unip_congr (fun _ hm => rFactor_eq r hm) (Unip.prod _ fun a _ => unip_pa_hf a le_rfl le_rfl)

/-- The complete variable separation of Step 1.1. -/
theorem ZNS_eq (r : ℕ) : ZNS r = ∏ a : Fin r, PowerSeries.map (ia a) gNS := by
  rw [ZNS, infProd_congr fun m hm => nsFactor_eq r hm,
    infProd_prod _ fun a _ => unip_pa_hf a le_rfl (by norm_num)]
  exact Finset.prod_congr rfl fun a _ => infProd_pa a le_rfl (by norm_num)

/-- Equation (10) of the written proof, in separated form. -/
theorem ZR2_eq (r : ℕ) : ZR2 r = ∏ a : Fin r, PowerSeries.map (ia a) gR := by
  rw [ZR2, infProd_congr fun m hm => rFactor_eq r hm,
    infProd_prod _ fun a _ => unip_pa_hf a le_rfl le_rfl, spinor, map_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [infProd_pa a le_rfl le_rfl, gR, map_mul, PowerSeries.map_C, map_add (ia a), ia_mo_one, ia_mo_one,
    map_add]
  rfl

/-! ## Coefficients of the one-variable factors -/

theorem ev_dx (t : ℤ) (g : PowerSeries A1) : ev (2 * t) (PowerSeries.map dx g) = ev t g := by
  ext n
  rw [coeff_ev, coeff_ev, PowerSeries.coeff_map]
  exact Finsupp.mapDomain_apply_of_injective (f := fun a : ℤ => 2 * a)
    (mul_right_injective₀ two_ne_zero) (coeff n g).coeff t

theorem ev_dx_odd (t : ℤ) (g : PowerSeries A1) : ev (2 * t + 1) (PowerSeries.map dx g) = 0 := by
  ext n
  rw [coeff_ev, PowerSeries.coeff_map, map_zero]
  refine Finsupp.mapDomain_of_notMem_range (f := fun a : ℤ => 2 * a) (coeff n g).coeff (2 * t + 1) ?_
  rintro ⟨a, ha⟩
  simp only at ha
  omega

theorem ev_gNS (t : ℤ) : ev (2 * t) gNS = ev t (F1 1 2) := ev_dx _ _

theorem ev_gR (t : ℤ) : ev (2 * t + 1) gR = ev (t + 1) (F1 1 1) + ev t (F1 1 1) := by
  rw [gR, map_add, add_mul, ev_add, ev_mo_mul, ev_mo_mul, map_one, one_mul, one_mul,
    show 2 * t + 1 - 1 = 2 * t by ring, show 2 * t + 1 - -1 = 2 * (t + 1) by ring, ev_dx, ev_dx,
    add_comm]

theorem ev_gNS_odd (t : ℤ) : ev (2 * t + 1) gNS = 0 := ev_dx_odd _ _

theorem ev_gR_even (t : ℤ) : ev (2 * t) gR = 0 := by
  rw [gR, map_add, add_mul, ev_add, ev_mo_mul, ev_mo_mul,
    show 2 * t - 1 = 2 * (t - 1) + 1 by ring, show 2 * t - -1 = 2 * t + 1 by ring, ev_dx_odd,
    ev_dx_odd]
  simp

theorem ev_neg_gNS (t : ℤ) : ev (-t) gNS = ev t gNS := by
  rcases Int.even_or_odd' t with ⟨k, rfl | rfl⟩
  · rw [show -(2 * k) = 2 * -k by ring, ev_gNS, ev_gNS, ev_neg_F1 (by norm_num)]
  · rw [show -(2 * k + 1) = 2 * (-k - 1) + 1 by ring, ev_gNS_odd, ev_gNS_odd]

theorem ev_neg_gR (t : ℤ) : ev (-t) gR = ev t gR := by
  rcases Int.even_or_odd' t with ⟨k, rfl | rfl⟩
  · rw [show -(2 * k) = 2 * -k by ring, ev_gR_even, ev_gR_even]
  · rw [show -(2 * k + 1) = 2 * (-k - 1) + 1 by ring, ev_gR, ev_gR,
      show -k - 1 + 1 = -k by ring, show -k - 1 = -(k + 1) by ring, ev_neg_F1 le_rfl,
      ev_neg_F1 le_rfl, add_comm]

/-- The field in which the closed forms are compared. -/
abbrev KK : Type := FractionRing (PowerSeries ℤ)

/-- The variable in the field. -/
def uu : KK := algebraMap (PowerSeries ℤ) KK X

theorem algX : algebraMap (PowerSeries ℤ) KK X = uu := rfl

theorem uu_ne : uu ≠ 0 := by
  rw [uu, Ne, FaithfulSMul.algebraMap_eq_zero_iff]
  exact PowerSeries.X_ne_zero

theorem one_add_uu_pow (n : ℕ) : 1 + uu ^ n ≠ 0 := by
  have := (FaithfulSMul.algebraMap_eq_zero_iff (PowerSeries ℤ) KK).not.2 (one_add_X_pow_ne_zero n)
  simpa [uu] using this

theorem one_add_uu_zpow (n : ℤ) : 1 + uu ^ n ≠ 0 := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · exact_mod_cast one_add_uu_pow k
  · have h := one_add_uu_pow k
    rw [zpow_neg, zpow_natCast]
    have h0 := pow_ne_zero k uu_ne
    intro h1
    apply h
    field_simp at h1
    linear_combination h1

/-- The function `h(n) = 1 / (1 + u^n)` of Step 1.2. -/
def hh (n : ℤ) : KK := (1 + uu ^ n)⁻¹

theorem hh_neg (n : ℤ) : hh (-n) = 1 - hh n := by
  have h0 := one_add_uu_zpow n
  have h1 := one_add_uu_zpow (-n)
  have h2 := zpow_ne_zero n uu_ne
  rw [zpow_neg] at h1
  rw [hh, hh, zpow_neg]
  have h3 : uu ^ n + 1 ≠ 0 := by rwa [add_comm]
  field_simp
  ring

/-- Equation (4) of the written proof. -/
theorem gNS_closed (k : ℤ) : algebraMap (PowerSeries ℤ) KK (ev (2 * k) gNS) =
    algebraMap _ KK (tot (F1 1 2)) * (hh (2 * k + 1) - hh (2 * k - 1)) := by
  have hpos : ∀ n : ℕ, algebraMap (PowerSeries ℤ) KK (ev (n : ℤ) (F1 1 2)) =
      algebraMap _ KK (tot (F1 1 2)) * (hh (2 * n + 1) - hh (2 * n - 1)) := by
    intro n
    rcases n with _ | n
    · have h := congrArg (algebraMap (PowerSeries ℤ) KK) ns_values.1
      simp only [map_mul, map_add, map_sub, map_one, algX] at h
      have h1 := one_add_uu_pow 1
      have h2 := uu_ne
      rw [pow_one] at h1
      have h3 : hh (-1) = 1 - hh 1 := hh_neg 1
      simp only [Nat.cast_zero, mul_zero, zero_add, zero_sub, h3]
      rw [hh, zpow_one]
      field_simp
      linear_combination h
    · have h := congrArg (algebraMap (PowerSeries ℤ) KK) (ns_values.2 n)
      simp only [map_mul, map_add, map_sub, map_one, map_pow, algX] at h
      have h1 := one_add_uu_pow (2 * n + 1)
      have h2 := one_add_uu_pow (2 * n + 3)
      have e1 : (2 * ((n + 1 : ℕ) : ℤ) + 1) = ((2 * n + 3 : ℕ) : ℤ) := by push_cast; ring
      have e2 : (2 * ((n + 1 : ℕ) : ℤ) - 1) = ((2 * n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, e2, hh, hh, zpow_natCast, zpow_natCast]
      field_simp
      linear_combination h
  rw [ev_gNS]
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hpos n
  · rw [ev_neg_F1 (by norm_num), hpos n, show 2 * -(n : ℤ) + 1 = -(2 * n - 1) by ring,
      show 2 * -(n : ℤ) - 1 = -(2 * n + 1) by ring, hh_neg, hh_neg]
    ring

/-- The analogue of equation (4) in the Ramond sector. -/
theorem gR_closed (k : ℤ) : algebraMap (PowerSeries ℤ) KK (ev (2 * k + 1) gR) =
    algebraMap _ KK (2 * tot (F1 1 1)) * (hh (k + 1) - hh k) := by
  have hpos : ∀ n : ℕ,
      algebraMap (PowerSeries ℤ) KK (ev ((n : ℤ) + 1) (F1 1 1) + ev (n : ℤ) (F1 1 1)) =
      algebraMap _ KK (2 * tot (F1 1 1)) * (hh (n + 1) - hh n) := by
    intro n
    have h := congrArg (algebraMap (PowerSeries ℤ) KK) (r_values n)
    simp only [map_mul, map_add, map_sub, map_one, map_pow, algX, Nat.cast_add, Nat.cast_one]
      at h ⊢
    have h1 := one_add_uu_pow n
    have h2 := one_add_uu_pow (n + 1)
    have e1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [show hh ((n : ℤ) + 1) = (1 + uu ^ (n + 1))⁻¹ by rw [hh, e1, zpow_natCast],
      show hh (n : ℤ) = (1 + uu ^ n)⁻¹ by rw [hh, zpow_natCast]]
    field_simp
    linear_combination h
  rcases lt_or_ge k 0 with hk | hk
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -k - 1 by omega)
    have := hpos n
    rw [← ev_neg_gR, show -(2 * k + 1) = 2 * (n : ℤ) + 1 by omega, ev_gR, this,
      show k + 1 = -(n : ℤ) by omega, show k = -((n : ℤ) + 1) by omega, hh_neg, hh_neg]
    ring
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [ev_gR]; exact hpos n

/-- The entry of the determinant after the column operations. -/
def psi (g : PowerSeries A1) (l : ℤ) (j : ℕ) : PowerSeries ℤ :=
  ev l (g * PowerSeries.C (rowOf (spoly j)))

theorem psi_eq (g : PowerSeries A1) (l : ℤ) (j : ℕ) : psi g l j =
    ∑ i ∈ range (j + 1), (ev (l - (2 * i + 1)) g - ev (l + (2 * i + 1)) g) := by
  have h : ∀ (s : Finset ℕ) (f : ℕ → PowerSeries A1), ev l (∑ i ∈ s, f i) = ∑ i ∈ s, ev l (f i) :=
    fun s f => by
      ext n
      simp only [coeff_ev, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  rw [psi, rowOf_spoly, map_sum, Finset.mul_sum, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [od, map_sub, mul_comm, sub_mul, ev_sub, ev_mo_mul, ev_mo_mul, map_one, one_mul, one_mul,
    sub_neg_eq_add]

theorem telescope (h : ℤ → KK) (n : ℕ) :
    ∑ i ∈ range n, ((h (-i) - h (-i - 1)) - (h (i + 1) - h i)) = 2 * h 0 - h (-n) - h n := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    rw [show -((n : ℤ) + 1) = -(n : ℤ) - 1 by ring]
    ring

/-- The rational identity of Step 1.3. -/
theorem closed_step {c : KK} {p s : PowerSeries ℤ} {t : PowerSeries ℤ} {a b : ℕ}
    (hp : p = X ^ a) (hs : s = X ^ b) {f : PowerSeries ℤ} (hc : c = algebraMap _ KK t)
    (h : algebraMap (PowerSeries ℤ) KK f = c * (2 * hh a - hh (a - b) - hh (a + b))) :
    f * ((1 + p) * ((p + s) * (1 + p * s))) = t * (p * (1 - p) * (1 - s) ^ 2) := by
  apply FaithfulSMul.algebraMap_injective (PowerSeries ℤ) KK
  have h0 := uu_ne
  have h1 := one_add_uu_pow a
  have h2 := one_add_uu_pow (a + b)
  have h3 := one_add_uu_zpow (a - b)
  have hb := pow_ne_zero b h0
  have ha := pow_ne_zero a h0
  have e3 : hh (a - b) = uu ^ b / (uu ^ b + uu ^ a) := by
    rw [hh]
    rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast] at h3 ⊢
    have h4 : uu ^ b + uu ^ a ≠ 0 := fun h5 => h3 (by field_simp; rw [mul_zero]; exact h5)
    field_simp
  have h4 : uu ^ b + uu ^ a ≠ 0 := by
    rw [zpow_sub₀ h0, zpow_natCast, zpow_natCast] at h3
    exact fun h5 => h3 (by field_simp; rw [mul_zero]; exact h5)
  have e1 : hh a = (1 + uu ^ a)⁻¹ := by rw [hh, zpow_natCast]
  have e2 : hh (a + b) = (1 + uu ^ (a + b))⁻¹ := by
    rw [hh, ← Nat.cast_add, zpow_natCast]
  simp only [map_mul, map_add, map_sub, map_one, map_pow, hp, hs, algX, h, ← hc, e1, e2, e3]
  rw [pow_add] at h2 ⊢
  field_simp
  ring

/-- The closed form of the entries in the Neveu-Schwarz sector. -/
theorem psi_gNS (k j : ℕ) :
    psi gNS (2 * k + 1) j * ((1 + X ^ (2 * k + 1)) *
      ((X ^ (2 * k + 1) + X ^ (2 * (j + 1))) * (1 + X ^ (2 * k + 1) * X ^ (2 * (j + 1))))) =
    tot (F1 1 2) * (X ^ (2 * k + 1) * (1 - X ^ (2 * k + 1)) * (1 - X ^ (2 * (j + 1))) ^ 2) := by
  refine closed_step rfl rfl rfl ?_
  have := telescope (fun i => hh ((2 * k + 1 : ℕ) + 2 * i)) (j + 1)
  rw [psi_eq, map_sum]
  simp only [mul_zero, add_zero] at this
  rw [show ((2 * k + 1 : ℕ) : ℤ) - (2 * (j + 1) : ℕ) = (2 * k + 1 : ℕ) + 2 * -((j + 1 : ℕ) : ℤ) by
      push_cast; ring,
    show ((2 * k + 1 : ℕ) : ℤ) + (2 * (j + 1) : ℕ) = (2 * k + 1 : ℕ) + 2 * ((j + 1 : ℕ) : ℤ) by
      push_cast; ring, ← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, show (2 * (k : ℤ) + 1 - (2 * i + 1)) = 2 * (k - i) by ring,
    show (2 * (k : ℤ) + 1 + (2 * i + 1)) = 2 * (k + i + 1) by ring, gNS_closed, gNS_closed]
  push_cast
  ring_nf

/-- The closed form of the entries in the Ramond sector. -/
theorem psi_gR (v j : ℕ) :
    psi gR (2 * v) j * ((1 + X ^ v) *
      ((X ^ v + X ^ (j + 1)) * (1 + X ^ v * X ^ (j + 1)))) =
    2 * tot (F1 1 1) * (X ^ v * (1 - X ^ v) * (1 - X ^ (j + 1)) ^ 2) := by
  refine closed_step rfl rfl rfl ?_
  have := telescope (fun i => hh (v + i)) (j + 1)
  rw [psi_eq, map_sum]
  simp only [add_zero] at this
  rw [sub_eq_add_neg (v : ℤ), ← this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sub, show (2 * (v : ℤ) - (2 * i + 1)) = 2 * (v - i - 1) + 1 by ring,
    show (2 * (v : ℤ) + (2 * i + 1)) = 2 * (v + i) + 1 by ring, gR_closed, gR_closed]
  ring_nf

/-! ## The determinants -/

/-- The coefficients of a separated series times the shifted Weyl denominator. -/
theorem evT_den (g : PowerSeries A1) (w : Fin r → ℤ) :
    evT w ((∏ a, PowerSeries.map (ia a) g) * PowerSeries.C (e (rho2 r) * weylDen r)) =
      (Matrix.of fun i j : Fin r => psi g (w (Fin.rev i)) j).det := by
  rw [weylDen_eq_det spoly spoly_monic, evT_mul_det, ← Matrix.det_submatrix_equiv_self Fin.revPerm]
  congr 1
  ext i j : 2
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply, Fin.rev_rev, psi]

/-- Equation (1) of the written proof after the column operations. -/
theorem MNS_eq_det (r : ℕ) (lam : Fin r → ℕ) : MNS r lam =
    (Matrix.of fun i j : Fin r => psi gNS (2 * lam (Fin.rev i) + rho2 r (Fin.rev i)) j).det := by
  have := evT_den gNS (fun i => 2 * (lam i : ℤ) + rho2 r i)
  rw [← this, ← ZNS_eq]
  ext n
  rw [MNS, PowerSeries.coeff_mk, cNS, mult_eq, coeff_evT, PowerSeries.coeff_mul_C]
  rfl

/-- The determinant formula in the Ramond sector. -/
theorem MR2_eq_det (r : ℕ) (lam : Fin r → ℕ) : PowerSeries.mk (mR2 r lam) =
    (Matrix.of fun i j : Fin r =>
      psi gR (2 * lam (Fin.rev i) + 1 + rho2 r (Fin.rev i)) j).det := by
  have := evT_den gR (fun i => 2 * (lam i : ℤ) + 1 + rho2 r i)
  rw [← this, ← ZR2_eq]
  ext n
  rw [PowerSeries.coeff_mk, mR2, mult_eq, coeff_evT, PowerSeries.coeff_mul_C]
  rfl

end

end OpenSuperstringRowOddColumnGap
