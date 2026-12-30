/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.SeriesDet
public import OpenSuperstringRowOddColumnGap.Cauchy

/-!
# The determinant as a finite product

A matrix whose entries have the common closed form of the two sectors, for strictly increasing exponents
`a i`, has a determinant that is a power of the variable times a quotient of finite products. This is Step 1.3 of the written proof, with
the powers of the variable collected as in Step 1.4.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

noncomputable section

variable {r : ℕ}

/-- The product of `(1 + X^|a i - 2j|)(1 + X^(a i + 2j))` over `i` and `1 ≤ j ≤ r`, times the product
of the `1 + X^(a i)`. -/
def crossProd (a : Fin r → ℕ) : PowerSeries ℤ :=
  (∏ i, (1 + X ^ a i)) * ∏ i, ∏ j : Fin r,
    ((1 + X ^ ((a i - 2 * (j.val + 1)) + (2 * (j.val + 1) - a i))) *
      (1 + X ^ (a i + 2 * (j.val + 1))))

/-- The product of `(1 - X^(a j - a i))(1 - X^(a i + a j))` over the pairs `i < j`. -/
def pairProd (a : Fin r → ℕ) : PowerSeries ℤ :=
  ∏ i, ∏ j ∈ Ioi i, ((1 - X ^ (a j - a i)) * (1 - X ^ (a i + a j)))

theorem uu_max (a b : ℕ) : uu ^ max a b * (uu ^ a + (uu ^ a)⁻¹ + (uu ^ b + (uu ^ b)⁻¹)) =
    (1 + uu ^ ((a - b) + (b - a))) * (1 + uu ^ (a + b)) := by
  have h0 := uu_ne
  rcases le_total a b with h | h
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [max_eq_right h, Nat.sub_eq_zero_of_le h, Nat.add_sub_cancel_left, zero_add]
    field_simp
    ring
  · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [max_eq_left h, Nat.sub_eq_zero_of_le h, Nat.add_sub_cancel_left, add_zero]
    field_simp
    ring

theorem uu_pair {a b : ℕ} (h : a ≤ b) : uu ^ b * (uu ^ b + (uu ^ b)⁻¹ - (uu ^ a + (uu ^ a)⁻¹)) =
    (1 - uu ^ (b - a)) * (1 - uu ^ (a + b)) := by
  have h0 := uu_ne
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  field_simp
  ring

theorem one_sub_uu_pow {n : ℕ} (hn : 1 ≤ n) : 1 - uu ^ n ≠ 0 := by
  have h : (1 - X ^ n : PowerSeries ℤ) ≠ 0 := fun h => by
    have := congrArg constantCoeff h
    simp [(show n ≠ 0 by omega)] at this
  have := (FaithfulSMul.algebraMap_eq_zero_iff (PowerSeries ℤ) KK).not.2 h
  simpa [uu] using this

/-- The finite product form of the determinant. -/
theorem det_product {a : Fin r → ℕ} (ha : StrictMono a)
    {f : Fin r → Fin r → PowerSeries ℤ} {t : PowerSeries ℤ} {E : ℕ}
    (hf : ∀ i j, f i j * ((1 + X ^ a i) * ((X ^ a i + X ^ (2 * (j.val + 1))) *
      (1 + X ^ a i * X ^ (2 * (j.val + 1))))) =
        t * (X ^ a i * (1 - X ^ a i) * (1 - X ^ (2 * (j.val + 1))) ^ 2))
    (hE : ∑ i, ∑ j : Fin r, max (a i) (2 * (j.val + 1)) =
      ∑ j : Fin r, 2 * (j.val + 1) + ∑ i, ∑ j ∈ Ioi i, (a j + 2 * (j.val + 1)) + E) :
    (Matrix.of f).det * crossProd a = t ^ r * X ^ E * (∏ i, (1 - X ^ a i)) *
      ((∏ j : Fin r, (1 - X ^ (2 * (j.val + 1))) ^ 2) * pairProd (fun j : Fin r => 2 * (j.val + 1)) *
        pairProd a) := by
  apply FaithfulSMul.algebraMap_injective (PowerSeries ℤ) KK
  have h0 := uu_ne
  set x : Fin r → KK := fun i => uu ^ a i + (uu ^ a i)⁻¹ with hx
  set b : Fin r → ℕ := fun j => 2 * (j.val + 1) with hb
  have hbm : StrictMono b := fun i j hij => by simp only [hb]; have := Fin.lt_def.1 hij; omega
  set z : Fin r → KK := fun j => uu ^ b j + (uu ^ b j)⁻¹ with hz
  have hxz : ∀ i j, x i + z j ≠ 0 := fun i j h => by
    have := uu_max (a i) (b j)
    rw [show uu ^ a i + (uu ^ a i)⁻¹ + (uu ^ b j + (uu ^ b j)⁻¹) = x i + z j from rfl, h, mul_zero]
      at this
    exact mul_ne_zero (one_add_uu_pow _) (one_add_uu_pow _) this.symm
  have hzz : ∀ i j, i < j → z j - z i ≠ 0 := fun i j hij h => by
    have := uu_pair (hbm hij).le
    rw [show uu ^ b j + (uu ^ b j)⁻¹ - (uu ^ b i + (uu ^ b i)⁻¹) = z j - z i from rfl, h, mul_zero]
      at this
    have h1 := hbm hij
    exact mul_ne_zero (one_sub_uu_pow (by omega)) (one_sub_uu_pow (by omega)) this.symm
  have hinj : Function.Injective z := fun i j hij => by
    rcases lt_trichotomy i j with h | h | h
    · exact absurd (sub_eq_zero.2 hij.symm) (hzz i j h)
    · exact h
    · exact absurd (sub_eq_zero.2 hij) (hzz j i h)
  have hC := det_cauchy hinj hxz
  set φ := algebraMap (PowerSeries ℤ) KK with hφ
  have hX : ∀ n : ℕ, φ (X ^ n) = uu ^ n := fun n => by rw [map_pow, algX]
  have hent : (φ.mapMatrix (Matrix.of f)) = Matrix.of fun i j =>
      (φ t * ((1 - uu ^ a i) / (1 + uu ^ a i))) *
        (Matrix.of fun i j => ((1 - uu ^ b j) ^ 2 / uu ^ b j) *
          (Matrix.of fun i j => (x i + z j)⁻¹) i j) i j := by
    ext i j
    have h := congrArg φ (hf i j)
    simp only [map_mul, map_add, map_sub, map_one, hX, map_pow φ (1 - X ^ _)] at h
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    have h1 := one_add_uu_pow (a i)
    have h2 : (uu ^ a i + uu ^ b j) * (1 + uu ^ a i * uu ^ b j) =
        uu ^ a i * uu ^ b j * (x i + z j) := by
      simp only [hx, hz]; field_simp; ring
    have h3 := hxz i j
    rw [show 2 * (j.val + 1) = b j from rfl, h2] at h
    generalize x i + z j = y at h h3
    field_simp
    have h4 := pow_ne_zero (a i) h0
    apply mul_left_cancel₀ h4
    linear_combination h
  have hdet : φ (Matrix.of f).det =
      (∏ i, (φ t * ((1 - uu ^ a i) / (1 + uu ^ a i)))) *
        ((∏ j, ((1 - uu ^ b j) ^ 2 / uu ^ b j)) * (Matrix.of fun i j => (x i + z j)⁻¹).det) := by
    rw [RingHom.map_det, hent, Matrix.det_mul_column, Matrix.det_mul_row]
  have hm : (∏ i, ∏ j, uu ^ max (a i) (b j)) =
      (∏ j, uu ^ b j) * (∏ i, ∏ j ∈ Ioi i, (uu ^ a j * uu ^ b j)) * uu ^ E := by
    simp only [Finset.prod_pow_eq_pow_sum, ← pow_add]
    rw [hE]
  have hcr : φ (crossProd a) = (∏ i, (1 + uu ^ a i)) *
      ((∏ i, ∏ j, uu ^ max (a i) (b j)) * ∏ i, ∏ j, (x i + z j)) := by
    rw [crossProd]
    simp only [map_mul, map_prod, map_add, map_one, hX]
    congr 1
    simp only [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ =>
      (uu_max (a i) (b j)).symm
  have hpp : ∀ c : Fin r → ℕ, StrictMono c → φ (pairProd c) =
      ∏ i, ∏ j ∈ Ioi i, (uu ^ c j * (uu ^ c j + (uu ^ c j)⁻¹ - (uu ^ c i + (uu ^ c i)⁻¹))) :=
    fun c hc => by
      rw [pairProd]
      simp only [map_mul, map_prod, map_sub, map_one, hX]
      exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j hj =>
        (uu_pair (hc (mem_Ioi.1 hj)).le).symm
  have h1 : (∏ i, (1 + uu ^ a i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => one_add_uu_pow _
  have h2 : (∏ j, uu ^ b j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ h0
  have hpa : φ (pairProd a) = (∏ i, ∏ j ∈ Ioi i, uu ^ a j) * ∏ i, ∏ j ∈ Ioi i, (x j - x i) := by
    rw [hpp a ha]; simp only [Finset.prod_mul_distrib]; rfl
  have hpb : φ (pairProd b) = (∏ i, ∏ j ∈ Ioi i, uu ^ b j) * ∏ i, ∏ j ∈ Ioi i, (z j - z i) := by
    rw [hpp b hbm]; simp only [Finset.prod_mul_distrib]; rfl
  rw [map_mul, hdet, hcr, hm]
  simp only [map_mul, map_prod, hpa, hpb, map_sub, map_one, hX, map_pow φ (1 - X ^ _),
    map_pow φ t]
  simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hC ⊢
  generalize (Matrix.of fun i j => (x i + z j)⁻¹).det = d at hC ⊢
  generalize (∏ i, ∏ j ∈ Ioi i, (x j - x i)) = d1 at hC ⊢
  generalize (∏ i, ∏ j ∈ Ioi i, (z j - z i)) = d2 at hC ⊢
  generalize (∏ i, ∏ j, (x i + z j)) = d3 at hC ⊢
  generalize (∏ i, (1 + uu ^ a i)) = d4 at h1 ⊢
  rw [show (∏ j : Fin r, uu ^ (2 * (j.val + 1))) = ∏ j, uu ^ b j from rfl]
  generalize (∏ j, uu ^ b j) = d5 at h2 ⊢
  field_simp
  linear_combination ((φ t) ^ r * (∏ i, (1 - uu ^ a i)) * (∏ j, (1 - uu ^ b j) ^ 2) *
    (∏ i, ∏ j ∈ Ioi i, uu ^ a j) * (∏ i, ∏ j ∈ Ioi i, uu ^ b j)) * hC

end

end OpenSuperstringRowOddColumnGap
