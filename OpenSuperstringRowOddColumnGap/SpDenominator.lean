/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.SpCasimir
public import OpenSuperstringRowOddColumnGap.Expansion

/-!
# The Weyl denominator of the symplectic Lie algebra

The product `e^ρ ∏ (1 - e^(-α))` over the positive roots of `sp(2r)` is a determinant whose monomials are
the signed permutations of `ρ = (r, ..., 1)`. So it is an eigenvector of the Laplace operator. The product
of the spinor character and the Weyl denominator of `SO(2r+1)` is, up to a monomial, the same product over
the roots of `sp(2r)`, written in the doubled exponents.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open Finset

noncomputable section

variable {r : ℕ}

theorem prod_posC {M : Type*} [CommMonoid M] (g : RI r → M) : ∏ p ∈ posC r, g p =
    (∏ a : Fin r, g (a, a, true)) *
      ∏ a : Fin r, ∏ b ∈ Ioi a, (g (a, b, true) * g (a, b, false)) := by
  have h2 : ∏ p ∈ posC r, g p = ∏ a : Fin r, ∏ b : Fin r,
      ((if a < b then g (a, b, true) * g (a, b, false) else 1) *
        if a = b then g (a, b, true) else 1) := by
    rw [posC, prod_filter, ← univ_product_univ, prod_product]
    refine prod_congr rfl fun a _ => ?_
    rw [← univ_product_univ, prod_product]
    refine prod_congr rfl fun b _ => ?_
    rw [Fintype.prod_bool]
    by_cases h : a < b
    · simp [h, h.ne]
    · by_cases h' : a = b <;> simp [h, h']
  rw [h2, mul_comm]
  have hf : ∀ i : Fin r, univ.filter (fun j => i < j) = Ioi i := fun i => by ext; simp
  simp only [prod_mul_distrib, prod_ite_eq, mem_univ, ite_true, ← prod_filter, hf]

/-- The polynomials `u_j` with `(x - x⁻¹) u_j(x + x⁻¹) = x^(j+1) - x^(-j-1)`. -/
def upoly : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * upoly (n + 1) - upoly n

theorem upoly_monic : ∀ j, (upoly j).Monic ∧ (upoly j).natDegree = j
  | 0 => by simp [upoly]
  | 1 => by rw [upoly]; exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
  | n + 2 => by
    have h1 := upoly_monic (n + 1)
    have h0 := upoly_monic n
    have hm : (Polynomial.X * upoly (n + 1)).Monic := Polynomial.monic_X.mul h1.1
    have hd : (Polynomial.X * upoly (n + 1)).natDegree = n + 2 := by
      rw [Polynomial.monic_X.natDegree_mul h1.1, h1.2, Polynomial.natDegree_X]; ring
    have hlt : (upoly n).natDegree < (Polynomial.X * upoly (n + 1)).natDegree := by
      rw [hd, h0.2]; omega
    have hlt' := Polynomial.degree_lt_degree hlt
    rw [upoly]
    exact ⟨hm.sub_of_left hlt', by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hd]⟩

/-- The Laurent polynomial `x + x⁻¹`. -/
def Wx : A1 := mo 1 1 + mo (-1) 1

theorem od_upoly : ∀ j : ℕ, od 1 * Polynomial.eval₂ (Int.castRingHom A1) Wx (upoly j) = od (j + 1)
  | 0 => by simp [upoly, od, Polynomial.eval₂_one]
  | 1 => by
    simp only [upoly, od, Polynomial.eval₂_X, Wx, sub_mul, mul_add, mo_mul, mul_one]
    norm_num
  | n + 2 => by
    have h1 := od_upoly (n + 1)
    have h0 := od_upoly n
    rw [upoly, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X, mul_sub, h0,
      mul_left_comm, h1]
    simp only [od, Wx, add_mul, mul_sub, mo_mul, mul_one]
    push_cast
    ring_nf

theorem prod_e_single (f : Fin r → ℤ) : ∏ i, e (Pi.single i (f i)) = (e f : T r) := by
  rw [prod_e]; congr 1; exact univ_sum_single f

/-- Weyl's denominator formula for `sp(2r)`. -/
theorem spDen_det : e (rhoC r) * ∏ p ∈ posC r, (1 - e (-rootC p)) =
    (Matrix.of fun i j : Fin r => ia i (od (rhoC r j))).det := by
  have h1 : ∀ i j : Fin r, ia i (od (rhoC r j)) = ia i (od 1) *
      Polynomial.eval₂ (Int.castRingHom (T r)) (ia i Wx) (upoly (Fin.rev j)) := fun i j => by
    have h : rhoC r j = ((Fin.rev j : Fin r) : ℕ) + 1 := by
      rw [rhoC, Fin.val_rev]; have := j.2; omega
    rw [h, ← od_upoly, map_mul, Polynomial.hom_eval₂]
    congr 2
    exact RingHom.ext_int _ _
  have h2 : (Matrix.of fun i j : Fin r => ia i (od (rhoC r j))).det = (∏ i : Fin r, ia i (od 1)) *
      ∏ i, ∏ j ∈ Ioi i, (ia i Wx - ia j Wx) := by
    rw [← det_monic upoly upoly_monic, ← Matrix.det_mul_column]
    congr 1
    ext i j : 2
    simp only [Matrix.of_apply, h1]
  have hrho : e (rhoC r) = (∏ i : Fin r, e (Pi.single i 1)) *
      ∏ i : Fin r, ∏ _j ∈ Ioi i, (e (Pi.single i 1) : T r) := by
    have hpow : ∀ (i : Fin r) (n : ℕ), (e (Pi.single i 1) : T r) ^ n = e (Pi.single i (n : ℤ)) :=
        fun i n => by
      induction n with
      | zero => simp [← e_zero]
      | succ n ih => rw [pow_succ, ih, e_mul, ← Pi.single_add]; push_cast; rfl
    simp only [prod_const, hpow]
    rw [prod_e_single fun _ => 1, prod_e_single, e_mul]
    congr 1
    ext i
    simp only [rhoC, Pi.add_apply, Fin.card_Ioi]
    omega
  have h3 : ∀ i : Fin r, e (Pi.single i 1) * (1 - e (-rootC (i, i, true))) = ia i (od 1) := fun i => by
    rw [od, map_sub, ia_mo_one, ia_mo_one, mul_sub, mul_one, e_mul]
    congr 2
    funext c
    by_cases h : c = i <;> simp [rootC, ep, h]
  have h4 : ∀ i j : Fin r, e (Pi.single i 1) * ((1 - e (-rootC (i, j, true))) *
      (1 - e (-rootC (i, j, false)))) = ia i Wx - ia j Wx := fun i j => by
    have b1 : (-rootC (i, j, true)) = Pi.single i (-1) + Pi.single j (-1) := by
      funext c; simp [rootC, ep, Pi.single_apply]; split_ifs <;> simp
    have b2 : (-rootC (i, j, false)) = Pi.single i (-1) + Pi.single j 1 := by
      funext c; simp [rootC, ep, Pi.single_apply]; split_ifs <;> simp
    have a1 : (e (Pi.single i 1) * e (Pi.single i (-1)) : T r) = 1 := by
      rw [e_mul, ← Pi.single_add]; simp [e_zero]
    have a2 : (e (Pi.single j 1) * e (Pi.single j (-1)) : T r) = 1 := by
      rw [e_mul, ← Pi.single_add]; simp [e_zero]
    simp only [b1, b2, Wx, map_add, ia_mo_one, ← e_mul]
    linear_combination (-e (Pi.single j 1) - e (Pi.single j (-1)) +
      e (Pi.single i (-1)) * e (Pi.single j 1) * e (Pi.single j (-1))) * a1 +
      e (Pi.single i (-1)) * a2
  rw [h2, hrho, prod_posC]
  calc _ = (∏ i : Fin r, e (Pi.single i 1) * (1 - e (-rootC (i, i, true)))) *
      ∏ i : Fin r, ∏ j ∈ Ioi i, (e (Pi.single i 1) *
        ((1 - e (-rootC (i, j, true))) * (1 - e (-rootC (i, j, false))))) := by
        simp only [prod_mul_distrib]; ring
    _ = _ := by simp only [h3, h4]

/-- Integer coefficients as complex coefficients. -/
def cz : T r →+* LC r := AddMonoidAlgebra.mapRingHom (Fin r → ℤ) (Int.castRingHom ℂ)

theorem coeff_cz (p : T r) (w : Fin r → ℤ) : (cz p).coeff w = (p.coeff w : ℂ) := by
  simp [cz]

theorem cz_e (w : Fin r → ℤ) : cz (e w) = ec w := by
  simp [cz, e, ec]

theorem cz_num : cz (e (rhoC r) * ∏ p ∈ posC r, (1 - e (-rootC p))) =
    rootNum rootC (rhoC r) (posC r) := by
  rw [rootNum, rootProd, map_mul, map_prod, cz_e]
  simp only [map_sub, map_one, cz_e]

/-- The hypothesis of `finrank_hw` on the roots. -/
theorem lap_spDen : lap (rootNum rootC (rhoC r) (posC r)) =
    ((dot (rhoC r) (rhoC r) : ℤ) : ℂ) • rootNum rootC (rhoC r) (posC r) := by
  have h : rootNum rootC (rhoC r) (posC r) = ∑ σ : Equiv.Perm (Fin r), ∑ s : Fin r → ℤˣ,
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ((∏ i, s i : ℤˣ) : ℤ) : ℂ) •
        ec (fun i => (s i : ℤ) * rhoC r (σ i)) := by
    rw [← cz_num, spDen_det, ← Matrix.det_transpose, Matrix.det_apply', map_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [prod_ia_od fun i => rhoC r (σ i), mul_sum, map_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [map_mul, map_intCast, map_zsmul, cz_e, ← zsmul_eq_mul, smul_smul, ← Int.cast_mul,
      Int.cast_smul_eq_zsmul]
  rw [h]
  rw [map_sum, smul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [map_sum, smul_sum]
  refine sum_congr rfl fun s _ => ?_
  have hd : dot (fun i => (s i : ℤ) * rhoC r (σ i)) (fun i => (s i : ℤ) * rhoC r (σ i)) =
      dot (rhoC r) (rhoC r) := by
    rw [dot, dot, ← Equiv.sum_comp σ fun i => rhoC r i * rhoC r i]
    refine sum_congr rfl fun i _ => ?_
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
  rw [map_smul, lap, wmul_ec, smul_comm, hd]

/-- The substitution `x = y²` in all coordinates. -/
def dblT : T r →+* T r :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : Fin r → ℤ))

theorem dblT_e (w : Fin r → ℤ) : dblT (e w) = e (2 * w) := AddMonoidAlgebra.mapDomain_single

/-- The Ramond ground states turn the Weyl denominator of `SO(2r+1)` into that of `sp(2r)`. -/
theorem spinor_weylDen : spinor r * weylDen r =
    e (fun _ => 1) * dblT (∏ p ∈ posC r, (1 - e (-rootC p))) := by
  have hf : ∀ i : Fin r, univ.filter (fun j => i < j) = Ioi i := fun i => by ext; simp
  rw [prod_posC, map_mul, map_prod, map_prod, spinor, weylDen, ← prod_e_single fun _ => 1]
  simp only [hf, map_prod, map_mul, map_sub, map_one, dblT_e]
  have k1 : (∏ i : Fin r, (e (Pi.single i 1) + e (Pi.single i (-1)) : T r)) *
      ∏ i : Fin r, (1 - e (Pi.single i (-2))) =
      (∏ i : Fin r, e (Pi.single i 1)) * ∏ i : Fin r, (1 - e (2 * -rootC (i, i, true))) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    have a1 : (e (Pi.single i 1) * e (Pi.single i (-2)) : T r) = e (Pi.single i (-1)) := by
      rw [e_mul, ← Pi.single_add]; rfl
    have a2 : (e (Pi.single i (-2)) * e (Pi.single i (-2)) : T r) = e (2 * -rootC (i, i, true)) := by
      rw [e_mul]; congr 1; funext c
      by_cases h : c = i <;> simp [rootC, ep, h]
    rw [← a1, ← a2]; ring
  have k2 : (∏ i : Fin r, ∏ j ∈ Ioi i, ((1 - e (Pi.single i (-2) + Pi.single j 2)) *
      (1 - e (Pi.single i (-2) + Pi.single j (-2)))) : T r) =
      ∏ i : Fin r, ∏ j ∈ Ioi i, ((1 - e (2 * -rootC (i, j, true))) *
        (1 - e (2 * -rootC (i, j, false)))) := by
    refine prod_congr rfl fun i _ => prod_congr rfl fun j _ => ?_
    have b1 : (2 * -rootC (i, j, true)) = Pi.single i (-2) + Pi.single j (-2) := by
      funext c; simp [rootC, ep, Pi.single_apply]; split_ifs <;> simp
    have b2 : (2 * -rootC (i, j, false)) = Pi.single i (-2) + Pi.single j 2 := by
      funext c; simp [rootC, ep, Pi.single_apply]; split_ifs <;> simp
    rw [b1, b2, mul_comm]
  rw [← mul_assoc, k1, k2, mul_assoc]

end

end OpenSuperstringRowOddColumnGap
