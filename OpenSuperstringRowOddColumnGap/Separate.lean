/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.OneVarClosed
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Fin.Rev

/-!
# Separation of the variables

The Neveu-Schwarz series and twice the Ramond series are products over the coordinates of one-variable
series. The Weyl denominator times `e^ρ` is a determinant with one one-variable Laurent polynomial for each
column, whose entry in row `i` is that polynomial in the coordinate `i`. Together these
give the determinant formula (1) of the written proof, here for the coefficient at every exponent vector.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

noncomputable section

variable {r : ℕ}

/-- The one-variable Laurent polynomials placed in the coordinate `a`. -/
def ia (a : Fin r) : A1 →+* T r :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.single (fun _ : Fin r => ℤ) a)

theorem ia_mo (a : Fin r) (k c : ℤ) : ia a (mo k c) = AddMonoidAlgebra.single (Pi.single a k) c :=
  AddMonoidAlgebra.mapDomain_single

theorem ia_mo_one (a : Fin r) (k : ℤ) : ia a (mo k 1) = e (Pi.single a k) := ia_mo a k 1

/-- The substitution `x = y²`. -/
def dx : A1 →+* A1 := AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (2 : ℤ))

theorem dx_mo (k c : ℤ) : dx (mo k c) = mo (2 * k) c := AddMonoidAlgebra.mapDomain_single

theorem eq_sum_mo (p : A1) : p = ∑ k ∈ p.coeff.support, mo k (p.coeff k) := by
  apply AddMonoidAlgebra.coeff_injective
  ext t
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_mo]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simpa using h

/-- The coefficients of a separated product. -/
theorem coeff_prod_ia (p : Fin r → A1) (w : Fin r → ℤ) :
    (∏ a, ia a (p a)).coeff w = ∏ a, (p a).coeff (w a) := by
  classical
  have h1 : ∀ f : Fin r → ℤ, ∏ a, ia a (mo (f a) ((p a).coeff (f a))) =
      AddMonoidAlgebra.single f (∏ a, (p a).coeff (f a)) := fun f => by
    have : ∀ s : Finset (Fin r), ∏ a ∈ s, ia a (mo (f a) ((p a).coeff (f a))) =
        AddMonoidAlgebra.single (∑ a ∈ s, Pi.single a (f a)) (∏ a ∈ s, (p a).coeff (f a)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, ia_mo, AddMonoidAlgebra.single_mul_single,
          Finset.sum_insert ha, Finset.prod_insert ha]
    rw [this, Finset.univ_sum_single]
  conv_lhs =>
    rw [Finset.prod_congr rfl fun a _ => congrArg (ia a) (eq_sum_mo (p a))]
  simp only [map_sum]
  rw [Finset.prod_univ_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [h1, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Fintype.mem_piFinset] at h
    push Not at h
    obtain ⟨a, ha⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ a) (by simpa using ha)).symm

/-- The coefficient of the monomial with exponent vector `w`, a power series. -/
def evT (w : Fin r → ℤ) (g : PowerSeries (T r)) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (coeff n g).coeff w

theorem coeff_evT (w : Fin r → ℤ) (g : PowerSeries (T r)) (n : ℕ) :
    coeff n (evT w g) = (coeff n g).coeff w := by simp [evT]

theorem evT_prod (g : Fin r → PowerSeries A1) (w : Fin r → ℤ) :
    evT w (∏ a, PowerSeries.map (ia a) (g a)) = ∏ a, ev (w a) (g a) := by
  classical
  ext n
  rw [coeff_evT, PowerSeries.coeff_prod, PowerSeries.coeff_prod, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [PowerSeries.coeff_map, coeff_ev]
  exact coeff_prod_ia (fun a => coeff (l a) (g a)) w

theorem evT_sum {ι : Type*} (s : Finset ι) (g : ι → PowerSeries (T r)) (w : Fin r → ℤ) :
    evT w (∑ i ∈ s, g i) = ∑ i ∈ s, evT w (g i) := by
  ext n
  simp only [coeff_evT, map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]

theorem evT_smul (c : ℤ) (g : PowerSeries (T r)) (w : Fin r → ℤ) :
    evT w (c • g) = c • evT w g := by
  ext n
  simp only [coeff_evT, map_zsmul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]

/-- The determinant formula, for a separated series and a determinant with separated rows. -/
theorem evT_mul_det (g : PowerSeries A1) (d : Fin r → A1) (w : Fin r → ℤ) :
    evT w ((∏ a, PowerSeries.map (ia a) g) *
      PowerSeries.C (Matrix.of fun i j => ia i (d j)).det) =
      (Matrix.of fun i j => ev (w i) (g * PowerSeries.C (d j))).det := by
  rw [← Matrix.det_transpose, ← Matrix.det_transpose (Matrix.of fun i j => ev _ _),
    Matrix.det_apply', Matrix.det_apply', map_sum, Finset.mul_sum, evT_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : (∏ a, PowerSeries.map (ia a) g) * PowerSeries.C (((Equiv.Perm.sign σ : ℤˣ) : ℤ) *
      ∏ i, (Matrix.of fun i j => ia i (d j)).transpose (σ i) i : T r) =
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) •
        ∏ a, PowerSeries.map (ia a) (g * PowerSeries.C (d (σ a))) := by
    simp only [Matrix.transpose_apply, Matrix.of_apply, map_mul, map_prod, PowerSeries.map_C,
      Finset.prod_mul_distrib, zsmul_eq_mul, map_intCast]
    ring
  rw [h, evT_smul, evT_prod, zsmul_eq_mul]
  rfl

/-! ## The Weyl denominator -/

theorem prod_pairs_rev {S : Type*} [CommMonoid S] (f : Fin r → Fin r → S) :
    ∏ i, ∏ j ∈ Finset.Ioi i, f (Fin.rev j) (Fin.rev i) = ∏ i, ∏ j ∈ Finset.Ioi i, f i j := by
  have h1 : ∀ i : Fin r, Finset.Ioi i = Finset.univ.filter fun j => i < j := fun i => by
    ext; simp
  simp only [h1, Finset.prod_filter]
  rw [Finset.prod_comm, ← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Fin.rev_lt_rev]

/-- Vandermonde's determinant for a family of monic polynomials, with reversed columns. -/
theorem det_monic (P : ℕ → Polynomial ℤ) (hP : ∀ j, (P j).Monic ∧ (P j).natDegree = j)
    {S : Type*} [CommRing S] [Nontrivial S] (W : Fin r → S) :
    (Matrix.of fun i j : Fin r => Polynomial.eval₂ (Int.castRingHom S) (W i) (P (Fin.rev j))).det =
      ∏ i, ∏ j ∈ Finset.Ioi i, (W i - W j) := by
  have h1 : (Matrix.of fun i j : Fin r => Polynomial.eval₂ (Int.castRingHom S) (W i) (P (Fin.rev j))).det =
      (Matrix.of fun i j : Fin r => Polynomial.eval₂ (Int.castRingHom S) (W (Fin.rev i)) (P j)).det := by
    rw [← Matrix.det_submatrix_equiv_self Fin.revPerm]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply, Fin.rev_rev]
  have h2 := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i => W (Fin.rev i))
    (fun j : Fin r => (P j).map (Int.castRingHom S))
    (fun j => by rw [(hP j).1.natDegree_map, (hP j).2]) (fun j => (hP j).1.map _)
  rw [h1]
  simp only [← Polynomial.eval_map]
  rw [← h2, Matrix.det_vandermonde, prod_pairs_rev fun i j => W i - W j]

/-- The variable `x + x⁻¹` in terms of `y`. -/
def Wy : A1 := mo 2 1 + mo (-2) 1

/-- The one-variable Laurent polynomial `(y - y⁻¹) p(y² + y⁻²)`. It gives one column of the determinant in
`weylDen_eq_det`: the entry in row `i` is this polynomial in the coordinate `i`. -/
def rowOf (p : Polynomial ℤ) : A1 := (mo 1 1 - mo (-1) 1) * Polynomial.eval₂ (Int.castRingHom A1) Wy p

/-- Weyl's denominator formula. The freedom in `P` performs the column operations of Step 1.3. -/
theorem weylDen_eq_det (P : ℕ → Polynomial ℤ) (hP : ∀ j, (P j).Monic ∧ (P j).natDegree = j) :
    e (rho2 r) * weylDen r = (Matrix.of fun i j : Fin r => ia i (rowOf (P (Fin.rev j)))).det := by
  have h1 : ∀ i j : Fin r, ia i (rowOf (P (Fin.rev j))) =
      ia i (mo 1 1 - mo (-1) 1) * Polynomial.eval₂ (Int.castRingHom (T r)) (ia i Wy) (P (Fin.rev j)) := fun i j => by
    rw [rowOf, map_mul, Polynomial.hom_eval₂]
    congr 2
    exact RingHom.ext_int _ _
  have h2 : (Matrix.of fun i j : Fin r => ia i (rowOf (P (Fin.rev j)))).det =
      (∏ i : Fin r, ia i (mo 1 1 - mo (-1) 1)) *
        (Matrix.of fun i j : Fin r => Polynomial.eval₂ (Int.castRingHom (T r)) (ia i Wy) (P (Fin.rev j))).det := by
    rw [← Matrix.det_mul_column]
    congr 1
    ext i j : 2
    simp only [Matrix.of_apply, h1]
  rw [h2, det_monic P hP]
  have hf : ∀ i : Fin r, Finset.univ.filter (fun j => i < j) = Finset.Ioi i := fun i => by
    ext; simp
  have hrho : e (rho2 r) = (∏ i : Fin r, e (Pi.single i 1)) *
      ∏ i : Fin r, ∏ _j ∈ Finset.Ioi i, e (Pi.single i 2) := by
    have hprod : ∀ (s : Finset (Fin r)) (f : Fin r → ℤ),
        ∏ i ∈ s, e (Pi.single i (f i)) = e (∑ i ∈ s, Pi.single i (f i) : Fin r → ℤ) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.prod_insert ha, ih, e_mul, Finset.sum_insert ha]
    have hpow : ∀ (i : Fin r) (n : ℕ), e (Pi.single i 2 : Fin r → ℤ) ^ n =
        e (Pi.single i (2 * n)) := fun i n => by
      induction n with
      | zero => simp [← e_zero]
      | succ n ih => rw [pow_succ, ih, e_mul, ← Pi.single_add]; push_cast; congr 2
    simp only [Finset.prod_const, hpow]
    rw [hprod, hprod _ fun i => 2 * ((Finset.Ioi i).card : ℤ), e_mul, Finset.univ_sum_single,
      Finset.univ_sum_single]
    congr 1
    ext i
    simp only [rho2, Pi.add_apply, Fin.card_Ioi]
    omega
  have h3 : ∀ i : Fin r, e (Pi.single i 1) * (1 - e (Pi.single i (-2))) =
      ia i (mo 1 1 - mo (-1) 1) := fun i => by
    rw [map_sub, ia_mo_one, ia_mo_one, mul_sub, mul_one, e_mul, ← Pi.single_add]
    rfl
  have h4 : ∀ i j : Fin r, e (Pi.single i 2) * ((1 - e (Pi.single i (-2) + Pi.single j 2)) *
      (1 - e (Pi.single i (-2) + Pi.single j (-2)))) = ia i Wy - ia j Wy := fun i j => by
    have a1 : e (Pi.single i 2 : Fin r → ℤ) * e (Pi.single i (-2)) = 1 := by
      rw [e_mul, ← Pi.single_add]; simp [e_zero]
    have a2 : e (Pi.single j 2 : Fin r → ℤ) * e (Pi.single j (-2)) = 1 := by
      rw [e_mul, ← Pi.single_add]; simp [e_zero]
    simp only [Wy, map_add, ia_mo_one, ← e_mul]
    linear_combination (-e (Pi.single j 2) - e (Pi.single j (-2)) +
      e (Pi.single i (-2)) * e (Pi.single j 2) * e (Pi.single j (-2))) * a1 +
      e (Pi.single i (-2)) * a2
  rw [weylDen, hrho]
  simp only [hf]
  calc _ = (∏ i : Fin r, e (Pi.single i 1) * (1 - e (Pi.single i (-2)))) *
      ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (e (Pi.single i 2) *
        ((1 - e (Pi.single i (-2) + Pi.single j 2)) *
          (1 - e (Pi.single i (-2) + Pi.single j (-2))))) := by
        simp only [Finset.prod_mul_distrib]; ring
    _ = _ := by simp only [h3, h4]

/-- The multiplicity as a coefficient of the product with the shifted denominator. -/
theorem mult_eq (H : T r) (μ : Fin r → ℤ) :
    mult r H μ = (H * (e (rho2 r) * weylDen r)).coeff (μ + rho2 r) := by
  rw [mult, mul_left_comm, e]
  refine Eq.symm ((AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff μ fun m' _ => ?_).trans
    (one_mul _))
  rw [add_comm μ, add_right_inj]

/-! ## The two families of polynomials for the columns -/

/-- The polynomials `d_j` with `(y - y⁻¹) d_j(y² + y⁻²) = y^(2j+1) - y^(-2j-1)`. -/
def dpoly : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => Polynomial.X + 1
  | n + 2 => Polynomial.X * dpoly (n + 1) - dpoly n

theorem dpoly_monic : ∀ j, (dpoly j).Monic ∧ (dpoly j).natDegree = j
  | 0 => by simp [dpoly]
  | 1 => by
    have : (Polynomial.X + 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C 1 := by simp
    rw [dpoly, this]
    exact ⟨Polynomial.monic_X_add_C 1, Polynomial.natDegree_X_add_C 1⟩
  | n + 2 => by
    have h1 := dpoly_monic (n + 1)
    have h0 := dpoly_monic n
    have hm : (Polynomial.X * dpoly (n + 1)).Monic := Polynomial.monic_X.mul h1.1
    have hd : (Polynomial.X * dpoly (n + 1)).natDegree = n + 2 := by
      rw [Polynomial.monic_X.natDegree_mul h1.1, h1.2, Polynomial.natDegree_X]; ring
    have hlt : (dpoly n).natDegree < (Polynomial.X * dpoly (n + 1)).natDegree := by
      rw [hd, h0.2]; omega
    have hlt' := Polynomial.degree_lt_degree hlt
    rw [dpoly]
    exact ⟨hm.sub_of_left hlt', by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hd]⟩

/-- The odd Laurent polynomial `y^k - y^(-k)`. -/
def od (k : ℤ) : A1 := mo k 1 - mo (-k) 1

theorem rowOf_dpoly : ∀ j : ℕ, rowOf (dpoly j) = od (2 * j + 1)
  | 0 => by simp [rowOf, dpoly, od, Polynomial.eval₂_one]
  | 1 => by
    simp only [rowOf, dpoly, od, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_one, Wy, sub_mul, mul_add,
      mo_mul, mul_one]
    norm_num
    abel
  | n + 2 => by
    have h1 := rowOf_dpoly (n + 1)
    have h0 := rowOf_dpoly n
    rw [rowOf] at h0 h1
    have : rowOf (dpoly (n + 2)) = Wy * od (2 * (n + 1 : ℕ) + 1) - od (2 * n + 1) := by
      rw [rowOf, dpoly, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X, ← h1,
        ← h0]; ring
    rw [this]
    simp only [od, Wy, add_mul, mul_sub, mo_mul, mul_one]
    push_cast
    ring_nf

/-- The partial sums of the `d_j`, which carry out the column operations of Step 1.3. -/
def spoly (j : ℕ) : Polynomial ℤ := ∑ i ∈ range (j + 1), dpoly i

theorem spoly_monic (j : ℕ) : (spoly j).Monic ∧ (spoly j).natDegree = j := by
  have hdeg : ∀ j, (∑ i ∈ range j, dpoly i).degree < (j : ℕ) := fun j => by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i hi
    rw [Polynomial.degree_eq_natDegree (dpoly_monic i).1.ne_zero, (dpoly_monic i).2]
    exact_mod_cast mem_range.1 hi
  have h1 : (dpoly j).degree = j := by
    rw [Polynomial.degree_eq_natDegree (dpoly_monic j).1.ne_zero, (dpoly_monic j).2]
  have h2 : (∑ i ∈ range j, dpoly i).degree < (dpoly j).degree := by rw [h1]; exact hdeg j
  rw [spoly, Finset.sum_range_succ]
  refine ⟨(dpoly_monic j).1.add_of_right h2, ?_⟩
  rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_add_eq_right_of_degree_lt h2),
    (dpoly_monic j).2]

theorem rowOf_spoly (j : ℕ) : rowOf (spoly j) = ∑ i ∈ range (j + 1), od (2 * i + 1) := by
  rw [spoly, rowOf, Polynomial.eval₂_finsetSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => rowOf_dpoly i

end

end OpenSuperstringRowOddColumnGap
