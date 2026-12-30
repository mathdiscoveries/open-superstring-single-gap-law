/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.SeriesDet
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Order.Fin.Basic

/-!
# Expansion in Weyl numerators

The coefficients of `e^ρ` times a character times the Weyl denominator change sign under the reflections
of the Weyl group of `B_r`. Therefore the product with the denominator is a finite combination of Weyl
numerators, and the coefficients are the multiplicities. This justifies the definition of `mult`.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

noncomputable section

variable {r : ℕ}

/-! ## The numerator as a determinant -/

theorem prod_e (s : Finset (Fin r)) (v : Fin r → Fin r → ℤ) :
    ∏ i ∈ s, e (v i) = e (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.prod_insert ha, ih, e_mul, Finset.sum_insert ha]

theorem ia_od (a : Fin r) (k : ℤ) :
    ia a (od k) = ∑ s : ℤˣ, (s : ℤ) • e (Pi.single a ((s : ℤ) * k)) := by
  rw [od, map_sub, ia_mo_one, ia_mo_one, Fintype.sum_eq_add (1 : ℤˣ) (-1) (by decide)]
  · simp [sub_eq_add_neg]
  · intro s hs
    rcases Int.units_eq_one_or s with rfl | rfl
    · exact absurd rfl hs.1
    · exact absurd rfl hs.2

theorem prod_ia_od (k : Fin r → ℤ) : ∏ i, ia i (od (k i)) =
    ∑ s : Fin r → ℤˣ, ((∏ i, s i : ℤˣ) : ℤ) • e (fun i => (s i : ℤ) * k i) := by
  simp only [ia_od]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_smul, prod_e, Units.coe_prod]
  congr 2
  funext i
  rw [Finset.sum_apply]
  simp [Pi.single_apply]

/-- The numerator, multiplied by `e^ρ`, as a determinant. -/
theorem weylNum_det (μ : Fin r → ℤ) : e (rho2 r) * weylNum r μ =
    (Matrix.of fun i j : Fin r => ia i (od (μ j + rho2 r j))).det := by
  rw [← Matrix.det_transpose, Matrix.det_apply, weylNum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply]
  rw [prod_ia_od fun i => μ (σ i) + rho2 r (σ i), Finset.mul_sum, Units.smul_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mul_smul_comm, e_mul, smul_smul, Units.val_mul]
  congr 2
  funext i
  simp

theorem e_rho_cancel {x y : T r} (h : e (rho2 r) * x = e (rho2 r) * y) : x = y := by
  have h1 : (e (-rho2 r) * e (rho2 r) : T r) = 1 := by rw [e_mul, neg_add_cancel, e_zero]
  have := congrArg (e (-rho2 r) * ·) h
  simpa only [← mul_assoc, h1, one_mul] using this

/-- Weyl's denominator formula. -/
theorem weylNum_zero (r : ℕ) : weylNum r 0 = weylDen r := by
  apply e_rho_cancel
  rw [weylNum_det, weylDen_eq_det dpoly dpoly_monic]
  congr 1
  ext i j : 2
  rw [Matrix.of_apply, Matrix.of_apply, rowOf_dpoly, Pi.zero_apply, zero_add, rho2, Fin.val_rev]
  have := j.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  congr 3
  ring

theorem coeff_e_mul (F : T r) (w : Fin r → ℤ) :
    (e (rho2 r) * F).coeff w = F.coeff (w - rho2 r) := by
  have h : w = (w - rho2 r) + rho2 r := by abel
  conv_lhs => rw [h]
  rw [e]
  refine (AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (w - rho2 r) fun m' _ => ?_).trans
    (one_mul _)
  rw [add_comm (w - rho2 r), add_right_inj]

/-! ## The coefficients of one numerator -/

theorem perm_eq_one {σ : Equiv.Perm (Fin r)} (h : StrictMono σ) : σ = 1 := by
  have : (σ : Fin r → Fin r) = id := (h.range_inj_of_wellFoundedLT strictMono_id).1 (by
    rw [σ.surjective.range_eq, Set.range_id])
  exact Equiv.ext fun i => congrFun this i

theorem rho2_pos (i : Fin r) : 0 < rho2 r i := by rw [rho2]; have := i.2; omega

theorem strictAnti_shift {μ : Fin r → ℤ} (h : Antitone μ) : StrictAnti fun i => μ i + rho2 r i :=
  fun i j hij => by
    have h1 := h hij.le
    have h2 := Fin.lt_def.1 hij
    simp only [rho2]; omega

/-- The coefficient of a dominant weight in a numerator. -/
theorem weylNum_coeff {μ ν : Fin r → ℤ} (hμ : Antitone μ) (hν : Antitone ν) (h0 : 0 ≤ μ) (h1 : 0 ≤ ν) :
    (weylNum r μ).coeff ν = if μ = ν then 1 else 0 := by
  have key : ∀ (σ : Equiv.Perm (Fin r)) (s : Fin r → ℤˣ),
      (fun i => (s i : ℤ) * (μ (σ i) + rho2 r (σ i)) - rho2 r i) = ν → σ = 1 ∧ s = 1 := by
    intro σ s h
    have hs : ∀ i, s i = 1 := fun i => by
      rcases Int.units_eq_one_or (s i) with h2 | h2
      · exact h2
      · have h3 := congrFun h i
        simp only [h2] at h3
        have := rho2_pos i; have := rho2_pos (σ i)
        have h4 : 0 ≤ μ (σ i) := h0 (σ i)
        have h5 : 0 ≤ ν i := h1 i
        push_cast at h3
        omega
    refine ⟨perm_eq_one fun i j hij => ?_, funext hs⟩
    have h2 := strictAnti_shift hν hij
    have h3 := congrFun h i
    have h4 := congrFun h j
    simp only [hs, Units.val_one, one_mul] at h2 h3 h4
    have h5 : μ (σ j) + rho2 r (σ j) < μ (σ i) + rho2 r (σ i) := by omega
    exact (strictAnti_shift hμ).lt_iff_gt.1 h5
  rw [weylNum]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, coeff_e]
  rw [Finset.sum_eq_single 1, Finset.sum_eq_single 1]
  · have h2 : (fun i => (((1 : Fin r → ℤˣ) i : ℤˣ) : ℤ) * (μ ((1 : Equiv.Perm (Fin r)) i) +
        rho2 r ((1 : Equiv.Perm (Fin r)) i)) - rho2 r i) = μ := by
      funext i; simp
    rw [h2]
    simp
  · intro s _ hs
    rw [ite_eq_right fun h => hs (key _ _ h).2, smul_zero]
  · intro h; exact absurd (mem_univ _) h
  · intro σ _ hσ
    exact Finset.sum_eq_zero fun s _ => by rw [ite_eq_right fun h => hσ (key _ _ h).1, smul_zero]
  · intro h; exact absurd (mem_univ _) h

/-! ## Antisymmetric functions -/

/-- Antisymmetry under permutations and sign changes of the coordinates. -/
def Anti (f : (Fin r → ℤ) → ℤ) : Prop := ∀ (σ : Equiv.Perm (Fin r)) (s : Fin r → ℤˣ) (w : Fin r → ℤ),
  f (fun i => (s i : ℤ) * w (σ i)) = ((Equiv.Perm.sign σ * ∏ i, s i : ℤˣ) : ℤ) * f w

theorem Anti.sub {f g : (Fin r → ℤ) → ℤ} (hf : Anti f) (hg : Anti g) : Anti fun w => f w - g w :=
  fun σ s w => by simp only [hf σ s w, hg σ s w]; ring

theorem Anti.sum {ι : Type*} (S : Finset ι) (c : ι → ℤ) {f : ι → (Fin r → ℤ) → ℤ}
    (hf : ∀ i, Anti (f i)) : Anti fun w => ∑ i ∈ S, c i * f i w := fun σ s w => by
  simp only [hf _ σ s w, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem anti_det (φ : Fin r → ℤ → PowerSeries ℤ) (hφ : ∀ j l, φ j (-l) = -φ j l) (n : ℕ) :
    Anti fun w : Fin r → ℤ => coeff n (Matrix.of fun i j => φ j (w i)).det := fun σ s w => by
  have h1 : (Matrix.of fun i j => φ j ((s i : ℤ) * w (σ i))) =
      Matrix.of fun i j => ((s i : ℤ) : PowerSeries ℤ) *
        ((Matrix.of fun i j => φ j (w i)).submatrix σ id) i j := by
    ext i j : 2
    simp only [Matrix.of_apply, Matrix.submatrix_apply, id]
    rcases Int.units_eq_one_or (s i) with h | h <;> rw [h] <;> simp [hφ]
  have h2 : (∏ i, ((s i : ℤ) : PowerSeries ℤ)) = (((∏ i, s i : ℤˣ) : ℤ) : PowerSeries ℤ) := by
    push_cast; rfl
  simp only
  rw [h1, Matrix.det_mul_column, Matrix.det_permute, h2, ← mul_assoc, ← Int.cast_mul, mul_comm (_ : ℤ),
    ← Units.val_mul, ← zsmul_eq_mul, map_zsmul, smul_eq_mul]

/-- Reduces the expansion to the coefficients at dominant weights. -/
theorem Anti.eq_zero {f : (Fin r → ℤ) → ℤ} (hf : Anti f) {o : ℤ}
    (hp : ∀ w, (∃ i, w i % 2 ≠ o) → f w = 0)
    (hd : ∀ w, (∀ i, w i % 2 = o) → StrictAnti w → (∀ i, 0 < w i) → f w = 0) (w : Fin r → ℤ) :
    f w = 0 := by
  by_cases hw : ∃ i, w i % 2 ≠ o
  · exact hp w hw
  have hw' : ∀ i, w i % 2 = o := fun i => not_not.1 fun h => hw ⟨i, h⟩
  set σ := Tuple.sort fun i => -|w i| with hσ
  set s : Fin r → ℤˣ := fun i => if 0 ≤ w (σ i) then 1 else -1 with hs
  set u : Fin r → ℤ := fun i => (s i : ℤ) * w (σ i) with hu
  have hua : ∀ i, u i = |w (σ i)| := fun i => by
    simp only [hu, hs]
    split_ifs with h
    · rw [Units.val_one, one_mul, abs_of_nonneg h]
    · rw [Units.val_neg, Units.val_one, abs_of_neg (not_le.1 h)]; ring
  have hmono : Antitone u := fun i j hij => by
    have := Tuple.monotone_sort (fun i => -|w i|) hij
    simp only [Function.comp_apply] at this
    rw [hua, hua]; exact neg_le_neg_iff.1 this
  have hpar : ∀ i, u i % 2 = o := fun i => by
    have h1 := hw' (σ i)
    rw [hua]
    rcases abs_cases (w (σ i)) with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  suffices h : f u = 0 by
    have h1 := hf σ s w
    change f u = _ at h1
    rw [h] at h1
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · exact absurd h2 (Units.ne_zero _)
    · exact h2
  by_cases h0 : ∃ i, u i = 0
  · obtain ⟨i, hi⟩ := h0
    have h1 := hf 1 (Function.update 1 i (-1)) u
    have h2 : (fun j => ((Function.update (1 : Fin r → ℤˣ) i (-1) j : ℤˣ) : ℤ) *
        u ((1 : Equiv.Perm (Fin r)) j)) = u := by
      funext j
      by_cases hj : j = i
      · subst hj; rw [Equiv.Perm.one_apply, hi, mul_zero]
      · rw [Function.update_of_ne hj]; simp
    rw [h2, Finset.prod_update_of_mem (mem_univ i)] at h1
    simp at h1
    omega
  · by_cases hinj : Function.Injective u
    · exact hd u hpar (hmono.strictAnti_iff_injective.2 hinj) fun i => by
        have h1 : 0 ≤ u i := by rw [hua]; exact abs_nonneg _
        have h2 : u i ≠ 0 := fun h => h0 ⟨i, h⟩
        omega
    · obtain ⟨i, j, hij, hne⟩ : ∃ i j, u i = u j ∧ i ≠ j := by
        simpa [Function.Injective] using hinj
      have h1 := hf (Equiv.swap i j) 1 u
      have h2 : (fun l => (((1 : Fin r → ℤˣ) l : ℤˣ) : ℤ) * u (Equiv.swap i j l)) = u := by
        funext l
        rw [Pi.one_apply, Units.val_one, one_mul]
        by_cases hl : l = i
        · subst hl; rw [Equiv.swap_apply_left]; exact hij.symm
        · by_cases hl' : l = j
          · subst hl'; rw [Equiv.swap_apply_right]; exact hij
          · rw [Equiv.swap_apply_of_ne_of_ne hl hl']
      rw [h2, Equiv.Perm.sign_swap hne] at h1
      simp at h1
      omega

/-! ## The expansion -/

theorem ev_C_mo (l k c : ℤ) : ev l (PowerSeries.C (mo k c)) = PowerSeries.C (if k = l then c else 0) := by
  ext n
  rw [coeff_ev, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs with h1 h2
  · rw [coeff_mo, ite_eq_left h2]
  · rw [coeff_mo, ite_eq_right h2]
  · rfl

theorem ev_od (l k : ℤ) : ev l (PowerSeries.C (od k)) =
    PowerSeries.C ((if k = l then 1 else 0) - if -k = l then 1 else 0) := by
  rw [od, map_sub, ev_sub, ev_C_mo, ev_C_mo, ← map_sub]

theorem numerator_coeff (μ : Fin r → ℤ) (w : Fin r → ℤ) : (e (rho2 r) * weylNum r μ).coeff w =
    coeff 0 (Matrix.of fun i j => ev (w i) (PowerSeries.C (od (μ j + rho2 r j)))).det := by
  have h := evT_mul_det (r := r) 1 (fun j => od (μ j + rho2 r j)) w
  simp only [map_one, Finset.prod_const_one, one_mul] at h
  rw [← h, coeff_evT, PowerSeries.coeff_C, ite_eq_left rfl, weylNum_det]

theorem anti_numerator (μ : Fin r → ℤ) : Anti fun w => (e (rho2 r) * weylNum r μ).coeff w := by
  simp only [numerator_coeff]
  refine anti_det (fun j l => ev l (PowerSeries.C (od (μ j + rho2 r j)))) (fun j l => ?_) 0
  rw [ev_od, ev_od, ← map_neg]
  congr 1
  split_ifs <;> omega

theorem numerator_parity {μ : Fin r → ℤ} {o : ℤ} (hμ : ∀ i, (μ i + rho2 r i) % 2 = o)
    {w : Fin r → ℤ} (hw : ∃ i, w i % 2 ≠ o) : (e (rho2 r) * weylNum r μ).coeff w = 0 := by
  obtain ⟨i, hi⟩ := hw
  rw [numerator_coeff, Matrix.det_eq_zero_of_row_eq_zero i, map_zero]
  intro j
  have := hμ j
  rw [Matrix.of_apply, ev_od, ite_eq_right (by intro h; apply hi; rw [← h]; exact this),
    ite_eq_right (by intro h; apply hi; rw [← h]; omega), sub_zero, map_zero]

/-- The expansion of one coefficient. The number `c` is `0` in the Neveu-Schwarz sector and `1` in the
Ramond sector. -/
theorem expansion {F : T r} {c : ℤ} (hc : c = 0 ∨ c = 1) (wt : (Fin r → ℕ) → Fin r → ℤ)
    (hwt : ∀ lam i, wt lam i = 2 * (lam i : ℤ) + c)
    (hanti : Anti fun w => (e (rho2 r) * F).coeff w)
    (hpar : ∀ w : Fin r → ℤ, (∃ i, w i % 2 ≠ 1 - c) → (e (rho2 r) * F).coeff w = 0) :
    ∃ S : Finset (Fin r → ℕ), (∀ lam ∈ S, Antitone lam) ∧
      (∀ lam, Antitone lam → lam ∉ S → F.coeff (wt lam) = 0) ∧
      F = ∑ lam ∈ S, F.coeff (wt lam) • weylNum r (wt lam) := by
  classical
  have hodd : ∀ i : Fin r, rho2 r i % 2 = 1 := fun i => by rw [rho2]; omega
  have hwanti : ∀ lam, Antitone lam → Antitone (wt lam) := fun lam h i j hij => by
    have := h hij
    rw [hwt, hwt]; omega
  have hwpos : ∀ lam, 0 ≤ wt lam := fun lam i => by
    have h1 := hwt lam i
    change (0 : ℤ) ≤ wt lam i
    rcases hc with h2 | h2 <;> omega
  have hwinj : Function.Injective wt := fun a b h => funext fun i => by
    have := congrFun h i
    rw [hwt, hwt] at this; omega
  set S : Finset (Fin r → ℕ) :=
    (F.coeff.support.image fun w i => ((w i - c) / 2).toNat).filter Antitone with hS
  have hmem : ∀ lam, Antitone lam → lam ∉ S → F.coeff (wt lam) = 0 := fun lam hl hn => by
    by_contra h
    refine hn (mem_filter.2 ⟨mem_image.2 ⟨wt lam, Finsupp.mem_support_iff.2 h, ?_⟩, hl⟩)
    funext i
    rw [hwt]; omega
  refine ⟨S, fun lam h => (mem_filter.1 h).2, hmem, e_rho_cancel ?_⟩
  have hsum : ∀ w, (e (rho2 r) * ∑ lam ∈ S, F.coeff (wt lam) • weylNum r (wt lam)).coeff w =
      ∑ lam ∈ S, F.coeff (wt lam) * (e (rho2 r) * weylNum r (wt lam)).coeff w := fun w => by
    rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
  have hzero := (hanti.sub (Anti.sum S (fun lam => F.coeff (wt lam)) fun lam =>
    anti_numerator (wt lam))).eq_zero (o := 1 - c) (fun w hw => ?_) fun w hw hs hpos => ?_
  · refine AddMonoidAlgebra.ext (Finsupp.ext fun w => ?_)
    rw [hsum]
    exact sub_eq_zero.1 (hzero w)
  · rw [hpar w hw, Finset.sum_eq_zero, sub_zero]
    intro lam _
    rw [numerator_parity (fun i => ?_) hw, mul_zero]
    have := hodd i
    rw [hwt]; omega
  · -- a strictly dominant vector of the right parity is a dominant weight plus `ρ`
    have hstep : ∀ i j : Fin r, i ≤ j → w j + 2 * ((j.val : ℤ) - i.val) ≤ w i := by
      intro i j hij
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.1 hij)
      induction d generalizing j with
      | zero => rw [show j = i from Fin.ext (by omega)]; omega
      | succ d ih =>
        have hj := j.2
        have h1 := ih ⟨i.val + d, by omega⟩ (Fin.le_def.2 (by simp only; omega)) rfl
        have h2 := hs (show (⟨i.val + d, by omega⟩ : Fin r) < j from Fin.lt_def.2 (by simp only; omega))
        have h3 := hw j
        have h4 := hw ⟨i.val + d, by omega⟩
        simp only at h1
        push_cast at h1
        omega
    have hge : ∀ i : Fin r, rho2 r i + c ≤ w i := fun i => by
      have hi := i.2
      have h1 := hstep i ⟨r - 1, by omega⟩ (Fin.le_def.2 (by simp only; omega))
      have h2 := hpos ⟨r - 1, by omega⟩
      have h3 := hw ⟨r - 1, by omega⟩
      simp only at h1
      rw [Nat.cast_sub (by omega)] at h1
      rw [rho2]
      push_cast at h1
      omega
    set lam : Fin r → ℕ := fun i => ((w i - rho2 r i - c) / 2).toNat with hlam
    have hwl : w - rho2 r = wt lam := by
      funext i
      have h1 := hge i; have h2 := hw i; have h3 := hodd i
      rw [hwt, Pi.sub_apply]
      simp only [hlam]
      omega
    have hl : Antitone lam := fun i j hij => by
      have h1 := hstep i j hij
      simp only [hlam, rho2]
      omega
    rw [coeff_e_mul, hwl]
    have h5 : ∀ lam' ∈ S, F.coeff (wt lam') * (e (rho2 r) * weylNum r (wt lam')).coeff w =
        if lam' = lam then F.coeff (wt lam) else 0 := fun lam' h' => by
      rw [coeff_e_mul, hwl, weylNum_coeff (hwanti _ (mem_filter.1 h').2) (hwanti _ hl) (hwpos _)
        (hwpos _)]
      by_cases h6 : lam' = lam
      · rw [h6, ite_eq_left rfl, ite_eq_left rfl, mul_one]
      · rw [ite_eq_right fun h => h6 (hwinj h), ite_eq_right h6, mul_zero]
    rw [Finset.sum_congr rfl h5, Finset.sum_ite_eq' S lam]
    split_ifs with h6
    · exact sub_self _
    · rw [hmem lam hl h6, sub_zero]

theorem psi_neg {g : PowerSeries A1} (hg : ∀ t, ev (-t) g = ev t g) (l : ℤ) (j : ℕ) :
    psi g (-l) j = -psi g l j := by
  rw [psi_eq, psi_eq, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show -l - (2 * (i : ℤ) + 1) = -(l + (2 * i + 1)) by ring,
    show -l + (2 * (i : ℤ) + 1) = -(l - (2 * i + 1)) by ring, hg, hg]
  ring

theorem series_coeff (g : PowerSeries A1) {Z : PowerSeries (T r)}
    (hZ : Z = ∏ a, PowerSeries.map (ia a) g) (n : ℕ) (w : Fin r → ℤ) :
    (e (rho2 r) * (coeff n Z * weylDen r)).coeff w =
      coeff n (Matrix.of fun i j : Fin r => ev (w i) (g * PowerSeries.C (rowOf (spoly (Fin.rev j))))).det := by
  rw [← evT_mul_det, ← weylDen_eq_det spoly spoly_monic, coeff_evT, PowerSeries.coeff_mul_C, ← hZ]
  congr 1
  ring_nf

theorem series_anti {g : PowerSeries A1} (hg : ∀ t, ev (-t) g = ev t g) {Z : PowerSeries (T r)}
    (hZ : Z = ∏ a, PowerSeries.map (ia a) g) (n : ℕ) :
    Anti fun w => (e (rho2 r) * (coeff n Z * weylDen r)).coeff w := by
  simp only [series_coeff g hZ]
  exact anti_det (fun j l => psi g l (Fin.rev j)) (fun j l => psi_neg hg l _) n

theorem series_parity {g : PowerSeries A1} {o : ℤ} (hg : ∀ t : ℤ, t % 2 ≠ o → ev t g = 0)
    {Z : PowerSeries (T r)} (hZ : Z = ∏ a, PowerSeries.map (ia a) g) (n : ℕ)
    {w : Fin r → ℤ} (hw : ∃ i, w i % 2 ≠ 1 - o) :
    (e (rho2 r) * (coeff n Z * weylDen r)).coeff w = 0 := by
  obtain ⟨i, hi⟩ := hw
  rw [series_coeff g hZ, Matrix.det_eq_zero_of_row_eq_zero i, map_zero]
  intro j
  have h := psi_eq g (w i) (Fin.rev j)
  rw [psi] at h
  rw [Matrix.of_apply, h]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [hg _ (by omega), hg _ (by omega), sub_zero]

/-- The expansion of the Neveu-Schwarz series. -/
theorem expansion_NS (r n : ℕ) : ∃ S : Finset (Fin r → ℕ), (∀ lam ∈ S, Antitone lam) ∧
    (∀ lam, Antitone lam → lam ∉ S → cNS r lam n = 0) ∧
    PowerSeries.coeff n (ZNS r) * weylDen r =
      ∑ lam ∈ S, cNS r lam n • weylNum r (fun i => 2 * (lam i : ℤ)) :=
  expansion (F := PowerSeries.coeff n (ZNS r) * weylDen r) (c := 0) (Or.inl rfl)
    (fun lam i => 2 * (lam i : ℤ)) (fun _ _ => (add_zero _).symm)
    (series_anti ev_neg_gNS (ZNS_eq r) n) fun _ hw => series_parity (g := gNS) (o := 0) (fun t ht => by
      rcases Int.even_or_odd' t with ⟨k, rfl | rfl⟩
      · omega
      · exact ev_gNS_odd k) (ZNS_eq r) n hw

/-- The expansion of twice the Ramond series. -/
theorem expansion_R (r N : ℕ) : ∃ S : Finset (Fin r → ℕ), (∀ lam ∈ S, Antitone lam) ∧
    (∀ lam, Antitone lam → lam ∉ S → mR2 r lam N = 0) ∧
    PowerSeries.coeff N (ZR2 r) * weylDen r =
      ∑ lam ∈ S, mR2 r lam N • weylNum r (fun i => 2 * (lam i : ℤ) + 1) :=
  expansion (F := PowerSeries.coeff N (ZR2 r) * weylDen r) (c := 1) (Or.inr rfl)
    (fun lam i => 2 * (lam i : ℤ) + 1) (fun _ _ => rfl)
    (series_anti ev_neg_gR (ZR2_eq r) N) fun _ hw => series_parity (g := gR) (o := 1) (fun t ht => by
      rcases Int.even_or_odd' t with ⟨k, rfl | rfl⟩
      · exact ev_gR_even k
      · omega) (ZR2_eq r) N hw

end

end OpenSuperstringRowOddColumnGap
