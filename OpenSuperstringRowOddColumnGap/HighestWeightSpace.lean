/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.FockCharacter
public import OpenSuperstringRowOddColumnGap.HighestWeight
public import OpenSuperstringRowOddColumnGap.ModeKernel
public import Mathlib.Tactic.Linarith

/-!
# Ramond multiplicities as spaces of highest weight vectors

For a weakly decreasing `λ` the Ramond multiplicity of `λ + (1/2, ..., 1/2)` at level `N` is half of the
dimension of the space of highest weight vectors of degree `N` and weight `λ` for `sp(2r)`. The
mode-shifting derivation commutes with `sp(2r)` and is injective in degrees `N ≥ 1`, so it embeds this space
for `N` in the one for `N + 1`. This proves the growth of the multiplicities, without the product formula of
`RamondFormula`. The result is `ramond_growth_by_derivation`.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open Finset

noncomputable section

variable {r : ℕ}

/-! ## The operators in the definition of the highest weight space -/

theorem isMatrixAction_iff {A : Mat r} {E : Fock r →ₗ[ℂ] Fock r} : IsMatrixAction r A E ↔ E = act A := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact Leib.ext h1 (leib_act A) (fun m i => by rw [h2, act_bos]) fun m i => by rw [h3, act_fer]
  · rintro rfl
    exact ⟨leib_act A, act_bos A, act_fer A⟩

theorem isDegree_iff {E : Fock r →ₗ[ℂ] Fock r} : IsDegree r E ↔ E = degOp r := by
  have h : IsDegree r (degOp r) := ⟨leib_genDer _ _, genDer_bos _ _, genDer_fer _ _⟩
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact Leib.ext h1 h.1 (fun m i => by rw [h2, h.2.1]) fun m i => by rw [h3, h.2.2]
  · rintro rfl; exact h

theorem mem_highestWeightSpace {lam : Fin r → ℕ} {N : ℕ} {x : Fock r} :
    x ∈ highestWeightSpace r lam N ↔ degOp r x = (N : ℂ) • x ∧
      (∀ t : Fin r → ℂ, act (cartanMatrix r t) x = (∑ a, t a * (lam a : ℂ)) • x) ∧
      ∀ A : Mat r, IsRaising r A → act A x = 0 := by
  simp only [highestWeightSpace, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    LinearMap.mem_ker, isDegree_iff, isMatrixAction_iff, forall_eq, and_assoc]

/-! ## Matrices -/

theorem cartan_eq (t : Fin r → ℂ) : cartanMatrix r t = ∑ a, t a • xM a a := by
  have hp : ∀ c : Fin r, (∑ a : Fin r, if (pI c).val = a.val then t a else
      if (pI c).val = a.val + r then -t a else 0) = t c := fun c => by
    rw [sum_eq_single c]
    · simp [pI]
    · intro b _ hb
      rw [ite_eq_right fun h => hb (Fin.ext h.symm), ite_eq_right]
      simp only [pI]; omega
    · simp
  have hn : ∀ c : Fin r, (∑ a : Fin r, if (nI c).val = a.val then t a else
      if (nI c).val = a.val + r then -t a else 0) = -t c := fun c => by
    rw [sum_eq_single c]
    · have h1 : ¬(nI c).val = c.val := by simp only [nI]; omega
      have h2 : (nI c).val = c.val + r := rfl
      rw [ite_eq_right h1, ite_eq_left h2]
    · intro b _ hb
      rw [ite_eq_right, ite_eq_right]
      · simp only [nI]; intro h; exact hb (Fin.ext (by omega))
      · simp only [nI]; omega
    · simp
  ext i j
  rw [Matrix.sum_apply, cartanMatrix]
  rcases index_cases i with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases index_cases j with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · rw [hp]; by_cases h : c = d
    · simp [xM, Matrix.single_apply, pI_inj, nI_ne_pI, h]
    · simp [xM, Matrix.single_apply, pI_inj, nI_ne_pI, h, ite_and]
  · simp [xM, Matrix.single_apply, pI_ne_nI, nI_ne_pI]
  · simp [xM, Matrix.single_apply, pI_ne_nI, nI_ne_pI]
  · rw [hn]; by_cases h : c = d
    · simp [xM, Matrix.single_apply, nI_inj, pI_ne_nI, h]
    · simp [xM, Matrix.single_apply, nI_inj, pI_ne_nI, h, ite_and]

theorem xM_pp (a b c d : Fin r) : xM a b (pI c) (pI d) = if a = c then if b = d then 1 else 0 else 0 := by
  simp [xM, Matrix.single_apply, pI_inj, nI_ne_pI, ite_and]

theorem xM_nn (a b c d : Fin r) :
    xM a b (nI c) (nI d) = if a = d then if b = c then -1 else 0 else 0 := by
  by_cases h : a = d <;> by_cases h' : b = c <;> simp [xM, Matrix.single_apply, nI_inj, pI_ne_nI, h, h']

theorem xM_pn (a b c d : Fin r) : xM a b (pI c) (nI d) = 0 := by
  simp [xM, Matrix.single_apply, pI_ne_nI, nI_ne_pI]

theorem xM_np (a b c d : Fin r) : xM a b (nI c) (pI d) = 0 := by
  simp [xM, Matrix.single_apply, pI_ne_nI, nI_ne_pI]

theorem yM_pn (a b c d : Fin r) : yM a b (pI c) (nI d) =
    (if a = c then if b = d then 1 else 0 else 0) + if a = d then if b = c then 1 else 0 else 0 := by
  by_cases h : a = d <;> by_cases h' : b = c <;>
    simp [yM, Matrix.single_apply, nI_inj, pI_inj, h, h', ite_and]

theorem yM_pp (a b c d : Fin r) : yM a b (pI c) (pI d) = 0 := by
  simp [yM, Matrix.single_apply, nI_ne_pI]

theorem yM_n (a b c : Fin r) (j : Fin (2 * r)) : yM a b (nI c) j = 0 := by
  simp [yM, Matrix.single_apply, pI_ne_nI]

/-- The position of an index in the ordered basis `e_1, ..., e_r, f_r, ..., f_1`. -/
def bpos (i : Fin (2 * r)) : ℕ := if i.val < r then i.val else 3 * r - 1 - i.val

theorem bpos_pI (a : Fin r) : bpos (pI a) = a.val := by simp [bpos, pI]

theorem bpos_nI (a : Fin r) : bpos (nI a) = 2 * r - 1 - a.val := by
  have h : ¬(nI a).val < r := by simp only [nI]; omega
  rw [bpos, ite_eq_right h]; simp only [nI]; omega

theorem raising_eM {p : RI r} (hp : p ∈ posC r) : IsRaising r (eM p) := by
  refine ⟨isSp_eM p, ?_⟩
  change ∀ i j, eM p i j ≠ 0 → bpos i < bpos j
  obtain ⟨a, b, _ | _⟩ := p
  · have hab : a.val < b.val := by simpa [posC] using hp
    intro i j h
    simp only [eM, Bool.false_eq_true, ite_false] at h
    rcases index_cases i with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases index_cases j with ⟨d, rfl⟩ | ⟨d, rfl⟩
    · rw [xM_pp] at h
      split_ifs at h with h1 h2
      · subst h1 h2; rwa [bpos_pI, bpos_pI]
      all_goals exact absurd rfl h
    · exact absurd (xM_pn _ _ _ _) h
    · exact absurd (xM_np _ _ _ _) h
    · rw [xM_nn] at h
      split_ifs at h with h1 h2
      · subst h1 h2; rw [bpos_nI, bpos_nI]; omega
      all_goals exact absurd rfl h
  · intro i j h
    simp only [eM, ite_true] at h
    rcases index_cases i with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rcases index_cases j with ⟨d, rfl⟩ | ⟨d, rfl⟩
      · exact absurd (yM_pp _ _ _ _) h
      · rw [bpos_pI, bpos_nI]; omega
    · exact absurd (yM_n _ _ _ _) h

/-- The root vectors span the raising matrices. -/
theorem raising_span {A : Mat r} (hA : IsRaising r A) : ∃ c : RI r → ℂ, A = ∑ p ∈ posC r, c p • eM p := by
  have h0 : ∀ i j, bpos j ≤ bpos i → A i j = 0 := fun i j h => by
    by_contra h'; exact absurd (hA.2 i j h') (not_lt.2 h)
  have hs := th_of_sp hA.1
  have hpn : ∀ c d : Fin r, A (pI c) (nI d) = A (pI d) (nI c) := fun c d => by
    conv_lhs => rw [← hs]
    rw [mul_form_nI, form_mul_pI, Matrix.transpose_apply]
  have hnn : ∀ c d : Fin r, A (nI c) (nI d) = -A (pI d) (pI c) := fun c d => by
    conv_lhs => rw [← hs]
    rw [mul_form_nI, form_mul_nI, Matrix.transpose_apply]
  have hpp : ∀ c d : Fin r, ¬c < d → A (pI c) (pI d) = 0 := fun c d h => h0 _ _ (by
    rw [bpos_pI, bpos_pI]; exact not_lt.1 h)
  have hnp : ∀ c d : Fin r, A (nI c) (pI d) = 0 := fun c d => h0 _ _ (by rw [bpos_pI, bpos_nI]; omega)
  have pick : ∀ (g : Fin r → Fin r → ℂ) (c d : Fin r),
      ∑ a, ∑ b, g a b * (if a = c then if b = d then 1 else 0 else 0) = g c d := fun g c d => by
    rw [sum_eq_single c, sum_eq_single d] <;> simp +contextual
  refine ⟨fun p => if p.2.2 then (if p.1 = p.2.1 then 1 / 2 else 1) * A (pI p.1) (nI p.2.1)
    else A (pI p.1) (pI p.2.1), ?_⟩
  ext i j
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rw [sum_posC]
  simp only [eM, ite_true, Bool.false_eq_true, ite_false]
  rcases index_cases i with ⟨c, rfl⟩ | ⟨c, rfl⟩ <;> rcases index_cases j with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · simp only [yM_pp, mul_zero, zero_add, ite_self, add_zero, xM_pp]
    have := pick (fun a b => if a < b then A (pI a) (pI b) else 0) c d
    simp only [ite_mul, zero_mul] at this
    rw [this]
    split_ifs with h
    · rfl
    · exact hpp c d h
  · simp only [xM_pn, mul_zero, add_zero, yM_pn]
    set g : Fin r → Fin r → ℂ := fun a b => (if a < b then A (pI a) (nI b) else 0) +
      if a = b then 1 / 2 * A (pI a) (nI b) else 0 with hg
    have e : ∀ a b : Fin r, ((if a < b then (if a = b then 1 / 2 else 1) * A (pI a) (nI b) *
        ((if a = c then if b = d then 1 else 0 else 0) + if a = d then if b = c then 1 else 0 else 0)
          else 0) + if a = b then (if a = b then 1 / 2 else 1) * A (pI a) (nI b) *
        ((if a = c then if b = d then 1 else 0 else 0) + if a = d then if b = c then 1 else 0 else 0)
          else 0) = g a b * (if a = c then if b = d then 1 else 0 else 0) +
            g a b * (if a = d then if b = c then 1 else 0 else 0) := fun a b => by
      rw [hg]
      rcases lt_trichotomy a b with h | h | h
      · simp [h, h.ne, mul_add]
      · simp [h, mul_add]
      · simp [h.not_gt, h.ne']
    simp only [e, sum_add_distrib, pick]
    rw [hg]
    rcases lt_trichotomy c d with h | h | h
    · simp [h, h.ne, h.ne', h.not_gt]
    · subst h; simp; ring
    · simp [h, h.ne, h.ne', h.not_gt, hpn c d]
  · simp [yM_n, xM_np, hnp]
  · simp only [yM_n, mul_zero, zero_add, ite_self, add_zero, xM_nn]
    have := pick (fun a b => if a < b then -A (pI a) (pI b) else 0) d c
    have e : ∀ a b : Fin r, (if a < b then A (pI a) (pI b) * (if a = d then if b = c then -1 else 0 else 0)
        else 0) = (if a < b then -A (pI a) (pI b) else 0) *
          (if a = d then if b = c then 1 else 0 else 0) := fun a b => by
      split_ifs <;> simp
    simp only [e, this]
    rw [hnn]
    split_ifs with h
    · rfl
    · rw [hpp d c h, neg_zero]

theorem act_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (M : ι → Mat r) (x : Fock r) :
    act (∑ i ∈ s, c i • M i) x = ∑ i ∈ s, c i • act (M i) x := by
  change (actL r (∑ i ∈ s, c i • M i)) x = _
  rw [map_sum, LinearMap.sum_apply]
  exact sum_congr rfl fun i _ => by rw [map_smul]; rfl

/-! ## The dimension -/

/-- The weights, roots and operators of `sp(2r)` on the part of degree `N`. -/
def fockRoots (r N : ℕ) : RootAction (Fock r) rootC (rhoC r) (posC r) where
  U := wt r N
  S := (kset r N).image (totW wv)
  zero μ hμ := by
    rw [wt_eq_span, wt_set, filter_eq_empty_iff.2, coe_empty, Set.image_empty, Submodule.span_empty]
    exact fun k hk h => hμ (mem_image.2 ⟨k, hk, h⟩)
  fin μ := finite_wt N μ
  e p := op (eM p)
  f p := op (fM p)
  C := casimir r
  e_mem p _ μ x hx := act_wt (h_eM p) hx
  f_mem p _ μ x hx := by
    have := act_wt (h_fM p) hx
    rwa [add_neg_cancel_right] at this
  comm p hp μ x hx := ef_comm hp hx
  C_e p _ := casimir_comm (isSp_eM p)
  C_f p _ := casimir_comm (isSp_fM p)
  cas μ x hx := casimir_wt hx

theorem hw_eq (lam : Fin r → ℕ) (N : ℕ) :
    highestWeightSpace r lam N = (fockRoots r N).hw fun a => (lam a : ℤ) := by
  ext x
  rw [mem_highestWeightSpace, RootAction.mem_hw]
  change _ ↔ x ∈ wt r N _ ∧ ∀ p ∈ posC r, act (eM p) x = 0
  rw [mem_wt, and_assoc]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · intro h a
      have := h (Pi.single a 1)
      rw [cartan_eq, act_sum] at this
      simpa [Pi.single_apply] using this
    · intro h t
      rw [cartan_eq, act_sum, sum_smul]
      refine sum_congr rfl fun a _ => ?_
      rw [h, smul_smul, Int.cast_natCast]
  · constructor
    · exact fun h p hp => h _ (raising_eM hp)
    · intro h A hA
      obtain ⟨c, rfl⟩ := raising_span hA
      rw [act_sum]
      exact sum_eq_zero fun p hp => by rw [h p hp, smul_zero]

theorem coeff_dblT (p : T r) (w : Fin r → ℤ) : (dblT p).coeff (2 * w) = p.coeff w :=
  Finsupp.mapDomain_apply_of_injective (f := fun a : Fin r → ℤ => 2 * a)
    (fun a b h => funext fun i => by simpa using congrFun h i) p.coeff w

theorem coeff_e_mul' (w ν : Fin r → ℤ) (p : T r) : (e w * p).coeff ν = p.coeff (ν - w) := by
  rw [e]
  refine (AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (ν - w) fun m' _ => ?_).trans (one_mul _)
  constructor
  · intro h; rw [← h]; abel
  · intro h; rw [h]; abel

/-- The multiplicity as a coefficient of the product of the character with the denominator of `sp(2r)`. -/
theorem mR2_eq_coeff (lam : Fin r → ℕ) (N : ℕ) : mR2 r lam N =
    ((∏ p ∈ posC r, (1 - e (-rootC p))) * ∑ k ∈ kset r N, e (totW wv k)).coeff fun a => (lam a : ℤ) := by
  have h1 : ∑ k ∈ kset r N, (e (2 • totW wv k) : T r) = dblT (∑ k ∈ kset r N, e (totW wv k)) := by
    rw [map_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [dblT_e]; congr 1
  rw [mR2, mult, ZR2, PowerSeries.coeff_C_mul, coeff_ramond, h1, mul_right_comm, spinor_weylDen, mul_assoc,
    ← map_mul]
  have h2 : (fun i => 2 * (lam i : ℤ) + 1) = (2 * fun a => (lam a : ℤ) : Fin r → ℤ) + fun _ => 1 := by
    funext i; simp
  rw [h2, coeff_e_mul', add_sub_cancel_right, coeff_dblT]

theorem finrank_highestWeightSpace {lam : Fin r → ℕ} (hlam : Antitone lam) (N : ℕ) :
    (Module.finrank ℂ (highestWeightSpace r lam N) : ℤ) = mR2 r lam N := by
  have hpos : ∀ p ∈ posC r, p.1 < p.2.1 ∨ p.1 = p.2.1 ∧ p.2.2 = true := fun p hp => by
    simpa [posC] using hp
  have hgen : RootAction.gen (fockRoots r N).S (fun μ => (Module.finrank ℂ ((fockRoots r N).U μ) : ℂ)) =
      cz (∑ k ∈ kset r N, e (totW wv k)) := by
    change RootAction.gen ((kset r N).image (totW wv)) (fun μ => (Module.finrank ℂ (wt r N μ) : ℂ)) = _
    rw [map_sum, RootAction.gen, ← sum_fiberwise_of_maps_to (g := totW wv) (t := (kset r N).image (totW wv))
      fun k hk => mem_image_of_mem _ hk]
    refine sum_congr rfl fun μ _ => ?_
    rw [finrank_wt, sum_congr rfl fun k hk => by rw [cz_e, (mem_filter.1 hk).2], sum_const,
      Nat.cast_smul_eq_nsmul]
  have h := (fockRoots r N).finrank_hw lap_spDen (fun p hp => ?_) (fun p hp => ?_)
    (lam := fun a => (lam a : ℤ)) fun p hp => ?_
  · rw [← hw_eq, hgen] at h
    have h3 : rootProd rootC (posC r) = cz (∏ p ∈ posC r, (1 - e (-rootC p))) := by
      rw [rootProd, map_prod]
      simp only [map_sub, map_one, cz_e]
    rw [h3, ← map_mul, coeff_cz, ← mR2_eq_coeff] at h
    exact_mod_cast h
  · rw [dot_comm, dot_rootC]
    simp only [rhoC]
    have h1 := p.1.2; have h2 := p.2.1.2
    rcases hpos p hp with h | ⟨h, h'⟩
    · have := Fin.lt_def.1 h
      split_ifs <;> omega
    · rw [h', h]; simp only [ite_true]; omega
  · rw [dot_rootC]
    rcases hpos p hp with h | ⟨h, h'⟩
    · split_ifs <;> simp [rootC, ep, *, h.ne, h.ne']
    · simp [rootC, ep, h', h]
  · rw [dot_comm, dot_rootC]
    rcases hpos p hp with h | ⟨h, h'⟩
    · have := hlam h.le
      split_ifs <;> omega
    · rw [h']; simp only [ite_true]; omega

instance finite_highestWeightSpace (lam : Fin r → ℕ) (N : ℕ) :
    FiniteDimensional ℂ (highestWeightSpace r lam N) := by
  rw [hw_eq]
  exact Submodule.finiteDimensional_of_le (S₂ := wt r N fun a => (lam a : ℤ)) inf_le_left

/-! ## The derivation -/

theorem shift_highestWeightSpace {D : Fock r →ₗ[ℂ] Fock r} (hD : IsModeShift r D) {lam : Fin r → ℕ}
    {N : ℕ} {x : Fock r} (hx : x ∈ highestWeightSpace r lam N) :
    D x ∈ highestWeightSpace r lam (N + 1) := by
  rw [mem_highestWeightSpace] at hx ⊢
  have hc : ∀ A : Mat r, act A (D x) = D (act A x) := fun A => by
    have := LinearMap.congr_fun (shift_act hD A) x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, sub_eq_zero] at this
    exact this.symm
  refine ⟨?_, fun t => by rw [hc, hx.2.1, map_smul], fun A hA => by rw [hc, hx.2.2 A hA, map_zero]⟩
  have := LinearMap.congr_fun (deg_comm hD) x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at this
  rw [sub_eq_iff_eq_add.1 this, hx.1, map_smul]
  push_cast; module

theorem shift_injOn {D : Fock r →ₗ[ℂ] Fock r} (hD : IsModeShift r D) (lam : Fin r → ℕ) {N : ℕ}
    (hN : 1 ≤ N) : Set.InjOn D (highestWeightSpace r lam N) := by
  intro x hx y hy hxy
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have h := (mem_highestWeightSpace.1 (Submodule.sub_mem _ hx hy)).1
  refine sub_eq_zero.1 (eq_zero_of_deg hD (N := M) (mem_degPart.2 ?_) ?_)
  · rw [h]; push_cast; rfl
  · rw [map_sub, hxy, sub_self]

theorem mR_eq_finrank {lam : Fin r → ℕ} (hlam : Antitone lam) (N : ℕ) :
    mR r lam N = (Module.finrank ℂ (highestWeightSpace r lam N) : ℚ) / 2 := by
  rw [mR, ← finrank_highestWeightSpace hlam, Int.cast_natCast]

/-- The growth of the multiplicities as the growth of dimensions under an injective linear map. -/
theorem growth_of_shift {D : Fock r →ₗ[ℂ] Fock r} (hD : IsModeShift r D) {lam : Fin r → ℕ}
    (hlam : Antitone lam) {N : ℕ} (hN : 1 ≤ N) : mR r lam N ≤ mR r lam (N + 1) := by
  let f : highestWeightSpace r lam N →ₗ[ℂ] highestWeightSpace r lam (N + 1) :=
    D.restrict fun x hx => shift_highestWeightSpace hD hx
  have hf : Function.Injective f := fun x y hxy =>
    Subtype.ext (shift_injOn hD lam hN x.2 y.2 (congrArg Subtype.val hxy))
  have h : (Module.finrank ℂ (highestWeightSpace r lam N) : ℚ) ≤
      Module.finrank ℂ (highestWeightSpace r lam (N + 1)) := by
    exact_mod_cast LinearMap.finrank_le_finrank_of_injective hf
  rw [mR_eq_finrank hlam, mR_eq_finrank hlam]
  linarith

/-- **Injectivity of the derivation in positive degree gives Ramond growth.** Let `λ` be weakly decreasing.

* At every level `N`, the highest weight vectors of degree `N` and weight `λ` for `sp(2r)` in the Ramond Fock
  superalgebra form a finite-dimensional space, and the Ramond multiplicity of `λ + (1/2, ..., 1/2)` at level
  `N` is half of its dimension.
* There is a mode-shifting derivation. Every mode-shifting derivation maps the highest weight vectors of
  degree `N ≥ 1` and weight `λ` injectively into those of degree `N + 1` and weight `λ`.
* Therefore the Ramond multiplicity is weakly increasing over the massive levels `N ≥ 1`. -/
theorem ramond_growth_by_derivation (r : ℕ) (lam : Fin r → ℕ) (hlam : Antitone lam) :
    (∀ N, FiniteDimensional ℂ (highestWeightSpace r lam N) ∧
      mR r lam N = (Module.finrank ℂ (highestWeightSpace r lam N) : ℚ) / 2) ∧
    (∃ D : Fock r →ₗ[ℂ] Fock r, IsModeShift r D) ∧
    (∀ D : Fock r →ₗ[ℂ] Fock r, IsModeShift r D → ∀ N, 1 ≤ N →
      (∀ x ∈ highestWeightSpace r lam N, D x ∈ highestWeightSpace r lam (N + 1)) ∧
      Set.InjOn D (highestWeightSpace r lam N)) ∧
    ∀ N, 1 ≤ N → mR r lam N ≤ mR r lam (N + 1) :=
  ⟨fun N => ⟨finite_highestWeightSpace lam N, mR_eq_finrank hlam N⟩,
    ⟨modeShift r, isModeShift_modeShift r⟩,
    fun _ hD _ hN => ⟨fun _ hx => shift_highestWeightSpace hD hx, shift_injOn hD lam hN⟩,
    fun _ hN => growth_of_shift (isModeShift_modeShift r) hlam hN⟩

end

end OpenSuperstringRowOddColumnGap
