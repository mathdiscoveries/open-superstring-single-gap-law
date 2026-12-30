/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.SpAction
public import OpenSuperstringRowOddColumnGap.ModeKernel

/-!
# The Casimir operator of the symplectic Lie algebra on the Fock superalgebra

The positive roots of `sp(2r)` with their raising and lowering operators, the joint eigenspaces of the
degree operator and the Cartan subalgebra, and the Casimir operator. These are the data that
`RootAction` asks for, apart from the finite dimension of the weight spaces.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open Finset

noncomputable section

variable {r : ℕ}

/-! ## Elements of `sp(2r)` -/

/-- `A` lies in `sp(2r)`. -/
def IsSp (A : Mat r) : Prop := A.transpose * symplecticForm r + symplecticForm r * A = 0

theorem form_transpose : (symplecticForm r).transpose = -symplecticForm r := by
  ext i j
  rcases index_cases i with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    simp [form_pI, form_nI, form_pI', form_nI', neg_ite]

theorem isSp_th (M : Mat r) : IsSp (th M) := by
  set J := symplecticForm r with hJ
  have h : J * J = -1 := form_sq
  rw [IsSp, th, ← hJ, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hJ, form_transpose, ← hJ]
  have e : (M.transpose + -J * (M * -J)) * J + J * (M + J * M.transpose * J) =
      M.transpose * J + J * M * (J * J) + J * M + (J * J) * M.transpose * J := by noncomm_ring
  rw [e, h]; noncomm_ring

theorem isSp_xM (a b : Fin r) : IsSp (xM a b) := th_pp a b ▸ isSp_th _

theorem isSp_yM (a b : Fin r) : IsSp (yM a b) := th_pn a b ▸ isSp_th _

theorem isSp_zM (a b : Fin r) : IsSp (zM a b) := th_np a b ▸ isSp_th _

theorem IsSp.smul {A : Mat r} (h : IsSp A) (c : ℂ) : IsSp (c • A) := by
  rw [IsSp, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, h, smul_zero]

/-! ## The Casimir operator -/

/-- The action as an element of the endomorphism algebra. -/
def op (A : Mat r) : Module.End ℂ (Fock r) := act A

theorem op_apply (A : Mat r) (x : Fock r) : op A x = act A x := rfl

theorem op_mul_sub (A B : Mat r) : op A * op B - op B * op A = op (A * B - B * A) := act_comm A B

theorem op_neg (A : Mat r) : op (-A) = -op A := by
  have h : -A = (-1 : ℂ) • A := (neg_one_smul ℂ A).symm
  refine LinearMap.ext fun x => ?_
  rw [h, op_apply, act_smul]
  simp [op_apply]

/-- Stated in any algebra. The elements `F i j` transform like matrix units under `a`. -/
theorem sum_mul_comm {R ι : Type*} [Ring R] [Algebra ℂ R] [Fintype ι] (F : ι → ι → R) (a : R)
    (A : ι → ι → ℂ) (h : ∀ i j, a * F i j - F i j * a = ∑ k, A k i • F k j - ∑ k, A j k • F i k) :
    a * ∑ i, ∑ j, F i j * F j i = (∑ i, ∑ j, F i j * F j i) * a := by
  rw [← sub_eq_zero]
  have e : ∀ i j, a * (F i j * F j i) - F i j * F j i * a =
      (∑ k, A k i • (F k j * F j i) - ∑ k, A j k • (F i k * F j i)) +
        (∑ k, A k j • (F i j * F k i) - ∑ k, A i k • (F i j * F j k)) := fun i j => by
    have : a * (F i j * F j i) - F i j * F j i * a =
        (a * F i j - F i j * a) * F j i + F i j * (a * F j i - F j i * a) := by noncomm_ring
    rw [this, h, h, sub_mul, mul_sub]
    simp only [sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm]
  simp only [mul_sum, sum_mul, ← sum_sub_distrib]
  simp only [e, sum_add_distrib, sum_sub_distrib]
  have h1 : ∑ i, ∑ j, ∑ k, A k i • (F k j * F j i) = ∑ i, ∑ j, ∑ k, A i k • (F i j * F j k) := by
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have h2 : ∑ i, ∑ j, ∑ k, A j k • (F i k * F j i) = ∑ i, ∑ j, ∑ k, A k j • (F i j * F k i) :=
    sum_congr rfl fun i _ => sum_comm
  rw [h1, h2]; abel

/-- Stated in any algebra, for the four blocks of the double sum. -/
theorem sum_blocks {R ι : Type*} [Ring R] [Algebra ℂ R] [Fintype ι] (x y z : ι → ι → R) :
    (1 / 2 : ℂ) • ∑ a, ∑ b, (x a b * x b a + y a b * z a b + (z a b * y a b + -x b a * -x a b)) =
      ∑ a, ∑ b, (x a b * x b a + (1 / 2 : ℂ) • (y a b * z a b + z a b * y a b)) := by
  simp only [neg_mul_neg, sum_add_distrib, smul_add, ← smul_sum]
  rw [sum_comm (f := fun a b => x b a * x a b)]
  module

/-- The operator of the projection of a matrix unit to `sp(2r)`. -/
def Fo (i j : Fin (2 * r)) : Module.End ℂ (Fock r) := op (th (mu i j))

theorem th_add (M N : Mat r) : th (M + N) = th M + th N := by
  rw [th, th, th, Matrix.transpose_add]; noncomm_ring

theorem th_smul (c : ℂ) (M : Mat r) : th (c • M) = c • th M := by
  rw [th, th, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_add]

/-- `op ∘ th` as a linear map. -/
def actTh (r : ℕ) : Mat r →ₗ[ℂ] Module.End ℂ (Fock r) where
  toFun M := op (th M)
  map_add' M N := by rw [th_add, op, act_add]; rfl
  map_smul' c M := by rw [th_smul, op, act_smul]; rfl

theorem bracket_mu (A : Mat r) (i j : Fin (2 * r)) :
    A * mu i j - mu i j * A = ∑ k, A k i • mu k j - ∑ k, A j k • mu i k := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.single_apply]
  simp [ite_and, eq_comm]

theorem act_Fo {A : Mat r} (h : IsSp A) (i j : Fin (2 * r)) :
    op A * Fo i j - Fo i j * op A = ∑ k, A k i • Fo k j - ∑ k, A j k • Fo i k := by
  rw [Fo, op_mul_sub, th_bracket h, bracket_mu]
  change actTh r _ = _
  rw [map_sub, map_sum, map_sum]
  simp only [map_smul]; rfl

/-- The Casimir operator: half of the sum of the products `Fo i j * Fo j i` over all `i` and `j`. -/
def casimir (r : ℕ) : Module.End ℂ (Fock r) := (1 / 2 : ℂ) • ∑ i, ∑ j, Fo i j * Fo j i

theorem casimir_comm {A : Mat r} (h : IsSp A) : Commute (casimir r) (op A) :=
  Commute.smul_left (sum_mul_comm (fun i j => Fo i j) (op A) (fun i j => A i j) (act_Fo h)).symm _

/-- The Casimir operator in terms of the root vectors. -/
theorem casimir_eq : casimir r = ∑ a : Fin r, ∑ b : Fin r, (op (xM a b) * op (xM b a) +
    (1 / 2 : ℂ) • (op (yM a b) * op (zM a b) + op (zM a b) * op (yM a b))) := by
  refine Eq.trans (congrArg (fun T => (1 / 2 : ℂ) • T) ?_)
    (sum_blocks (fun a b => op (xM a b)) (fun a b => op (yM a b)) fun a b => op (zM a b))
  simp only [sum_index, Fo, th_pp, th_pn, th_np, th_nn, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [op_neg, op_neg, zM_comm b a, yM_comm b a]

/-! ## Weight spaces -/

/-- The vectors of degree `N` on which the Cartan subalgebra acts by `μ`. -/
def wt (r N : ℕ) (μ : Fin r → ℤ) : Submodule ℂ (Fock r) :=
  Module.End.eigenspace (degOp r) (N : ℂ) ⊓ ⨅ a, Module.End.eigenspace (act (xM a a)) (μ a : ℂ)

theorem mem_wt {N : ℕ} {μ : Fin r → ℤ} {x : Fock r} : x ∈ wt r N μ ↔
    degOp r x = (N : ℂ) • x ∧ ∀ a, act (xM a a) x = (μ a : ℂ) • x := by
  simp [wt, Submodule.mem_iInf]

/-- A root vector shifts the weight by its root. -/
theorem act_wt {N : ℕ} {μ : Fin r → ℤ} {α : Fin r → ℤ} {A : Mat r}
    (h : ∀ c, xM c c * A - A * xM c c = (α c : ℂ) • A) {x : Fock r} (hx : x ∈ wt r N μ) :
    act A x ∈ wt r N (μ + α) := by
  rw [mem_wt] at hx ⊢
  refine ⟨?_, fun c => ?_⟩
  · have := LinearMap.congr_fun (deg_act A) x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, sub_eq_zero] at this
    rw [this, hx.1, map_smul]
  · have := LinearMap.congr_fun (act_comm (xM c c) A) x
    rw [h, act_smul] at this
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at this
    rw [sub_eq_iff_eq_add.1 this, hx.2, map_smul, Pi.add_apply, Int.cast_add, add_smul, add_comm]

/-! ## Roots -/

/-- The index `(a, b, true)` stands for `ε_a + ε_b` and `(a, b, false)` for `ε_a - ε_b`. -/
abbrev RI (r : ℕ) : Type := Fin r × Fin r × Bool

/-- The unit vector `ε_a`. -/
def ep (a : Fin r) : Fin r → ℤ := fun c => if c = a then 1 else 0

/-- The root of an index. -/
def rootC (p : RI r) : Fin r → ℤ := if p.2.2 then ep p.1 + ep p.2.1 else ep p.1 - ep p.2.1

/-- The indices of the positive roots `ε_a ± ε_b` for `a < b` and `2 ε_a`. -/
def posC (r : ℕ) : Finset (RI r) := univ.filter fun p => p.1 < p.2.1 ∨ p.1 = p.2.1 ∧ p.2.2 = true

/-- Half the sum of the positive roots: `(r, ..., 1)`. -/
def rhoC (r : ℕ) : Fin r → ℤ := fun a => (r : ℤ) - a.val

/-- The raising operator of a root. -/
def eM (p : RI r) : Mat r := if p.2.2 then yM p.1 p.2.1 else xM p.1 p.2.1

/-- The lowering operator of a root. -/
def fM (p : RI r) : Mat r :=
  if p.2.2 then (if p.1 = p.2.1 then (1 / 2 : ℂ) else 1) • zM p.1 p.2.1 else xM p.2.1 p.1

theorem sum_posC {M : Type*} [AddCommMonoid M] (g : RI r → M) : ∑ p ∈ posC r, g p =
    ∑ a : Fin r, ∑ b : Fin r, ((if a < b then g (a, b, true) + g (a, b, false) else 0) +
      if a = b then g (a, b, true) else 0) := by
  rw [posC, sum_filter, ← univ_product_univ, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [← univ_product_univ, sum_product]
  refine sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_bool]
  by_cases h : a < b
  · simp [h, h.ne]
  · by_cases h' : a = b <;> simp [h, h']

theorem h_eM (p : RI r) (c : Fin r) : xM c c * eM p - eM p * xM c c = (rootC p c : ℂ) • eM p := by
  obtain ⟨a, b, _ | _⟩ := p
  · simp [eM, rootC, h_x, dl, ep]
  · simp [eM, rootC, h_y, dl, ep]

theorem h_fM (p : RI r) (c : Fin r) : xM c c * fM p - fM p * xM c c = ((-rootC p) c : ℂ) • fM p := by
  obtain ⟨a, b, _ | _⟩ := p
  · simp [fM, rootC, h_x, dl, ep]
  · simp only [fM, rootC, ite_true, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, h_z]
    rw [smul_comm]; simp [dl, ep, add_comm]

theorem isSp_eM (p : RI r) : IsSp (eM p) := by
  rw [eM]; split_ifs; exacts [isSp_yM _ _, isSp_xM _ _]

theorem isSp_fM (p : RI r) : IsSp (fM p) := by
  rw [fM]; split_ifs; exacts [(isSp_zM _ _).smul _, (isSp_zM _ _).smul _, isSp_xM _ _]

theorem dot_ep (a : Fin r) (μ : Fin r → ℤ) : dot (ep a) μ = μ a := by simp [dot, ep]

theorem dot_rootC (p : RI r) (μ : Fin r → ℤ) :
    dot (rootC p) μ = if p.2.2 then μ p.1 + μ p.2.1 else μ p.1 - μ p.2.1 := by
  rw [rootC]; split_ifs
  · rw [dot_add_left, dot_ep, dot_ep]
  · simp [dot, ep, sub_mul, sum_sub_distrib]

/-- The commutator of the raising and the lowering operator of a root. -/
theorem ef_comm {p : RI r} (hp : p ∈ posC r) {N : ℕ} {μ : Fin r → ℤ} {x : Fock r}
    (hx : x ∈ wt r N μ) :
    act (eM p) (act (fM p) x) = act (fM p) (act (eM p) x) + ((dot (rootC p) μ : ℤ) : ℂ) • x := by
  rw [mem_wt] at hx
  have h1 := LinearMap.congr_fun (act_comm (eM p) (fM p)) x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply] at h1
  rw [sub_eq_iff_eq_add'.1 h1, dot_rootC]
  congr 1
  obtain ⟨a, b, _ | _⟩ := p
  · have hab : a ≠ b := by
      intro h; simp [posC, h] at hp
    simp only [eM, fM, Bool.false_eq_true, ite_false]
    rw [x_x a b hab, act_sub, LinearMap.sub_apply, hx.2, hx.2]
    push_cast; module
  · simp only [eM, fM, ite_true, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    by_cases hab : a = b
    · subst hab
      rw [y_z_self, act_smul, act_smul, LinearMap.smul_apply, LinearMap.smul_apply, hx.2]
      simp only [ite_true]; push_cast; module
    · rw [y_z a b hab, act_smul, act_add, LinearMap.smul_apply, LinearMap.add_apply, hx.2, hx.2]
      simp only [hab, ite_false]; push_cast; module

theorem sum_pairs {M : Type*} [AddCommMonoid M] (g : Fin r → Fin r → M) : ∑ a, ∑ b, g a b =
    ∑ a, ∑ b, ((if a < b then g a b + g b a else 0) + if a = b then g a a else 0) := by
  have h : ∀ a b, g a b = ((if a < b then g a b else 0) + if b < a then g a b else 0) +
      if a = b then g a a else 0 := fun a b => by
    rcases lt_trichotomy a b with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have h2 : ∑ a, ∑ b, (if b < a then g a b else 0) = ∑ a, ∑ b, if a < b then g b a else 0 := sum_comm
  calc _ = ∑ a, ∑ b, (((if a < b then g a b else 0) + if b < a then g a b else 0) +
      if a = b then g a a else 0) := sum_congr rfl fun a _ => sum_congr rfl fun b _ => h a b
    _ = _ := by
      simp only [sum_add_distrib] at h2 ⊢
      rw [h2]
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      split_ifs <;> simp

theorem scalar_pairs (μ : Fin r → ℤ) : ∑ a : Fin r, ∑ b : Fin r, ((if a < b then 2 * μ a else 0) +
    if a = b then μ a * μ a + 2 * μ a else 0) = dot μ μ + 2 * dot (rhoC r) μ := by
  rw [dot, dot, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_add_distrib, sum_ite_eq, ← sum_filter, sum_const]
  have h1 : univ.filter (fun b => a < b) = Ioi a := by ext; simp
  rw [h1, Fin.card_Ioi, nsmul_eq_mul, rhoC, ite_eq_left (mem_univ _)]
  have h2 : ((r - 1 - a.val : ℕ) : ℤ) = (r : ℤ) - 1 - a.val := by have := a.2; omega
  rw [h2]; ring

/-- The Casimir operator on a weight space. -/
theorem casimir_wt {N : ℕ} {μ : Fin r → ℤ} {x : Fock r} (hx : x ∈ wt r N μ) : casimir r x =
    ((dot μ μ + 2 * dot (rhoC r) μ : ℤ) : ℂ) • x +
      (2 : ℂ) • ∑ p ∈ posC r, act (fM p) (act (eM p) x) := by
  have hH := (mem_wt.1 hx).2
  have h1 : casimir r x = ∑ a : Fin r, ∑ b : Fin r, (act (xM a b) (act (xM b a) x) +
      (1 / 2 : ℂ) • (act (yM a b) (act (zM a b) x) + act (zM a b) (act (yM a b) x))) := by
    rw [casimir_eq]
    simp only [LinearMap.sum_apply]
    rfl
  rw [h1, sum_pairs, sum_posC, ← scalar_pairs]
  push_cast
  rw [sum_smul, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_smul, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases hab : a < b
  · have hT := ef_comm (p := (a, b, true)) (by simp [posC, hab]) hx
    have hF := ef_comm (p := (a, b, false)) (by simp [posC, hab]) hx
    simp only [eM, fM, dot_rootC, ite_true, Bool.false_eq_true, ite_false, hab.ne, one_smul] at hT hF
    simp only [hab, hab.ne, ite_true, ite_false, eM, fM, Bool.false_eq_true, one_smul, add_zero,
      zM_comm b a, yM_comm b a, hT, hF]
    push_cast; module
  · by_cases h : a = b
    · subst h
      have hT := ef_comm (p := (a, a, true)) (by simp [posC]) hx
      simp only [eM, fM, dot_rootC, ite_true, act_smul, LinearMap.smul_apply, map_smul] at hT
      simp only [hab, ite_true, ite_false, eM, fM, zero_add, act_smul, LinearMap.smul_apply, hH, map_smul]
      have h3 : act (yM a a) (act (zM a a) x) =
          act (zM a a) (act (yM a a) x) + (4 * μ a : ℂ) • x := by
        have := congrArg (fun v => (2 : ℂ) • v) hT
        simp only [smul_add, smul_smul] at this
        push_cast at this
        rw [show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul, one_smul] at this
        rw [this]; module
      rw [h3]; module
    · simp [hab, h]

end

end OpenSuperstringRowOddColumnGap
