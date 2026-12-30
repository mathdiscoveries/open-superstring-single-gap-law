/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.ModeShift
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.Positivity

/-!
# The kernel of the mode-shifting derivation

The derivation `D` raises the degree by one. With the lowering derivation `E`, which sends `a_{-n}^i` to
`n a_{-(n-1)}^i` for `n ≥ 2` and to `0` for `n = 1`, and the same for `b`, the commutator `E D - D E` is
twice the degree. As for `sl₂`, this forces `D x ≠ 0` for every `x ≠ 0` of positive degree.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

noncomputable section

open scoped TensorProduct

variable {r : ℕ}

/-- The Leibniz rule for a linear map of the Fock superalgebra. -/
def Leib (D : Fock r →ₗ[ℂ] Fock r) : Prop := ∀ x y, D (x * y) = D x * y + x * D y

/-- Induction from the generators. -/
theorem fock_induction {p : Fock r → Prop} (hc : ∀ c : ℂ, p (algebraMap ℂ (Fock r) c))
    (hb : ∀ m i, p (bos r m i)) (hf : ∀ m i, p (fer r m i))
    (hadd : ∀ x y, p x → p y → p (x + y)) (hmul : ∀ x y, p x → p y → p (x * y)) (x : Fock r) :
    p x := by
  have hs : ∀ (c : ℂ) x, p x → p (c • x) := fun c x hx => by
    rw [show c • x = algebraMap ℂ (Fock r) c * x from Algebra.smul_def c x]
    exact hmul _ _ (hc c) hx
  have h1 : ∀ q : MvPolynomial (ℕ × Fin (2 * r)) ℂ, p (q ⊗ₜ 1) := fun q => by
    induction q using MvPolynomial.induction_on with
    | C a => exact hc a
    | add a b ha hb => rw [TensorProduct.add_tmul]; exact hadd _ _ ha hb
    | mul_X a j ha =>
      have : (a * MvPolynomial.X j) ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddSpan r)) =
          (a ⊗ₜ 1) * bos r j.1 j.2 := by
        rw [bos, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [this]; exact hmul _ _ ha (hb _ _)
  have h2 : ∀ w : ExteriorAlgebra ℂ (OddSpan r), p (1 ⊗ₜ w) := fun w => by
    induction w using ExteriorAlgebra.induction with
    | algebraMap a =>
      have : (1 : MvPolynomial (ℕ × Fin (2 * r)) ℂ) ⊗ₜ[ℂ]
          algebraMap ℂ (ExteriorAlgebra ℂ (OddSpan r)) a = algebraMap ℂ (Fock r) a := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rw [this]; exact hc a
    | ι v =>
      induction v using Finsupp.induction_linear with
      | zero =>
        have := hc 0
        simpa using this
      | add v w hv hw => rw [map_add, TensorProduct.tmul_add]; exact hadd _ _ hv hw
      | single j a =>
        have : (1 : MvPolynomial (ℕ × Fin (2 * r)) ℂ) ⊗ₜ[ℂ]
            ExteriorAlgebra.ι ℂ (Finsupp.single j a) = a • fer r j.1 j.2 := by
          rw [fer, ← TensorProduct.tmul_smul, ← map_smul]; simp
        rw [this]; exact hs _ _ (hf _ _)
    | mul a b ha hb =>
      have : (1 : MvPolynomial (ℕ × Fin (2 * r)) ℂ) ⊗ₜ[ℂ] (a * b) = (1 ⊗ₜ a) * (1 ⊗ₜ b) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [this]; exact hmul _ _ ha hb
    | add a b ha hb => rw [TensorProduct.tmul_add]; exact hadd _ _ ha hb
  induction x using TensorProduct.inductionOn with
  | tmul q w =>
    have : q ⊗ₜ[ℂ] w = (q ⊗ₜ 1) * (1 ⊗ₜ w) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [this]; exact hmul _ _ (h1 q) (h2 w)
  | add x y hx hy => exact hadd _ _ hx hy

theorem Leib.map_one {D : Fock r →ₗ[ℂ] Fock r} (h : Leib D) : D 1 = 0 := by
  have := h 1 1
  simpa using this

theorem Leib.map_const {D : Fock r →ₗ[ℂ] Fock r} (h : Leib D) (c : ℂ) :
    D (algebraMap ℂ (Fock r) c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h.map_one, smul_zero]

/-- Two derivations that agree on the generators are equal. -/
theorem Leib.ext {D D' : Fock r →ₗ[ℂ] Fock r} (h : Leib D) (h' : Leib D')
    (hb : ∀ m i, D (bos r m i) = D' (bos r m i)) (hf : ∀ m i, D (fer r m i) = D' (fer r m i)) :
    D = D' :=
  LinearMap.ext fun x => by
    induction x using fock_induction with
    | hc c => rw [h.map_const, h'.map_const]
    | hb m i => exact hb m i
    | hf m i => exact hf m i
    | hadd x y hx hy => rw [map_add, map_add, hx, hy]
    | hmul x y hx hy => rw [h, h', hx, hy]

/-- The linear map on the span of the odd generators that sends the generator with index pair `(m, i)`
to `c m` times the one with index pair `(t m, i)`. -/
def genOdd (r : ℕ) (c : ℕ → ℂ) (t : ℕ → ℕ) : OddSpan r →ₗ[ℂ] OddSpan r :=
  Finsupp.lsum ℂ fun p => c p.1 • Finsupp.lsingle (t p.1, p.2)

/-- The dual number lift of `genOdd`, as in `oddLift`. -/
def genLift (r : ℕ) (c : ℕ → ℂ) (t : ℕ → ℕ) : ExteriorAlgebra ℂ (OddSpan r) →ₐ[ℂ]
    TrivSqZeroExt (ExteriorAlgebra ℂ (OddSpan r)) (ExteriorAlgebra ℂ (OddSpan r)) :=
  ExteriorAlgebra.lift ℂ
    ⟨{ toFun := fun v => TrivSqZeroExt.inl (ExteriorAlgebra.ι ℂ v) +
          TrivSqZeroExt.inr (ExteriorAlgebra.ι ℂ (genOdd r c t v))
       map_add' := fun v w => by ext <;> simp
       map_smul' := fun c v => by ext <;> simp },
      fun v => by
        ext
        · simp
        · simp [add_comm]⟩

theorem genLift_ι (c : ℕ → ℂ) (t : ℕ → ℕ) (v : OddSpan r) :
    genLift r c t (ExteriorAlgebra.ι ℂ v) = TrivSqZeroExt.inl (ExteriorAlgebra.ι ℂ v) +
      TrivSqZeroExt.inr (ExteriorAlgebra.ι ℂ (genOdd r c t v)) := by
  simp [genLift]

theorem fst_genLift (c : ℕ → ℂ) (t : ℕ → ℕ) (x : ExteriorAlgebra ℂ (OddSpan r)) :
    (genLift r c t x).fst = x := by
  have h : (TrivSqZeroExt.fstHom ℂ (ExteriorAlgebra ℂ (OddSpan r))
      (ExteriorAlgebra ℂ (OddSpan r))).comp (genLift r c t) = AlgHom.id ℂ _ := by
    apply ExteriorAlgebra.hom_ext
    ext v
    simp [genLift_ι]
  exact DFunLike.congr_fun h x

/-- The derivation that sends the even and the odd generator with index pair `(m, i)` to `c m` times the
generator of the same kind with index pair `(t m, i)`. The degree and the lowering operator are of this
form. -/
def genDer (r : ℕ) (c : ℕ → ℂ) (t : ℕ → ℕ) : Fock r →ₗ[ℂ] Fock r :=
  TensorProduct.map (MvPolynomial.mkDerivation ℂ fun p : ℕ × Fin (2 * r) =>
      c p.1 • (MvPolynomial.X (t p.1, p.2) : MvPolynomial (ℕ × Fin (2 * r)) ℂ)).toLinearMap
      LinearMap.id +
    TensorProduct.map LinearMap.id
      ((TrivSqZeroExt.sndHom _ _).restrictScalars ℂ ∘ₗ (genLift r c t).toLinearMap)

theorem leib_genDer (c : ℕ → ℂ) (t : ℕ → ℕ) : Leib (genDer r c t) := by
  intro x y
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']; abel
  | tmul p v =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']; abel
    | tmul q w =>
      simp only [genDer, LinearMap.add_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        map_mul, LinearMap.restrictScalars_apply, TrivSqZeroExt.sndHom_apply,
        TrivSqZeroExt.snd_mul, fst_genLift, Derivation.coeFn_coe,
        Derivation.leibniz, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, add_mul, mul_add, TensorProduct.add_tmul, TensorProduct.tmul_add,
        mul_comm q]
      abel

theorem genDer_bos (c : ℕ → ℂ) (t : ℕ → ℕ) (m : ℕ) (i : Fin (2 * r)) :
    genDer r c t (bos r m i) = c m • bos r (t m) i := by
  simp [genDer, bos, TensorProduct.smul_tmul']

theorem genDer_fer (c : ℕ → ℂ) (t : ℕ → ℕ) (m : ℕ) (i : Fin (2 * r)) :
    genDer r c t (fer r m i) = c m • fer r (t m) i := by
  have h : ExteriorAlgebra.ι ℂ (genOdd r c t (Finsupp.single (m, i) 1)) =
      c m • ExteriorAlgebra.ι ℂ (Finsupp.single (t m, i) (1 : ℂ)) := by
    rw [← map_smul]; simp [genOdd]
  rw [genDer, fer, fer, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul]
  simp [genLift_ι, h]

/-- The degree operator: the derivation that multiplies every generator of mode `n` by `n`. -/
def degOp (r : ℕ) : Fock r →ₗ[ℂ] Fock r := genDer r (fun m => (m : ℂ) + 1) id

/-- The lowering operator `E`: the derivation that sends a generator of mode `n ≥ 2` to `n` times the
generator of mode `n - 1` of the same kind and with the same upper index, and the generators of mode `1`
to `0`. -/
def lowOp (r : ℕ) : Fock r →ₗ[ℂ] Fock r :=
  genDer r (fun m => if m = 0 then 0 else (m : ℂ) + 1) fun m => m - 1

theorem Leib.comm {A B : Fock r →ₗ[ℂ] Fock r} (hA : Leib A) (hB : Leib B) :
    Leib (A ∘ₗ B - B ∘ₗ A) := fun x y => by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, hB x y, hA x y, map_add, hA _ _, hB _ _,
    sub_mul, mul_sub]
  abel

theorem Leib.smul {A : Fock r →ₗ[ℂ] Fock r} (hA : Leib A) (c : ℂ) : Leib (c • A) := fun x y => by
  simp only [LinearMap.smul_apply, hA x y, smul_add, smul_mul_assoc, mul_smul_comm]

section

variable {D : Fock r →ₗ[ℂ] Fock r} (hD : IsModeShift r D)
include hD

/-- The relation `[E, D] = 2 · degree`. -/
theorem low_comm : lowOp r ∘ₗ D - D ∘ₗ lowOp r = (2 : ℂ) • degOp r := by
  have key : ∀ m : ℕ, ((m : ℂ) + 1) * ((m : ℂ) + 1 + 1) -
      (if m = 0 then 0 else (m : ℂ) + 1) * m = 2 * ((m : ℂ) + 1) := fun m => by
    split_ifs with h
    · subst h; norm_num
    · ring
  refine Leib.ext (Leib.comm (leib_genDer _ _) hD.1) ((leib_genDer _ _).smul _) ?_ ?_
  · intro m i
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hD.2.1, lowOp, degOp,
      genDer_bos, map_smul, smul_smul]
    rcases m with _ | m
    · simp [one_add_one_eq_two]
    · have := key (m + 1)
      simp only [Nat.add_sub_cancel, ← sub_smul, id, Nat.succ_ne_zero, ite_false]
      congr 1
      simp only [Nat.succ_ne_zero, ite_false] at this
      push_cast at this ⊢
      linear_combination this
  · intro m i
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, hD.2.2, lowOp, degOp,
      genDer_fer, map_smul, smul_smul]
    rcases m with _ | m
    · simp [one_add_one_eq_two]
    · have := key (m + 1)
      simp only [Nat.add_sub_cancel, ← sub_smul, id, Nat.succ_ne_zero, ite_false]
      congr 1
      simp only [Nat.succ_ne_zero, ite_false] at this
      push_cast at this ⊢
      linear_combination this

/-- `D` raises the degree by one. -/
theorem deg_comm : degOp r ∘ₗ D - D ∘ₗ degOp r = D := by
  refine Leib.ext (Leib.comm (leib_genDer _ _) hD.1) hD.1 ?_ ?_
  · intro m i
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, hD.2.1, degOp, genDer_bos, map_smul,
      smul_smul, id, ← sub_smul]
    congr 1; push_cast; ring
  · intro m i
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, hD.2.2, degOp, genDer_fer, map_smul,
      smul_smul, id, ← sub_smul]
    congr 1; push_cast; ring

end

/-- The lowering operator lowers the degree by one. -/
theorem deg_low : degOp r ∘ₗ lowOp r - lowOp r ∘ₗ degOp r = (-1 : ℂ) • lowOp r := by
  refine Leib.ext (Leib.comm (leib_genDer _ _) (leib_genDer _ _)) ((leib_genDer _ _).smul _) ?_ ?_
  · intro m i
    rcases m with _ | m
    · simp [degOp, lowOp, genDer_bos]
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, degOp, lowOp,
        genDer_bos, map_smul, smul_smul, id, ← sub_smul]
      congr 1; simp; ring
  · intro m i
    rcases m with _ | m
    · simp [degOp, lowOp, genDer_fer]
    · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, degOp, lowOp,
        genDer_fer, map_smul, smul_smul, id, ← sub_smul]
      congr 1; simp; ring

/-- The part of degree `z`: the eigenspace of the degree operator for the complex number `z`. -/
abbrev degPart (r : ℕ) (z : ℂ) : Submodule ℂ (Fock r) := Module.End.eigenspace (degOp r) z

theorem mem_degPart {z : ℂ} {x : Fock r} : x ∈ degPart r z ↔ degOp r x = z • x :=
  Module.End.mem_eigenspace_iff

/-- The grading of the Fock superalgebra, as far as Lemma 3.1 needs it. -/
theorem exists_decomp (x : Fock r) : ∃ (c : ℂ) (y : ℕ → Fock r) (K : ℕ),
    (∀ N : ℕ, y N ∈ degPart r ((N : ℂ) + 1)) ∧
    x = algebraMap ℂ (Fock r) c + ∑ N ∈ Finset.range K, y N := by
  classical
  let I : Submodule ℂ (Fock r) := ⨆ N : ℕ, degPart r ((N : ℂ) + 1)
  have hmem : ∀ (N : ℕ) (x : Fock r), x ∈ degPart r ((N : ℂ) + 1) → x ∈ I := fun N x hx =>
    Submodule.mem_iSup_of_mem N hx
  have hmul : ∀ x ∈ I, ∀ y ∈ I, x * y ∈ I := by
    intro x hx y hy
    refine Submodule.iSup_induction _ (motive := fun x => x * y ∈ I) hx ?_ (by simp) ?_
    · intro N x hx
      refine Submodule.iSup_induction _ (motive := fun y => x * y ∈ I) hy ?_ (by simp) ?_
      · intro M y hy
        refine hmem (N + M + 1) _ ?_
        rw [mem_degPart] at hx hy ⊢
        rw [show degOp r (x * y) = _ from leib_genDer _ _ x y]
        rw [show genDer r _ id x = degOp r x from rfl, show genDer r _ id y = degOp r y from rfl,
          hx, hy, smul_mul_assoc, mul_smul_comm, ← add_smul]
        congr 1; push_cast; ring
      · intro a b ha hb; rw [mul_add]; exact I.add_mem ha hb
    · intro a b ha hb; rw [add_mul]; exact I.add_mem ha hb
  have key : ∃ c : ℂ, ∃ y ∈ I, x = algebraMap ℂ (Fock r) c + y := by
    induction x using fock_induction with
    | hc c => exact ⟨c, 0, I.zero_mem, by simp⟩
    | hb m i => exact ⟨0, _, hmem m _ (mem_degPart.2 (genDer_bos _ _ m i)), by simp⟩
    | hf m i => exact ⟨0, _, hmem m _ (mem_degPart.2 (genDer_fer _ _ m i)), by simp⟩
    | hadd x y hx hy =>
      obtain ⟨c, u, hu, rfl⟩ := hx
      obtain ⟨d, v, hv, rfl⟩ := hy
      exact ⟨c + d, u + v, I.add_mem hu hv, by rw [map_add]; abel⟩
    | hmul x y hx hy =>
      obtain ⟨c, u, hu, rfl⟩ := hx
      obtain ⟨d, v, hv, rfl⟩ := hy
      refine ⟨c * d, c • v + d • u + u * v,
        I.add_mem (I.add_mem (I.smul_mem _ hv) (I.smul_mem _ hu)) (hmul u hu v hv), ?_⟩
      rw [map_mul, show c • v = algebraMap ℂ (Fock r) c * v from Algebra.smul_def c v,
        show d • u = algebraMap ℂ (Fock r) d * u from Algebra.smul_def d u, Algebra.commutes d u]
      noncomm_ring
  obtain ⟨c, y, hy, rfl⟩ := key
  have : ∃ (z : ℕ → Fock r) (K : ℕ), (∀ N : ℕ, z N ∈ degPart r ((N : ℂ) + 1)) ∧
      y = ∑ N ∈ Finset.range K, z N := by
    obtain ⟨f, hf, hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hy
    refine ⟨f, f.support.sup id + 1, fun N => hf N, ?_⟩
    rw [← hs, Finsupp.sum]
    refine Finset.sum_subset (fun i hi => ?_) fun i _ hi => by simpa using hi
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  obtain ⟨z, K, hz, rfl⟩ := this
  exact ⟨c, z, K, hz, rfl⟩

/-- Independence of the parts of different degree. It reduces Lemma 3.1 to homogeneous elements. -/
theorem parts_eq_zero {y : ℕ → Fock r} {K : ℕ} {z : ℕ → ℂ} (hz : Function.Injective z)
    (hy : ∀ N : ℕ, y N ∈ degPart r (z N)) (h : ∑ N ∈ Finset.range K, y N = 0) :
    ∀ N ∈ Finset.range K, y N = 0 := by
  have hind : iSupIndep fun N => degPart r (z N) :=
    (Module.End.eigenspaces_iSupIndep (degOp r)).comp hz
  intro N hN
  refine Submodule.disjoint_def.1 (hind N) (y N) (hy N) ?_
  rw [← Finset.add_sum_erase _ _ hN, add_eq_zero_iff_eq_neg] at h
  rw [h]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun M hM => ?_)
  exact Submodule.mem_iSup_of_mem M (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hM) (hy M))

/-- There is nothing in degree `-1`. -/
theorem degPart_neg_one {x : Fock r} (hx : x ∈ degPart r (-1)) : x = 0 := by
  classical
  obtain ⟨c, y, K, hy, rfl⟩ := exists_decomp x
  set v : ℕ → Fock r := fun N => match N with
    | 0 => algebraMap ℂ (Fock r) c + ∑ N ∈ Finset.range K, y N
    | 1 => -algebraMap ℂ (Fock r) c
    | N + 2 => -y N with hv
  have hz : Function.Injective fun N : ℕ => (N : ℂ) - 1 := fun a b h => by
    simpa using h
  have hm : ∀ N : ℕ, v N ∈ degPart r ((N : ℂ) - 1) := by
    intro N
    match N with
    | 0 => simpa [hv] using hx
    | 1 =>
      refine Submodule.neg_mem _ (mem_degPart.2 ?_)
      rw [show degOp r _ = 0 from (leib_genDer _ _).map_const c]; simp
    | N + 2 =>
      refine Submodule.neg_mem _ ?_
      have := hy N
      rwa [show ((N + 2 : ℕ) : ℂ) - 1 = N + 1 by push_cast; ring]
  have hs : ∑ N ∈ Finset.range (K + 2), v N = 0 := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [hv, Finset.sum_neg_distrib]
    abel
  exact parts_eq_zero hz hm hs 0 (by simp)

section

variable {D : Fock r →ₗ[ℂ] Fock r} (hD : IsModeShift r D)
include hD

/-- Lemma 3.1 of the written proof for homogeneous elements, by the `sl₂` argument. -/
theorem eq_zero_of_deg {N : ℕ} {x : Fock r} (hx : x ∈ degPart r ((N : ℂ) + 1)) (h : D x = 0) :
    x = 0 := by
  have hdeg : ∀ k : ℕ, ((lowOp r) ^ k) x ∈ degPart r ((N : ℂ) + 1 - k) := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [mem_degPart] at ih ⊢
      have := LinearMap.congr_fun (deg_low (r := r)) ((lowOp r ^ k) x)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, ih, map_smul]
        at this
      rw [pow_succ', Module.End.mul_apply]
      rw [sub_eq_iff_eq_add.1 this, ← add_smul]
      congr 1; push_cast; ring
  have hDk : ∀ k : ℕ, D ((lowOp r ^ (k + 1)) x) =
      (-((k : ℂ) + 1) * (2 * (N + 1) - k)) • (lowOp r ^ k) x := by
    intro k
    induction k with
    | zero =>
      have := LinearMap.congr_fun (low_comm hD) x
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, h, map_zero,
        mem_degPart.1 hx, zero_sub, smul_smul] at this
      rw [zero_add, pow_one, pow_zero, Module.End.one_apply, neg_eq_iff_eq_neg.1 this, ← neg_smul]
      congr 1; push_cast; ring
    | succ k ih =>
      have := LinearMap.congr_fun (low_comm hD) ((lowOp r ^ (k + 1)) x)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, ih, map_smul,
        mem_degPart.1 (hdeg (k + 1)), smul_smul] at this
      rw [pow_succ' _ (k + 1), Module.End.mul_apply]
      have e : lowOp r ((lowOp r ^ k) x) = (lowOp r ^ (k + 1)) x := by
        rw [pow_succ', Module.End.mul_apply]
      rw [e] at this
      rw [← sub_eq_iff_eq_add'.2 (sub_eq_iff_eq_add.1 this)]
      push_cast
      module
  have hlast : (lowOp r ^ (N + 2)) x = 0 := degPart_neg_one (by
    have := hdeg (N + 2)
    rwa [show (N : ℂ) + 1 - (N + 2 : ℕ) = -1 by push_cast; ring] at this)
  have hdown : ∀ k, k ≤ N + 1 → (lowOp r ^ (k + 1)) x = 0 → (lowOp r ^ k) x = 0 := by
    intro k hk h0
    have := hDk k
    rw [h0, map_zero, eq_comm, smul_eq_zero] at this
    refine this.resolve_left (mul_ne_zero (neg_ne_zero.2 (by exact_mod_cast Nat.succ_ne_zero k)) ?_)
    rw [sub_ne_zero]
    intro hh
    have : 2 * (N + 1) = k := by exact_mod_cast hh
    omega
  have : ∀ k, k ≤ N + 2 → (lowOp r ^ (N + 2 - k)) x = 0 := by
    intro k
    induction k with
    | zero => intro _; exact hlast
    | succ k ih =>
      intro hk
      refine hdown _ (by omega) ?_
      have := ih (by omega)
      rwa [show N + 2 - (k + 1) + 1 = N + 2 - k by omega]
  simpa using this (N + 2) le_rfl

/-- Lemma 3.1 of the written proof. -/
theorem kernel_modeShift (x : Fock r) :
    D x = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ (Fock r) c := by
  constructor
  · intro h
    obtain ⟨c, y, K, hy, rfl⟩ := exists_decomp x
    refine ⟨c, ?_⟩
    rw [map_add, Leib.map_const hD.1, zero_add, map_sum] at h
    have hz : Function.Injective fun N : ℕ => (N : ℂ) + 2 := fun a b h => by simpa using h
    have hm : ∀ N : ℕ, D (y N) ∈ degPart r ((N : ℂ) + 2) := fun N => by
      have := LinearMap.congr_fun (deg_comm hD) (y N)
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, mem_degPart.1 (hy N), map_smul] at this
      rw [mem_degPart, sub_eq_iff_eq_add.1 this]
      module
    have h0 := parts_eq_zero hz hm h
    rw [Finset.sum_eq_zero fun N hN => eq_zero_of_deg hD (hy N) (h0 N hN), add_zero]
  · rintro ⟨c, rfl⟩
    exact Leib.map_const hD.1 c

end

/-- **The mode-shifting derivation is injective in positive degree.** On the Ramond Fock superalgebra
there is exactly one mode-shifting derivation `D`. Its kernel consists of the constants, which are the
part of degree `0`. It commutes with every algebra endomorphism `g` that acts on the upper indices of
all generators by one matrix `A`, the same for every mode and for both kinds of generators; these
include the action of the symplectic group `Sp(2r)`. -/
theorem ramond_derivation (r : ℕ) :
    (∃! D : Fock r →ₗ[ℂ] Fock r, IsModeShift r D) ∧
    ∀ D : Fock r →ₗ[ℂ] Fock r, IsModeShift r D →
      (∀ x, D x = 0 ↔ ∃ c : ℂ, x = algebraMap ℂ (Fock r) c) ∧
      ∀ (A : Matrix (Fin (2 * r)) (Fin (2 * r)) ℂ) (g : Fock r →ₐ[ℂ] Fock r),
        (∀ m i, g (bos r m i) = ∑ j, A j i • bos r m j) →
        (∀ m i, g (fer r m i) = ∑ j, A j i • fer r m j) →
        ∀ x, D (g x) = g (D x) := by
  refine ⟨⟨modeShift r, isModeShift_modeShift r, fun D hD => ?_⟩, fun D hD =>
    ⟨kernel_modeShift hD, fun A g hb hf x => ?_⟩⟩
  · have h := isModeShift_modeShift r
    exact Leib.ext hD.1 h.1 (fun m i => by rw [hD.2.1, h.2.1]) fun m i => by rw [hD.2.2, h.2.2]
  · induction x using fock_induction with
    | hc c => rw [AlgHom.commutes, Leib.map_const hD.1, map_zero]
    | hb m i =>
      rw [hb, map_sum, hD.2.1, map_smul, hb, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hD.2.1, smul_comm]
    | hf m i =>
      rw [hf, map_sum, hD.2.2, map_smul, hf, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hD.2.2, smul_comm]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hmul x y hx hy => rw [map_mul, hD.1, hx, hy, hD.1, map_add, map_mul, map_mul]

end

end OpenSuperstringRowOddColumnGap
