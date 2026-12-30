/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.Counts
public import OpenSuperstringRowOddColumnGap.ExponentSum

/-!
# Bounds for the numbers of pairs

Bounds for `D_-` and `D_+` of a strictly increasing sequence of positive numbers of one parity, and the
number of distinct nonzero parts. This is the combinatorial part of Lemma 1.2 of the written proof, in a form
that also covers the Ramond sector.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open Finset

variable {r : ℕ}

theorem Dm_add_card {a : Fin r → ℕ} (hm : StrictMono a) {k : ℕ} (Z : Finset (Fin r))
    (hZ : ∀ j ∈ Z, ∀ i, a j ≠ a i + 2 * k) : Dm a k + Z.card ≤ r := by
  have h1 : Dm a k ≤ (univ \ Z).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.2) (fun p hp => ?_) ?_
    · have := (mem_filter.1 hp).2
      exact mem_sdiff.2 ⟨mem_univ _, fun h => hZ _ h p.1 this.2⟩
    · intro p hp q hq h
      have h1 := (mem_filter.1 hp).2.2
      have h2 := (mem_filter.1 hq).2.2
      simp only at h
      rw [h] at h1
      exact Prod.ext (hm.injective (by omega)) h
  have h2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega

theorem Dm_succ_le (hr : 1 ≤ r) {a : Fin r → ℕ} (hm : StrictMono a) {k : ℕ} (hk : 1 ≤ k) :
    Dm a k + 1 ≤ r := by
  refine Dm_add_card hm {⟨0, hr⟩} fun j hj i => ?_
  rw [mem_singleton.1 hj]
  have := hm.monotone (show (⟨0, hr⟩ : Fin r) ≤ i from Nat.zero_le _)
  omega

theorem Dp_inj {a : Fin r → ℕ} (hm : StrictMono a) (k : ℕ) : Set.InjOn (fun p : Fin r × Fin r => p.1)
    (Finset.univ.filter fun p : Fin r × Fin r => p.1 < p.2 ∧ a p.1 + a p.2 = 2 * k) := by
  intro p hp q hq h
  have h1 := (mem_filter.1 hp).2.2
  have h2 := (mem_filter.1 hq).2.2
  simp only at h
  rw [h] at h1
  exact Prod.ext h (hm.injective (by omega))

theorem Dp_le_half {o : ℕ} {a : Fin r → ℕ} (hm : StrictMono a) (ha : ∀ i, 1 ≤ a i)
    (hp : ∀ i, a i % 2 = o) (k : ℕ) : Dp a k ≤ k / 2 := by
  refine le_of_le_of_eq (Finset.card_le_card_of_injOn (t := Icc 1 (k / 2))
    (fun p => (a p.1 + 1) / 2) (fun p hp' => ?_) ?_) (by simp)
  · obtain ⟨h1, h2⟩ := (mem_filter.1 hp').2
    have := hm h1; have := ha p.1; have := hp p.1; have := hp p.2
    refine mem_coe.2 (mem_Icc.2 ⟨?_, ?_⟩) <;> simp only <;> omega
  · intro p hp' q hq h
    refine Dp_inj hm k hp' hq (hm.injective ?_)
    have := hp p.1; have := hp q.1
    change (a p.1 + 1) / 2 = (a q.1 + 1) / 2 at h
    change a p.1 = a q.1
    omega

theorem Dp_le {a : Fin r → ℕ} (hm : StrictMono a) (k : ℕ) : Dp a k ≤ r := by
  have := Finset.card_le_card_of_injOn (t := univ) (fun p : Fin r × Fin r => p.1)
    (fun _ _ => mem_coe.2 (mem_univ _)) (Dp_inj hm k)
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem Ccount_le (r : ℕ) {k : ℕ} (hk : k ≤ 2 * r - 1) : Ccount r k ≤ r + 1 - k / 2 := by
  rw [Ccount]; split_ifs <;> omega

/-- The strict bound for `k ≥ 2`. -/
theorem total_lt (hr : 1 ≤ r) {o : ℕ} {a : Fin r → ℕ} (hm : StrictMono a) (ha : ∀ i, 1 ≤ a i)
    (hp : ∀ i, a i % 2 = o) {k : ℕ} (hk : 2 ≤ k) : Ccount r k + Dm a k + Dp a k + 1 ≤ 2 * r := by
  have h1 := Dm_succ_le hr hm (show 1 ≤ k by omega)
  have h2 := Dp_le_half hm ha hp k
  have h3 := Dp_le hm k
  have h4 : Ccount r k ≤ r + 1 - k / 2 ∧ (2 * r - 1 < k → Ccount r k = 0) := by
    rw [Ccount]; split_ifs <;> omega
  rcases Nat.eq_zero_or_pos (Dp a k) with h | h
  · omega
  · obtain ⟨p, hp'⟩ := Finset.card_pos.1 h
    obtain ⟨h5, h6⟩ := (mem_filter.1 hp').2
    have h7 := Dm_add_card hm (k := k) {p.1, p.2} fun j hj i => by
      have := ha i; have := ha p.1; have := ha p.2
      rcases mem_insert.1 hj with rfl | hj
      · omega
      · rw [mem_singleton.1 hj]; omega
    rw [Finset.card_pair (ne_of_lt h5)] at h7
    omega

theorem Dp_one {a : Fin r → ℕ} (hm : StrictMono a) (ha : ∀ i, 1 ≤ a i) : Dp a 1 = 0 := by
  rw [Dp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p - ⟨h1, h2⟩
  have := hm h1; have := ha p.1; omega

/-- The sequence `2 (λ_a + r - a) + c` in increasing order. -/
def shifted (c : ℕ) (lam : Fin r → ℕ) (i : Fin r) : ℕ := 2 * (lam (Fin.rev i) + i.val) + c

theorem shifted_strictMono (c : ℕ) {lam : Fin r → ℕ} (h : Antitone lam) :
    StrictMono (shifted c lam) := fun i j hij => by
  have h1 := h (Fin.rev_le_rev.2 hij.le)
  have := Fin.lt_def.1 hij
  rw [shifted, shifted]; omega

/-- The number of distinct values, counted by the indices at which a value occurs first. -/
theorem card_image_first (f : Fin r → ℕ) : (Finset.univ.image f).card =
    (Finset.univ.filter fun i : Fin r => ∀ j < i, f j ≠ f i).card := by
  rw [← Finset.card_image_of_injOn (s := Finset.univ.filter fun i : Fin r => ∀ j < i, f j ≠ f i)
    (f := f)]
  · congr 1
    ext v
    simp only [mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      have hne : (Finset.univ.filter fun j : Fin r => f j = f i).Nonempty := ⟨i, by simp⟩
      refine ⟨_, fun j hj h => ?_, (mem_filter.1 (Finset.min'_mem _ hne)).2⟩
      have h1 := (mem_filter.1 (Finset.min'_mem _ hne)).2
      exact absurd (Finset.min'_le _ j (by simpa using h.trans h1)) (not_le.2 hj)
    · rintro ⟨i, -, h⟩; exact ⟨i, h⟩
  · intro i hi j hj h
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd h ((mem_filter.1 hj).2 i h1)
    · exact h1
    · exact absurd h.symm ((mem_filter.1 hi).2 j h1)

/-- The count behind Lemma 1.2, part 3. A pair at distance two comes from two equal neighbouring entries of
`λ`, and the last summand only records whether `λ` has a zero entry, not how many. -/
theorem parts_count (hr : 1 ≤ r) (c : ℕ) {lam : Fin r → ℕ} (h : Antitone lam) :
    Dm (shifted c lam) 1 + numParts lam + (if lam (Fin.rev ⟨0, hr⟩) = 0 then 1 else 0) = r := by
  set f : Fin r → ℕ := fun i => lam (Fin.rev i) with hf
  have hfm : Monotone f := fun i j hij => h (Fin.rev_le_rev.2 hij)
  have h1 : Dm (shifted c lam) 1 = (Finset.univ.filter fun i : Fin r => ¬ ∀ j < i, f j ≠ f i).card := by
    refine Finset.card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p hp q hq hpq => ?_) fun i hi => ?_
    · obtain ⟨h1, h2⟩ := (mem_filter.1 hp).2
      simp only [mem_filter, mem_univ, true_and, not_forall]
      refine ⟨p.1, h1, not_not.2 ?_⟩
      have h3 := hfm h1.le
      have := Fin.lt_def.1 h1
      simp only [shifted] at h2
      change lam (Fin.rev p.1) = lam (Fin.rev p.2)
      change lam (Fin.rev p.1) ≤ lam (Fin.rev p.2) at h3
      omega
    · have h1 := (mem_filter.1 hp).2.2
      have h2 := (mem_filter.1 hq).2.2
      rw [hpq] at h1
      exact Prod.ext ((shifted_strictMono c h).injective (by omega)) hpq
    · simp only [mem_filter, mem_univ, true_and, not_forall, not_not] at hi
      obtain ⟨j, hj, hji⟩ := hi
      have h3 := Fin.lt_def.1 hj
      refine ⟨(⟨i.val - 1, by omega⟩, i), ?_, rfl⟩
      have h4 : f ⟨i.val - 1, by omega⟩ ≤ f i := hfm (Fin.le_def.2 (by simp))
      have h5 : f j ≤ f ⟨i.val - 1, by omega⟩ := hfm (Fin.le_def.2 (by simp only; omega))
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨Fin.lt_def.2 (by simp only; omega), ?_⟩
      simp only [shifted]
      simp only [hf] at h4 h5 hji
      omega
  have h2 : (Finset.univ.image lam) = Finset.univ.image f := by
    ext v
    simp only [mem_image, mem_univ, true_and, hf]
    exact ⟨fun ⟨i, hi⟩ => ⟨Fin.rev i, by rwa [Fin.rev_rev]⟩, fun ⟨i, hi⟩ => ⟨_, hi⟩⟩
  have h3 : numParts lam + (if lam (Fin.rev ⟨0, hr⟩) = 0 then 1 else 0) =
      (Finset.univ.image f).card := by
    rw [numParts, h2]
    split_ifs with h0
    · exact Finset.card_erase_add_one (mem_image.2 ⟨⟨0, hr⟩, mem_univ _, h0⟩)
    · rw [Finset.erase_eq_of_notMem, add_zero]
      intro hmem
      obtain ⟨i, -, hi⟩ := mem_image.1 hmem
      have := hfm (show (⟨0, hr⟩ : Fin r) ≤ i from Nat.zero_le _)
      apply h0
      simp only [hf] at this hi
      omega
  rw [add_assoc, h3, h1, card_image_first, add_comm]
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin r)))
    fun i : Fin r => ∀ j < i, f j ≠ f i
  rwa [Finset.card_univ, Fintype.card_fin] at this

theorem numParts_pos {lam : Fin r → ℕ} (h : lam ≠ 0) : 1 ≤ numParts lam := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Finset.card_pos.2 ⟨lam i, mem_erase.2 ⟨hi, mem_image_of_mem _ (mem_univ _)⟩⟩

theorem lam_top_pos (hr : 1 ≤ r) {lam : Fin r → ℕ} (h : Antitone lam) (h0 : lam ≠ 0) :
    1 ≤ lam ⟨0, hr⟩ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have := h (show (⟨0, hr⟩ : Fin r) ≤ i from Nat.zero_le _)
  have hi' : lam i ≠ 0 := hi
  omega

end OpenSuperstringRowOddColumnGap
