/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OpenSuperstringRowOddColumnGap.Scalar

/-!
# The Neveu-Schwarz gap sets

The case analysis of Theorem 2 of the written proof: weights with at least two distinct nonzero parts,
rectangles, single rows, single columns and the scalar.
-/

@[expose] public section

namespace OpenSuperstringRowOddColumnGap

open PowerSeries Finset

noncomputable section

variable {r : ℕ}

/-! ## Sequences that start at a given level -/

theorem gapSet_eq {α : Type*} [Zero α] [LinearOrder α] {s : ℕ} {m : ℕ → α} {N0 : ℕ}
    (h : IsFirstLevel s m N0) : gapSet s m = {d | m (N0 + d) = 0} := by
  ext d
  constructor
  · rintro ⟨N1, h1, h2⟩
    rwa [show N0 = N1 from h.unique h1]
  · intro h2; exact ⟨N0, h, h2⟩

theorem firstLevel_of {m f : ℕ → ℤ} {e : ℕ} (h : ∀ N, m N = if e ≤ N then f (N - e) else 0)
    (h0 : 0 < f 0) : IsFirstLevel 0 m e := by
  constructor
  · refine ⟨Nat.zero_le _, ?_⟩
    rw [h, ite_eq_left le_rfl, Nat.sub_self]; exact h0
  · rintro N ⟨-, hN⟩
    by_contra hc
    rw [h, ite_eq_right hc] at hN
    exact lt_irrefl _ hN

theorem gapSet_of {m f : ℕ → ℤ} {e : ℕ} (h : ∀ N, m N = if e ≤ N then f (N - e) else 0)
    (h0 : 0 < f 0) : gapSet 0 m = {d | f d = 0} := by
  rw [gapSet_eq (firstLevel_of h h0)]
  ext d
  simp only [Set.mem_ofPred_eq]
  rw [h, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem gapSet_empty_of {m f : ℕ → ℤ} {e : ℕ} (h : ∀ N, m N = if e ≤ N then f (N - e) else 0)
    (h0 : ∀ d, 0 < f d) : gapSet 0 m = ∅ := by
  rw [gapSet_of h (h0 0)]
  ext d
  simpa using (h0 d).ne'

theorem pos_of_step_two {f : ℕ → ℤ} (h0 : 0 < f 0) (h1 : 0 < f 1) (h2 : ∀ d, f d ≤ f (d + 2))
    (d : ℕ) : 0 < f d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    match d with
    | 0 => exact h0
    | 1 => exact h1
    | d + 2 => exact (ih d (by omega)).trans_le (h2 d)

/-! ## The multiplicities through the graded product -/

/-- The coefficient of `u^n` in the product `nsProduct r λ`, that is, without the leading power of `u`. -/
def pc (r : ℕ) (lam : Fin r → ℕ) (n : ℕ) : ℤ := coeff n (gprod (nsA r lam) (nsB r lam))

theorem pc_step (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (n : ℕ) :
    pc r lam n ≤ pc r lam (n + 4) := by
  have hB : 1 ≤ nsB r lam (2 * 2) := by rw [nsB_even]; have := betaT_two hr hlam; omega
  exact gprod_step _ _ (by norm_num) hB n

theorem pc_step_even (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (d : ℕ) :
    pc r lam (2 * d) ≤ pc r lam (2 * (d + 2)) := by
  rw [show 2 * (d + 2) = 2 * d + 4 by ring]; exact pc_step hr hlam _

theorem pc_step_odd (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (d : ℕ) :
    pc r lam (2 * d + 1) ≤ pc r lam (2 * (d + 2) + 1) := by
  rw [show 2 * (d + 2) + 1 = 2 * d + 1 + 4 by ring]; exact pc_step hr hlam _

theorem mNS_odd (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h0 : lam ≠ 0) {e : ℕ}
    (he : leadExp r lam = 2 * e + 1) (N : ℕ) :
    mNS r lam N = if e ≤ N then pc r lam (2 * (N - e)) else 0 := by
  rw [mNS, cNS_eq hr hlam h0, he, pc]
  split_ifs with h1 h2 h2
  · rw [show 2 * N + 1 - (2 * e + 1) = 2 * (N - e) by omega]
  · omega
  · omega
  · rfl

theorem mNS_even (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h0 : lam ≠ 0) {e : ℕ}
    (he : leadExp r lam = 2 * e) (N : ℕ) :
    mNS r lam N = if e ≤ N then pc r lam (2 * (N - e) + 1) else 0 := by
  rw [mNS, cNS_eq hr hlam h0, he, pc]
  split_ifs with h1 h2 h2
  · rw [show 2 * N + 1 - 2 * e = 2 * (N - e) + 1 by omega]
  · omega
  · omega
  · rfl

theorem nsA_one (lam : Fin r → ℕ) : nsA r lam 1 = (alphaT r lam 1).toNat := nsA_odd lam le_rfl

theorem nsB_one (lam : Fin r → ℕ) : nsB r lam 1 = 0 := nsB_odd' lam le_rfl

theorem pc_zero (r : ℕ) (lam : Fin r → ℕ) : pc r lam 0 = 1 := coeff_zero_gprod _ _

theorem pc_choose (r : ℕ) (lam : Fin r → ℕ) (k : ℕ) :
    (((alphaT r lam 1).toNat.choose k : ℕ) : ℤ) ≤ pc r lam k := by
  rw [← nsA_one]; exact choose_le_gprod _ _ (nsB_one lam) k

theorem pc_part (r : ℕ) (lam : Fin r → ℕ) {m : ℕ} (hm : 1 ≤ m) :
    alphaT r lam m ≤ pc r lam (2 * m - 1) := by
  have h := part_le_gprod (nsA r lam) (nsB r lam) (k := 2 * m - 1) (by omega)
  rw [nsA_odd lam hm] at h
  have : ((alphaT r lam m).toNat : ℤ) ≤ ((alphaT r lam m).toNat + nsB r lam (2 * m - 1) : ℕ) := by
    push_cast; omega
  exact (Int.self_le_toNat _).trans (this.trans h)

theorem pc_part_odd (r : ℕ) (lam : Fin r → ℕ) (d : ℕ) :
    alphaT r lam (d + 1) ≤ pc r lam (2 * d + 1) := by
  have h := pc_part r lam (Nat.le_add_left 1 d)
  rwa [show 2 * (d + 1) - 1 = 2 * d + 1 by omega] at h

theorem pc_low {lam : Fin r → ℕ} (h : betaT r lam 1 = 0) {n : ℕ} (hn : n ≤ 2) :
    pc r lam n = ((alphaT r lam 1).toNat.choose n : ℕ) := by
  have h2 : nsB r lam 2 = 0 := by
    have := nsB_even lam 1
    rwa [h] at this
  rw [← nsA_one]
  exact coeff_gprod_le_two _ _ (nsB_one lam) (nsA_even' lam 1) h2 hn

theorem pc_even (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h3 : 1 ≤ betaT r lam 3)
    {d : ℕ} (hd : 2 ≤ d) : 1 ≤ pc r lam (2 * d) := by
  have hB2 : 1 ≤ nsB r lam (2 * 2) := by rw [nsB_even]; have := betaT_two hr hlam; omega
  have hB3 : 1 ≤ nsB r lam (2 * 3) := by rw [nsB_even]; omega
  obtain ⟨i, j, hij⟩ : ∃ i j, d = 2 * i + 3 * j := by
    rcases Nat.even_or_odd' d with ⟨c, rfl | rfl⟩
    · exact ⟨c, 0, by omega⟩
    · exact ⟨c - 1, 1, by omega⟩
  have := two_sizes_le_gprod (nsA r lam) (nsB r lam) (k := 2 * 2) (l := 2 * 3) (by norm_num)
    (by norm_num) hB2 hB3 i j
  rw [pc, hij]
  rw [show 2 * (2 * i + 3 * j) = 2 * 2 * i + 2 * 3 * j by ring]
  exact this

/-- Finiteness of the first level in Theorem 2, except for the scalar. -/
theorem occurs (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h0 : lam ≠ 0) :
    ∃ N, 0 < mNS r lam N := by
  rcases Nat.even_or_odd' (leadExp r lam) with ⟨e, he | he⟩
  · obtain ⟨m, hm, hal⟩ := alphaT_large hr lam
    refine ⟨e + (m - 1), ?_⟩
    rw [mNS_even hr hlam h0 he, ite_eq_left (Nat.le_add_right _ _),
      show 2 * (e + (m - 1) - e) + 1 = 2 * m - 1 by omega]
    exact lt_of_lt_of_le (by omega) (pc_part r lam hm)
  · refine ⟨e, ?_⟩
    rw [mNS_odd hr hlam h0 he, ite_eq_left le_rfl, Nat.sub_self, mul_zero, pc_zero]
    norm_num

/-! ## Weights with at least two distinct nonzero parts -/

theorem growth_one (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h : 2 ≤ numParts lam)
    (N : ℕ) : mNS r lam N ≤ mNS r lam (N + 1) := by
  have h0 : lam ≠ 0 := fun h0 => by
    have h1 : numParts lam = 0 := by
      rw [numParts, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨h5, h6⟩ := mem_erase.1 hv
      obtain ⟨i, -, hi⟩ := mem_image.1 h6
      exact h5 (by rw [← hi, h0]; rfl)
    omega
  have := betaT_one hr hlam h0
  exact step_c hr hlam h0 le_rfl (by omega) (2 * N + 1)

theorem growth_two (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h0 : lam ≠ 0)
    (N : ℕ) : mNS r lam N ≤ mNS r lam (N + 2) := by
  have := step_c hr hlam h0 (show 1 ≤ 2 by norm_num) (betaT_two hr hlam) (2 * N + 1)
  rw [mNS, mNS, show 2 * (N + 2) + 1 = 2 * N + 1 + 2 * 2 by ring]
  exact this

theorem gapSet_growth {α : Type*} [Zero α] [LinearOrder α] {s : ℕ} {m : ℕ → α}
    (h : ∀ N, s ≤ N → m N ≤ m (N + 1)) : gapSet s m = ∅ := by
  ext d
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨N0, ⟨⟨h1, h2⟩, -⟩, h3⟩
  have : ∀ d, 0 < m (N0 + d) := fun d => by
    induction d with
    | zero => exact h2
    | succ d ih => exact ih.trans_le (h (N0 + d) (by omega))
  exact (this d).ne' h3

theorem gap_two_parts (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h : 2 ≤ numParts lam) :
    gapSet 0 (mNS r lam) = ∅ := gapSet_growth fun N _ => growth_one hr hlam h N

/-! ## Rectangles -/

theorem rect_antitone (r k h : ℕ) : Antitone (rect r k h) := fun i j hij => by
  have := Fin.le_def.1 hij
  rw [rect, rect]; split_ifs <;> omega

theorem rect_ne_zero (hr : 1 ≤ r) {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) : rect r k h ≠ 0 := fun h0 => by
  have := congrFun h0 ⟨0, hr⟩
  simp only [rect, Pi.zero_apply] at this
  rw [ite_eq_left (by omega)] at this
  omega

theorem numParts_rect (hr : 1 ≤ r) {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) :
    numParts (rect r k h) = 1 := by
  rw [numParts, Finset.card_eq_one]
  refine ⟨k, ?_⟩
  ext v
  simp only [mem_erase, mem_image, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h1, i, hi⟩
    rw [rect] at hi
    split_ifs at hi <;> omega
  · rintro rfl
    exact ⟨by omega, ⟨0, hr⟩, by rw [rect]; simp only; rw [ite_eq_left (by omega)]⟩

theorem betaT_one_rect (hr : 1 ≤ r) {k h : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) :
    betaT r (rect r k h) 1 = 0 := by
  rw [betaT_one hr (rect_antitone r k h) (rect_ne_zero hr hk hh), numParts_rect hr hk hh]; norm_num

theorem alphaT_rect_two (hr : 2 ≤ r) {k h : ℕ} (hk : 1 ≤ k) (hh : 2 ≤ h) {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ alphaT r (rect r k h) m :=
  alphaT_two_rows hr (by rw [rect]; simp only; rw [ite_eq_left (by omega)]; exact hk)
    (by rw [rect]; simp only; rw [ite_eq_left (by omega)]; exact hk) hm

/-- Case (a) of Section 2.2 of the written proof. -/
theorem gap_rect {k h : ℕ} (hk : 2 ≤ k) (hh : 2 ≤ h) (hhr : h ≤ r) :
    gapSet 0 (mNS r (rect r k h)) = ∅ := by
  have hr : 1 ≤ r := by omega
  have hl := rect_antitone r k h
  have h0 := rect_ne_zero hr (show 1 ≤ k by omega) (show 1 ≤ h by omega)
  have ha := alphaT_rect hr (show 1 ≤ k by omega) (show 1 ≤ h by omega) hhr
  have ha2 := alphaT_rect_two (show 2 ≤ r by omega) (show 1 ≤ k by omega) hh (le_refl 2)
  have hge : 2 ≤ alphaT r (rect r k h) 1 := by rw [ha]; split_ifs <;> omega
  rcases Nat.even_or_odd' (leadExp r (rect r k h)) with ⟨e, he | he⟩
  · refine gapSet_empty_of (f := fun d => pc r (rect r k h) (2 * d + 1)) (mNS_even hr hl h0 he)
      (pos_of_step_two ?_ ?_ (pc_step_odd hr hl))
    · have h1 := pc_part_odd r (rect r k h) 0
      simp only [zero_add, mul_zero] at h1 ⊢; omega
    · have h1 := pc_part_odd r (rect r k h) 1
      simp only [Nat.reduceAdd] at h1 ⊢; omega
  · refine gapSet_empty_of (f := fun d => pc r (rect r k h) (2 * d)) (mNS_odd hr hl h0 he)
      (pos_of_step_two ?_ ?_ (pc_step_even hr hl))
    · simp only [mul_zero, pc_zero]; norm_num
    · refine lt_of_lt_of_le ?_ (pc_choose r (rect r k h) 2)
      exact_mod_cast Nat.choose_pos (show 2 ≤ (alphaT r (rect r k h) 1).toNat by omega)

/-- Gives the first levels in cases (b) and (d). -/
theorem leadExp_col {h : ℕ} (hhr : h ≤ r) : leadExp r (col r h) = h := by
  have : leadExp r (col r h) = ∑ i : Fin r, if i.val < h then 1 else 0 := by
    rw [leadExp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [col, rect]
    split_ifs <;> simp
  rw [this, ← Finset.card_filter, card_fin_filter r fun i => i < h,
    show (range r).filter (fun i => i < h) = range h by
      ext i; simp only [mem_filter, mem_range]; omega, card_range]

/-- Gives the first levels in case (c). -/
theorem leadExp_row (hr : 1 ≤ r) {k : ℕ} (hk : 1 ≤ k) : leadExp r (row r k) = 2 * (k - 1) + 1 := by
  rw [leadExp, Finset.sum_eq_single (⟨0, hr⟩ : Fin r)]
  · rw [row, rect]
    simp only [Nat.lt_one_iff, ite_true]
    obtain ⟨k, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    rw [Finset.sum_range_succ', Nat.add_sub_cancel]
    simp [mul_comm]
  · intro i _ hi
    have : i.val ≠ 0 := fun h => hi (Fin.ext h)
    rw [row, rect, ite_eq_right (by omega)]; simp
  · intro h; exact absurd (mem_univ _) h

/-- Case (b) of Section 2.2 of the written proof. -/
theorem gap_even_col {h : ℕ} (hh : 2 ≤ h) (hhr : h ≤ r) (he : Even h) :
    gapSet 0 (mNS r (col r h)) = ∅ := by
  have hr : 1 ≤ r := by omega
  have hl := rect_antitone r 1 h
  have h0 := rect_ne_zero hr (le_refl 1) (show 1 ≤ h by omega)
  have ha := alphaT_rect hr (le_refl 1) (show 1 ≤ h by omega) hhr
  have hb := betaT_one_rect hr (le_refl 1) (show 1 ≤ h by omega)
  have ha2 := alphaT_rect_two (show 2 ≤ r by omega) (le_refl 1) hh (le_refl 2)
  have ha3 := alphaT_rect_two (show 2 ≤ r by omega) (le_refl 1) hh (show 2 ≤ 3 by norm_num)
  have h1' := pc_part_odd r (rect r 1 h) 0
  have h3 := pc_part_odd r (rect r 1 h) 1
  have h5 := pc_part_odd r (rect r 1 h) 2
  simp only [zero_add, mul_zero, Nat.reduceAdd, Nat.reduceMul] at h1' h3 h5
  have hE := leadExp_col hhr
  obtain ⟨e, he⟩ := he
  rw [show h = 2 * e by omega] at hE
  rw [col] at hE ⊢
  have hm := mNS_even hr hl h0 (by rw [← hE, show h = 2 * e by omega])
  rcases Nat.lt_or_ge h r with hlt | hge
  · rw [ite_eq_left hlt] at ha
    have ha1 : alphaT r (rect r 1 h) 1 = 0 := by rw [ha]; omega
    have h1 : pc r (rect r 1 h) 1 = 0 := by rw [pc_low hb (by norm_num), ha1]; rfl
    refine gapSet_empty_of (e := e + 1) (f := fun d => pc r (rect r 1 h) (2 * (d + 1) + 1))
      (fun N => ?_) (pos_of_step_two ?_ ?_ fun d => pc_step_odd hr hl (d + 1))
    · rw [hm]
      split_ifs with c1 c2 c2
      · simp only [show 2 * (N - (e + 1) + 1) + 1 = 2 * (N - e) + 1 by omega]
      · rw [show N - e = 0 by omega]; exact h1
      · omega
      · rfl
    · simp only [zero_add, Nat.reduceAdd, Nat.reduceMul]; omega
    · simp only [Nat.reduceAdd, Nat.reduceMul]; omega
  · rw [ite_eq_right (by omega)] at ha
    refine gapSet_empty_of (f := fun d => pc r (rect r 1 h) (2 * d + 1)) hm
      (pos_of_step_two ?_ ?_ (pc_step_odd hr hl))
    · simp only [zero_add, mul_zero]; omega
    · simp only [Nat.reduceAdd, Nat.reduceMul]; omega

/-- The common argument of cases (c) and (d) of Section 2.2 of the written proof. -/
theorem gap_one (hr : 1 ≤ r) {k h e : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hE : leadExp r (rect r k h) = 2 * e + 1) (ha : alphaT r (rect r k h) 1 ≤ 1)
    (h3 : 1 ≤ betaT r (rect r k h) 3) :
    IsFirstLevel 0 (mNS r (rect r k h)) e ∧ mNS r (rect r k h) (e + 1) = 0 ∧
      (∀ N, e + 2 ≤ N → 0 < mNS r (rect r k h) N) ∧ gapSet 0 (mNS r (rect r k h)) = {1} := by
  have hl := rect_antitone r k h
  have hm := mNS_odd hr hl (rect_ne_zero hr hk hh) hE
  have h1 : pc r (rect r k h) 2 = 0 := by
    rw [pc_low (betaT_one_rect hr hk hh) le_rfl, Nat.choose_eq_zero_of_lt (by omega)]; rfl
  have h0 : (0 : ℤ) < pc r (rect r k h) (2 * 0) := by rw [mul_zero, pc_zero]; norm_num
  have hp : ∀ d, 2 ≤ d → 0 < pc r (rect r k h) (2 * d) := fun d hd => by
    have := pc_even hr hl h3 hd; omega
  refine ⟨firstLevel_of (f := fun d => pc r (rect r k h) (2 * d)) hm h0, ?_, fun N hN => ?_, ?_⟩
  · rw [hm, ite_eq_left (by omega), Nat.add_sub_cancel_left]; exact h1
  · rw [hm, ite_eq_left (by omega)]; exact hp _ (by omega)
  · rw [gapSet_of (f := fun d => pc r (rect r k h) (2 * d)) hm h0]
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hd
      by_contra hne
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · exact h0.ne' hd
      · exact (hp d (by omega)).ne' hd
    · rintro rfl; exact h1

theorem betaT_three_row (hr : 1 ≤ r) {k : ℕ} : 1 ≤ betaT r (rect r k 1) 3 := by
  refine betaT_three hr (rect_antitone r k 1) fun i _ => ?_
  rcases Nat.lt_or_ge r 2 with h | h
  · exact Or.inl (by omega)
  · refine Or.inr ⟨⟨0, hr⟩, Or.inl ?_⟩
    rw [ell, rect, Fin.val_rev]
    simp only
    rw [ite_eq_right (by omega)]

theorem betaT_three_col {h : ℕ} (hh : 3 ≤ h) (hhr : h ≤ r) : 1 ≤ betaT r (rect r 1 h) 3 := by
  refine betaT_three (by omega) (rect_antitone r 1 h) fun i _ => Or.inr ?_
  rcases Nat.lt_or_ge h r with hlt | hge
  · refine ⟨⟨0, by omega⟩, Or.inl ?_⟩
    rw [ell, rect, Fin.val_rev]
    simp only
    rw [ite_eq_right (by omega)]
  · refine ⟨⟨1, by omega⟩, Or.inr ?_⟩
    rw [ell, rect, Fin.val_rev]
    simp only
    rw [ite_eq_left (by omega)]

/-- Case (c), without the rows treated in `gap_row_one`. -/
theorem gap_row (hr : 1 ≤ r) {k : ℕ} (hk : 1 ≤ k) (h : r = 1 → k = 1) :
    gapSet 0 (mNS r (row r k)) = {1} := by
  refine (gap_one hr hk le_rfl (leadExp_row hr hk) ?_ (betaT_three_row hr)).2.2.2
  rw [alphaT_rect hr hk le_rfl hr]
  split_ifs <;> omega

/-- The remaining rows of case (c). -/
theorem gap_row_one {k : ℕ} (hk : 2 ≤ k) : gapSet 0 (mNS 1 (row 1 k)) = ∅ := by
  have hl := rect_antitone 1 k 1
  have ha := alphaT_rect (le_refl 1) (show 1 ≤ k by omega) le_rfl le_rfl
  rw [ite_eq_right (lt_irrefl _)] at ha
  have hE : leadExp 1 (rect 1 k 1) = 2 * (k - 1) + 1 := leadExp_row le_rfl (show 1 ≤ k by omega)
  have hm := mNS_odd le_rfl hl (rect_ne_zero le_rfl (show 1 ≤ k by omega) le_rfl) hE
  refine gapSet_empty_of (f := fun d => pc 1 (rect 1 k 1) (2 * d)) hm
    (pos_of_step_two ?_ ?_ (pc_step_even le_rfl hl))
  · simp only [mul_zero, pc_zero]; norm_num
  · refine lt_of_lt_of_le ?_ (pc_choose 1 (rect 1 k 1) 2)
    exact_mod_cast Nat.choose_pos (show 2 ≤ (alphaT 1 (rect 1 k 1) 1).toNat by rw [ha]; omega)

/-- Case (d), with the levels that Corollary 1 uses. -/
theorem gap_odd_col_full {h e : ℕ} (hh : 3 ≤ h) (hhr : h ≤ r) (he : h = 2 * e + 1) :
    IsFirstLevel 0 (mNS r (col r h)) e ∧ mNS r (col r h) (e + 1) = 0 ∧
      (∀ N, e + 2 ≤ N → 0 < mNS r (col r h) N) ∧ gapSet 0 (mNS r (col r h)) = {1} := by
  refine gap_one (by omega) le_rfl (by omega) ((leadExp_col hhr).trans he) ?_
    (betaT_three_col hh hhr)
  rw [alphaT_rect (by omega) le_rfl (by omega) hhr]
  split_ifs <;> omega

/-- The case list of Theorem 2 is exhaustive. -/
theorem trichotomy {lam : Fin r → ℕ} (hlam : Antitone lam) :
    lam = 0 ∨ (∃ k h, 1 ≤ k ∧ 1 ≤ h ∧ h ≤ r ∧ lam = rect r k h) ∨ 2 ≤ numParts lam := by
  by_cases h0 : lam = 0
  · exact Or.inl h0
  refine Or.inr ?_
  by_cases h2 : 2 ≤ numParts lam
  · exact Or.inr h2
  refine Or.inl ?_
  have h1 : numParts lam = 1 := by have := numParts_pos h0; omega
  obtain ⟨k, hk⟩ := Finset.card_eq_one.1 h1
  have hval : ∀ i, lam i ≠ 0 → lam i = k := fun i hi =>
    mem_singleton.1 (hk ▸ mem_erase.2 ⟨hi, mem_image_of_mem _ (mem_univ i)⟩)
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 h0
  have hk0 : 1 ≤ k := by have := hval i0 hi0; have h' : lam i0 ≠ 0 := hi0; omega
  refine ⟨k, (Finset.univ.filter fun i : Fin r => lam i ≠ 0).card, hk0,
    Finset.card_pos.2 ⟨i0, by simpa using hi0⟩, by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin r => lam i ≠ 0), ?_⟩
  funext i
  have key : lam i ≠ 0 ↔ i.val < (Finset.univ.filter fun i : Fin r => lam i ≠ 0).card := by
    constructor
    · intro hi
      have : (Finset.Iic i).card ≤ (Finset.univ.filter fun i : Fin r => lam i ≠ 0).card :=
        Finset.card_le_card fun j hj => by
          have := hlam (mem_Iic.1 hj)
          simp only [mem_filter, mem_univ, true_and]; omega
      rw [Fin.card_Iic] at this; omega
    · intro hi hz
      have : (Finset.univ.filter fun i : Fin r => lam i ≠ 0).card ≤ (Finset.Iio i).card :=
        Finset.card_le_card fun j hj => by
          have h3 := (mem_filter.1 hj).2
          rw [mem_Iio]
          by_contra hc
          have := hlam (not_lt.1 hc)
          omega
      rw [Fin.card_Iio] at this; omega
  rw [rect]
  split_ifs with h
  · exact hval i (key.2 h)
  · by_contra hc; exact h (key.1 hc)

/-! ## The scalar -/

theorem scalar_level_zero (hr : 1 ≤ r) : mNS r 0 0 = -1 := cNS_zero_one hr

/-- Part 4 of Lemma 2.1. -/
theorem scalar_gap (hr : 1 ≤ r) : IsFirstLevel 0 (mNS r 0) (min r 3) ∧
    gapSet 0 (mNS r 0) = (if r = 2 ∨ r = 4 then ∅ else {1}) := by
  have hz := scalar_level_zero hr
  have ht : ∀ N, 5 ≤ N → 0 < mNS r 0 N := fun N hN => by have := scalar_tail hr hN; omega
  have first : ∀ N0, 0 < mNS r 0 N0 → (∀ N < N0, mNS r 0 N ≤ 0) → IsFirstLevel 0 (mNS r 0) N0 :=
    fun N0 h1 h2 => ⟨⟨Nat.zero_le _, h1⟩, fun N hN => by
      by_contra hc
      have := h2 N (by omega); have := hN.2; omega⟩
  have gap1 : ∀ N0, IsFirstLevel 0 (mNS r 0) N0 → mNS r 0 (N0 + 1) = 0 →
      (∀ N, N0 + 2 ≤ N → 0 < mNS r 0 N) → gapSet 0 (mNS r 0) = {1} := fun N0 h1 h2 h3 => by
    rw [gapSet_eq h1]
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hd
      by_contra hne
      rcases Nat.eq_zero_or_pos d with rfl | hpos
      · exact h1.1.2.ne' hd
      · exact (h3 (N0 + d) (by omega)).ne' hd
    · rintro rfl; exact h2
  have gap0 : ∀ N0, IsFirstLevel 0 (mNS r 0) N0 → (∀ N, N0 ≤ N → 0 < mNS r 0 N) →
      gapSet 0 (mNS r 0) = ∅ := fun N0 h1 h3 => by
    rw [gapSet_eq h1]
    ext d
    simpa using (h3 (N0 + d) (by omega)).ne'
  obtain rfl | rfl | rfl | rfl | h5 : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ 5 ≤ r := by omega
  · obtain ⟨l1, l2, l3, l4⟩ := levels_one
    have hf := first 1 (by omega) fun N hN => by interval_cases N; omega
    refine ⟨hf, ?_⟩
    rw [ite_eq_right (by norm_num)]
    exact gap1 1 hf l2 fun N hN => by
      rcases Nat.lt_or_ge N 5 with h | h
      · interval_cases N <;> omega
      · exact ht N h
  · obtain ⟨l1, l2, l3, l4⟩ := levels_two
    have hf := first 2 (by omega) fun N hN => by interval_cases N <;> omega
    refine ⟨hf, ?_⟩
    rw [ite_eq_left (by norm_num)]
    exact gap0 2 hf fun N hN => by
      rcases Nat.lt_or_ge N 5 with h | h
      · interval_cases N <;> omega
      · exact ht N h
  · obtain ⟨l1, l2, l3, l4⟩ := levels_three
    have hf := first 3 (by omega) fun N hN => by interval_cases N <;> omega
    refine ⟨hf, ?_⟩
    rw [ite_eq_right (by norm_num)]
    exact gap1 3 hf l4 fun N hN => by
      rcases Nat.lt_or_ge N 5 with h | h
      · interval_cases N
      · exact ht N h
  · obtain ⟨l1, l2, l3, l4⟩ := levels_four
    have hf := first 3 (by omega) fun N hN => by interval_cases N <;> omega
    refine ⟨hf, ?_⟩
    rw [ite_eq_left (by norm_num)]
    exact gap0 3 hf fun N hN => by
      rcases Nat.lt_or_ge N 5 with h | h
      · interval_cases N <;> omega
      · exact ht N h
  · obtain ⟨l1, l2, l3, l4⟩ := levels_five h5
    have hf := first 3 (by omega) fun N hN => by interval_cases N <;> omega
    rw [min_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨hf, gap1 3 hf l4 fun N hN => by
      rcases Nat.lt_or_ge N 5 with h | h
      · interval_cases N
      · exact ht N h⟩

/-! ## The massless level -/

theorem leadExp_pos (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h0 : lam ≠ 0) :
    1 ≤ leadExp r lam := by
  have h := lam_top_pos hr hlam h0
  refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin r => ∑ j ∈ range (lam i),
    if j ≤ i.val then 2 * j + 1 else 2 * (i.val + 1)) (fun _ _ => Nat.zero_le _)
    (mem_univ (⟨0, hr⟩ : Fin r)))
  refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
    if j ≤ 0 then 2 * j + 1 else 2 * (0 + 1)) (fun _ _ => Nat.zero_le _) (mem_range.2 h))
  simp

theorem leadExp_one (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h0 : lam ≠ 0)
    (h : leadExp r lam ≤ 1) : lam = row r 1 := by
  have h1 := lam_top_pos hr hlam h0
  have hrow : ∀ i : Fin r, lam i ≤ ∑ j ∈ range (lam i),
      if j ≤ i.val then 2 * j + 1 else 2 * (i.val + 1) := fun i => by
    have := Finset.card_nsmul_le_sum (range (lam i))
      (fun j => if j ≤ i.val then 2 * j + 1 else 2 * (i.val + 1)) 1 fun j _ => by
        split_ifs <;> omega
    simpa using this
  have h2 : ∑ i, lam i ≤ 1 := (Finset.sum_le_sum fun i _ => hrow i).trans h
  have h3 := Finset.add_sum_erase univ lam (mem_univ (⟨0, hr⟩ : Fin r))
  funext i
  rw [row, rect]
  split_ifs with h4
  · rw [show i = ⟨0, hr⟩ from Fin.ext (by simp only; omega)]; omega
  · have := Finset.single_le_sum (f := lam) (fun _ _ => Nat.zero_le _)
      (mem_erase.2 ⟨fun h5 => h4 (by rw [h5]; simp only; omega), mem_univ i⟩ :
        i ∈ univ.erase (⟨0, hr⟩ : Fin r))
    omega

theorem level_zero (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) :
    mNS r lam 0 = if lam = 0 then -1 else if lam = row r 1 then 1 else 0 := by
  split_ifs with h0 h1
  · rw [h0]; exact scalar_level_zero hr
  · have hE := leadExp_row hr (le_refl 1)
    rw [← h1] at hE
    rw [mNS, cNS_eq hr hlam h0, hE]
    exact coeff_zero_gprod _ _
  · rw [mNS, cNS_eq hr hlam h0, ite_eq_right]
    intro h
    exact h1 (leadExp_one hr hlam h0 h)

theorem vector_massive (hr : 1 ≤ r) :
    IsFirstLevel 1 (mNS r (row r 1)) 2 ∧ gapSet 1 (mNS r (row r 1)) = ∅ := by
  obtain ⟨-, h1, h2, -⟩ := gap_one hr le_rfl le_rfl (leadExp_row hr (le_refl 1)) (by
    rw [alphaT_rect hr le_rfl le_rfl hr]; split_ifs <;> omega) (betaT_three_row hr)
  have hf : IsFirstLevel 1 (mNS r (row r 1)) 2 := by
    refine ⟨⟨by norm_num, h2 2 (by norm_num)⟩, fun N hN => ?_⟩
    by_contra hc
    have h3 : N = 1 := by have := hN.1; omega
    have h4 := hN.2
    rw [h3] at h4
    exact h4.ne' h1
  refine ⟨hf, ?_⟩
  rw [gapSet_eq hf]
  ext d
  exact ⟨fun h => ((h2 (2 + d) (by omega)).ne' h).elim, fun h => h.elim⟩

theorem massive_same (hr : 1 ≤ r) {lam : Fin r → ℕ} (hlam : Antitone lam) (h1 : lam ≠ row r 1) :
    (∀ N0, IsFirstLevel 1 (mNS r lam) N0 ↔ IsFirstLevel 0 (mNS r lam) N0) ∧
      gapSet 1 (mNS r lam) = gapSet 0 (mNS r lam) := by
  have h0 : mNS r lam 0 ≤ 0 := by
    rw [level_zero hr hlam]; split_ifs <;> norm_num
  have hs : {N | 1 ≤ N ∧ 0 < mNS r lam N} = {N | 0 ≤ N ∧ 0 < mNS r lam N} := by
    ext N
    simp only [Set.mem_ofPred_eq]
    refine ⟨fun h => ⟨Nat.zero_le _, h.2⟩, fun h => ⟨?_, h.2⟩⟩
    by_contra hc
    have h2 := h.2
    rw [show N = 0 by omega] at h2
    omega
  have hiff : ∀ N0, IsFirstLevel 1 (mNS r lam) N0 ↔ IsFirstLevel 0 (mNS r lam) N0 := fun N0 => by
    rw [IsFirstLevel, IsFirstLevel, hs]
  refine ⟨hiff, ?_⟩
  ext d
  simp only [gapSet, Set.mem_ofPred_eq, hiff]

end

end OpenSuperstringRowOddColumnGap
