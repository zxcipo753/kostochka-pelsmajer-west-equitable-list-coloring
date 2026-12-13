module

public import KPW2003.Census

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003.Census

variable {V C : Type} [DecidableEq V] [DecidableEq C] {F : Frame V C}
  (B : Census F) {G Q : Finset C} {κ : ℕ} {t : C}

def bit (D : Finset C) (t : C) : ℕ := if t ∈ D then 1 else 0

theorem bit_sum {D A : Finset C} (h : D ⊆ A) :
    (∑ i ∈ A, (bit D i : ℚ)) = D.card := by
  have he : (∑ i ∈ A, bit D i) = D.card := (card_eq_sum_ite h).symm
  exact_mod_cast he

noncomputable def one (F : Frame V C) (p : ℚ) := max 0 (p - ((F.b : ℚ) + 1))
noncomputable def two (F : Frame V C) (p : ℚ) := max 0 (p - 2 * ((F.b : ℚ) + 2))

noncomputable def amount (G : Finset C) (κ : ℕ) (t : C) : ℚ :=
  (F.n t : ℚ) - (if t ∈ F.ctrl then (B.x t : ℚ) else 0) + bit G t -
    (κ : ℚ) * bit F.exc t

noncomputable def credit (p : ℚ) (G Q : Finset C) (t : C) : ℚ :=
  F.m * ((if t ∈ F.ctrl then (F.n t : ℚ) else 0) - F.d * (bit Q t : ℚ)) -
  p * ((if t ∈ F.ctrl then (B.x t : ℚ) else 0) + bit G t - bit Q t) +
  (F.m * ((F.m : ℚ) + 1 - p)) * bit F.exc t +
  one F p * bit B.singles t + two F p * bit B.doubles t

set_option maxHeartbeats 1800000 in
theorem star_credit (ht : t ∈ F.ctrl) (p : ℚ) (hg : Q ⊆ G) :
    one F p * bit B.singles t + two F p * bit B.doubles t ≤
      max 0 (p - F.outgoing t) * ((B.x t : ℚ) + bit G t - bit Q t) := by
  have hm : bit Q t ≤ bit G t := by
    unfold bit
    by_cases hq : t ∈ Q
    · rw [ite_eq_left hq, ite_eq_left (hg hq)]
    rw [ite_eq_right hq]
    exact Nat.zero_le _
  have hm' : (bit Q t : ℚ) ≤ bit G t := by exact_mod_cast hm
  have hp : 0 ≤ max 0 (p - F.outgoing t) := le_max_left ..
  have star := F.star_out (F.ctrl_root ht)
  change (F.outgoing t : ℚ) ≤ (F.n t : ℚ) * (F.b + (F.n t : ℚ)) at star
  have hlow : t ∈ B.tight →
      max 0 (p - F.outgoing t) ≤ max 0 (p - F.outgoing t) *
        ((B.x t : ℚ) + bit G t - bit Q t) := by
    intro h
    have hx : (1 : ℚ) ≤ B.x t := by
      rw [(mem_filter.mp h).2, Nat.cast_add, Nat.cast_one]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact le_mul_of_one_le_right hp (by linarith)
  by_cases h1 : t ∈ B.singles
  · have hn := disjoint_left.mp B.dis h1
    simp only [bit, ite_eq_left h1, ite_eq_right hn, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, add_zero]
    rw [(mem_filter.mp h1).2, Nat.cast_one, one_mul] at star
    exact (max_le_max le_rfl (sub_le_sub_left star p)).trans (hlow (B.one_sub h1))
  by_cases h2 : t ∈ B.doubles
  · simp only [bit, ite_eq_right h1, ite_eq_left h2, Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, zero_add]
    rw [(mem_filter.mp h2).2, Nat.cast_ofNat] at star
    exact (max_le_max le_rfl (sub_le_sub_left star p)).trans (hlow (B.two_sub h2))
  have hb1 : bit B.singles t = 0 := ite_eq_right h1
  have hb2 : bit B.doubles t = 0 := ite_eq_right h2
  rw [hb1, hb2, Nat.cast_zero, mul_zero, mul_zero, zero_add]
  exact mul_nonneg hp (by linarith [Nat.cast_nonneg (α := ℚ) (B.x t)])

set_option maxHeartbeats 1800000 in
theorem offer (p : ℚ) (hG : G ⊆ B.eligible) (hg : Q ⊆ G)
    (hQ : Q ⊆ B.singles) (hk : κ ≤ F.giantSize) (ht : t ∈ F.roots) :
    F.Offer t p (B.amount G κ t) (B.credit p G Q t) := by
  by_cases hc : t ∈ F.ctrl
  · have he : bit F.exc t = 0 := ite_eq_right (fun h => (mem_sdiff.mp h).2 hc)
    have rates : F.Rates t (B.x t) (bit G t) := by
      by_cases htG : t ∈ G
      · rw [show bit G t = 1 from ite_eq_left htG]
        obtain ⟨h1, h2⟩ := mem_filter.mp (hG htG)
        exact (B.cut t hc).2.2.2 (mem_filter.mp h1).2 h2
      rw [show bit G t = 0 from ite_eq_right htG]
      exact (B.cut t hc).2.2.1
    have qg : bit Q t ≤ bit G t := by
      by_cases h : t ∈ Q
      · exact le_of_eq ((ite_eq_left h : bit Q t = 1).trans (ite_eq_left (hg h) : bit G t = 1).symm)
      rw [show bit Q t = 0 from ite_eq_right h]
      exact Nat.zero_le _
    have cheap : bit Q t ≠ 0 → F.n t = 1 :=
      fun hn => (mem_filter.mp (hQ (of_not_not fun h => hn (ite_eq_right h)))).2
    have h := F.controlled_offer hc (B.cut _ hc) rates (by unfold bit; split <;> omega)
      qg cheap p
    rw [amount, credit, ite_eq_left hc, ite_eq_left hc, he, Nat.cast_zero, mul_zero, sub_zero, mul_zero]
    exact F.weaken_offer h (by linarith only [B.star_credit hc p hg])
  have hn : t ∉ B.tight := fun h => hc (B.tight_sub h)
  have h0 : bit G t = 0 := ite_eq_right (fun h => hn (mem_filter.mp (hG h)).1)
  have h1 : bit B.singles t = 0 := ite_eq_right (fun h => hn (B.one_sub h))
  have h2 : bit B.doubles t = 0 := ite_eq_right (fun h => hn (B.two_sub h))
  have h3 : bit Q t = 0 := ite_eq_right (fun h => hn (B.one_sub (hQ h)))
  simp only [amount, credit, ite_eq_right hc, h0, h1, h2, h3, Nat.cast_zero, mul_zero, sub_zero,
    add_zero, zero_add]
  by_cases hex : t ∈ F.exc
  · obtain ⟨_, hshort, hpos⟩ := mem_filter.mp (mem_sdiff.mp hex).1
    have hsingle : F.exc = {t} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr hex) (by rw [card_singleton]; exact F.exc_count)).symm
    rw [Frame.giantSize, hsingle, sum_singleton] at hk
    have h := F.ignored ht (Or.inr hpos) p (F.n t - κ) (Nat.sub_le ..)
    rw [ite_eq_right hshort, Nat.cast_sub hk] at h
    simpa only [show bit F.exc t = 1 from ite_eq_left hex, Nat.cast_one, mul_one] using h
  rw [show bit F.exc t = 0 from ite_eq_right hex, Nat.cast_zero, mul_zero, sub_zero, mul_zero]
  by_cases hd : t ∈ F.D
  · have h := F.ignored ht (.inl hd) p (F.n t) le_rfl
    rwa [ite_eq_left hd] at h
  have hz : F.n t = 0 := by
    by_contra he
    exact hex (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ht, hd, Nat.pos_of_ne_zero he⟩, hc⟩)
  rw [hz, Nat.cast_zero]
  exact F.isolated ht hd hz p

theorem amount_sum (hG : G ⊆ B.eligible) (κ : ℕ) (hκ : F.exc.card = 0 → κ = 0) :
    (∑ t ∈ F.roots, B.amount G κ t) =
      (F.c : ℚ) - F.tall.card - B.X + G.card - κ := by
  have hs : G ⊆ F.roots := hG.trans ((filter_subset ..).trans
    (B.tight_sub.trans (fun _ ht => F.ctrl_root ht)))
  have he : (κ : ℚ) * F.exc.card = κ := by
    rcases F.giant_info with h | h
    · simp [hκ h.1]
    rw [h.1, Nat.cast_one, mul_one]
  have hc : (∑ t ∈ F.roots, (F.n t : ℚ)) + F.tall.card = F.c := by exact_mod_cast F.full_count
  have hx : (∑ t ∈ F.ctrl, (B.x t : ℚ)) = B.X := by unfold X; rw [Nat.cast_sum]
  unfold amount
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, ← sum_filter,
    filter_mem_eq_of_subset (show F.ctrl ⊆ F.roots from fun _ h => F.ctrl_root h),
    hx, bit_sum hs, ← mul_sum, bit_sum (show F.exc ⊆ F.roots from fun _ h => F.exc_root h), he]
  linarith only [hc]

theorem credit_sum (p : ℚ) (hG : G ⊆ B.eligible) (hg : Q ⊆ G) :
    (∑ t ∈ F.roots, B.credit p G Q t) =
      F.m * ((F.controlled : ℚ) - F.d * (Q.card : ℚ)) -
      p * ((B.X : ℚ) + G.card - Q.card) + (F.m * ((F.m : ℚ) + 1 - p)) * F.exc.card +
      one F p * B.singles.card + two F p * B.doubles.card := by
  have hc : F.ctrl ⊆ F.roots := fun _ h => F.ctrl_root h
  have ht := B.tight_sub.trans hc
  have hs : G ⊆ F.roots := hG.trans ((filter_subset ..).trans ht)
  unfold credit
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_filter,
    filter_mem_eq_of_subset hc, bit_sum hs, bit_sum (hg.trans hs),
    bit_sum (show F.exc ⊆ F.roots from fun _ h => F.exc_root h),
    bit_sum (B.one_sub.trans ht), bit_sum (B.two_sub.trans ht)]
  unfold Frame.controlled X
  rw [Nat.cast_sum, Nat.cast_sum]

end KPW2003.Census
