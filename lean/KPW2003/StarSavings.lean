module

public import KPW2003.Selection

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003

variable {V C : Type} [DecidableEq V] [DecidableEq C] {t : C}

namespace Frame

variable (F : Frame V C)

-- outgoing counts even unused certificates. For a single edge there is
-- at most one child to receive them, with at most |H| distinct payers.
theorem single_out (ht : t ∈ F.roots) (hn : F.n t = 1) :
    (F.outgoing t : ℚ) ≤ 1 + min (F.b : ℚ) ((F.m : ℚ) * F.d) := by
  let E := F.f.genuine.filter fun w => F.f.parent w = t
  have hs : E ⊆ F.kids t := by
    intro w hw
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    have hch := F.marked_in hw
    rw [he] at hch
    exact mem_erase.mpr ⟨(mem_filter.mp hch).2.2, F.child_in hch (F.in_block ht)⟩
  have hcount : E.card ≤ 1 := (card_le_card hs).trans_eq hn
  have hcap : F.outgoing t ≤ F.m * F.d + 1 := by
    rw [outgoing, ← sum_filter, ← F.sizeY]
    have hpay : ∀ w ∈ E, F.incoming w ≤ F.Y.card :=
      fun w _ => (Nat.le_add_left ..).trans (F.incoming_disjoint w)
    exact (sum_upper hpay).trans ((Nat.mul_le_mul_right _ hcount).trans_eq (one_mul _))
  have hdeg := F.star_out ht
  change (F.outgoing t : ℚ) ≤ (F.n t : ℚ) * (F.b + (F.n t : ℚ)) at hdeg
  rw [hn, Nat.cast_one, one_mul] at hdeg
  have hcap' : (F.outgoing t : ℚ) ≤ (F.m : ℚ) * F.d + 1 := by exact_mod_cast hcap
  have hmin : (F.outgoing t : ℚ) - 1 ≤ min (F.b : ℚ) ((F.m : ℚ) * F.d) :=
    le_min (by linarith only [hdeg]) (by linarith only [hcap'])
  linarith only [hmin]

theorem double_out (ht : t ∈ F.roots) (hn : F.n t = 2) :
    (F.outgoing t : ℚ) ≤ 2 * ((F.b : ℚ) + 2) := by
  have hdeg := F.star_out ht
  change (F.outgoing t : ℚ) ≤ (F.n t : ℚ) * (F.b + (F.n t : ℚ)) at hdeg
  rwa [hn, Nat.cast_ofNat] at hdeg

end Frame

namespace Census

variable {F : Frame V C} (B : Census F) {G : Finset C}

noncomputable def singleSaving (F : Frame V C) (p : ℚ) :=
  p - (1 + min (F.b : ℚ) ((F.m : ℚ) * F.d))

-- The second copy of the two-edge saving uses x ≥ 2 on a tight double.
-- Empty Q in credit means that every full-class price is left alone.
noncomputable def fixedCredit (p : ℚ) (G : Finset C) (t : C) :=
  B.credit p G ∅ t + (singleSaving F p - one F p) * bit B.singles t +
    two F p * bit B.doubles t

set_option maxHeartbeats 1800000 in
theorem star_saving (ht : t ∈ F.ctrl) (p : ℚ) (G : Finset C) :
    singleSaving F p * bit B.singles t + 2 * two F p * bit B.doubles t ≤
      max 0 (p - F.outgoing t) * ((B.x t : ℚ) + bit G t) := by
  have hp : 0 ≤ max 0 (p - F.outgoing t) := le_max_left ..
  have hg := Nat.cast_nonneg (α := ℚ) (bit G t)
  by_cases h1 : t ∈ B.singles
  · have hn := disjoint_left.mp B.dis h1
    have hcap := F.single_out (F.ctrl_root ht) (mem_filter.mp h1).2
    have hx : (1 : ℚ) ≤ B.x t := by
      rw [(mem_filter.mp (B.one_sub h1)).2, Nat.cast_add, Nat.cast_one]
      exact le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hs : singleSaving F p ≤ max 0 (p - F.outgoing t) :=
      (sub_le_sub_left hcap p).trans (le_max_right ..)
    simp only [bit, ite_eq_left h1, ite_eq_right hn, Nat.cast_zero, Nat.cast_one,
      mul_zero, mul_one, add_zero]
    exact hs.trans (le_mul_of_one_le_right hp (hx.trans (le_add_of_nonneg_right hg)))
  by_cases h2 : t ∈ B.doubles
  · have hn := (mem_filter.mp h2).2
    have hcap := F.double_out (F.ctrl_root ht) hn
    have hx : (2 : ℚ) ≤ B.x t := by
      have he := (mem_filter.mp (B.two_sub h2)).2
      have hh := F.pairs_half (F.ctrl_root ht)
      unfold Frame.gap at he
      exact_mod_cast (show 2 ≤ B.x t by omega)
    have hs : two F p ≤ max 0 (p - F.outgoing t) := max_le_max le_rfl (sub_le_sub_left hcap p)
    simp only [bit, ite_eq_right h1, ite_eq_left h2, Nat.cast_zero, Nat.cast_one,
      mul_zero, mul_one, zero_add]
    rw [mul_comm (2 : ℚ) (two F p)]
    exact (mul_le_mul_of_nonneg_right hs (by norm_num : (0 : ℚ) ≤ 2)).trans
      (mul_le_mul_of_nonneg_left (hx.trans (le_add_of_nonneg_right hg)) hp)
  rw [show bit B.singles t = 0 from ite_eq_right h1,
    show bit B.doubles t = 0 from ite_eq_right h2, Nat.cast_zero, mul_zero, mul_zero, zero_add]
  exact mul_nonneg hp (add_nonneg (Nat.cast_nonneg _) hg)

set_option maxHeartbeats 1800000 in
theorem fixed_offer (p : ℚ) (hG : G ⊆ B.eligible) (ht : t ∈ F.roots) :
    F.Offer t p (B.amount G 0 t) (B.fixedCredit p G t) := by
  by_cases hc : t ∈ F.ctrl
  · have rates : F.Rates t (B.x t) (bit G t) := by
      by_cases htG : t ∈ G
      · rw [show bit G t = 1 from ite_eq_left htG]
        obtain ⟨h1, h2⟩ := mem_filter.mp (hG htG)
        exact (B.cut t hc).2.2.2 (mem_filter.mp h1).2 h2
      rw [show bit G t = 0 from ite_eq_right htG]
      exact (B.cut t hc).2.2.1
    have hs := F.controlled_offer hc (B.cut _ hc) rates (by unfold bit; split <;> omega)
      (Nat.zero_le _) (fun h => (h rfl).elim) p
    have he : bit F.exc t = 0 := ite_eq_right (fun h => (mem_sdiff.mp h).2 hc)
    have hz : bit (∅ : Finset C) t = 0 := ite_eq_right (notMem_empty _)
    simp only [amount, fixedCredit, credit, ite_eq_left hc, he, hz, Nat.cast_zero,
      mul_zero, sub_zero, add_zero]
    simp only [Nat.cast_zero, mul_zero, sub_zero] at hs
    exact F.weaken_offer hs (by linarith only [B.star_saving hc p G])
  have hn : t ∉ B.tight := fun h => hc (B.tight_sub h)
  have h1 : bit B.singles t = 0 := ite_eq_right (fun h => hn (B.one_sub h))
  have h2 : bit B.doubles t = 0 := ite_eq_right (fun h => hn (B.two_sub h))
  rw [fixedCredit, h1, h2, Nat.cast_zero, mul_zero, add_zero, mul_zero, add_zero]
  exact B.offer p hG (empty_subset _) (empty_subset _) (Nat.zero_le _) ht

set_option maxHeartbeats 1800000 in
theorem fixed_sum (p : ℚ) (hG : G ⊆ B.eligible) :
    (∑ t ∈ F.roots, B.fixedCredit p G t) =
      F.m * (F.controlled : ℚ) - p * ((B.X : ℚ) + G.card) +
      (F.m * ((F.m : ℚ) + 1 - p)) * F.exc.card +
      singleSaving F p * B.singles.card + 2 * two F p * B.doubles.card := by
  have hc : F.ctrl ⊆ F.roots := fun _ h => F.ctrl_root h
  have ht := B.tight_sub.trans hc
  unfold fixedCredit
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    bit_sum (B.one_sub.trans ht), bit_sum (B.two_sub.trans ht),
    B.credit_sum p hG (empty_subset _), card_empty, Nat.cast_zero]
  ring

set_option maxHeartbeats 2400000 in
theorem fixed_inequality {η h : ℕ} (hη : η + F.m + 1 = B.X + F.tall.card + F.z)
    (he : η ≤ B.eligible.card) (hh : h + F.m = F.a + 1) :
    let p := (F.b : ℚ) + F.m + h
    F.m * (2 * ((F.z : ℚ) - 1) + F.controlled) ≤
      p * ((B.X : ℚ) + η + ((F.exc.card : ℚ) - 1) * F.m) -
      singleSaving F p * B.singles.card -
      (if (F.b : ℚ) = F.m then 2 * two F p * B.doubles.card else 0) -
      (F.m : ℚ) * F.miss := by
  obtain ⟨G, hG, hgc⟩ := exists_subset_card_eq he
  let p := (F.b : ℚ) + F.m + h
  have heq : (h : ℚ) + F.m = (F.a : ℚ) + 1 := by exact_mod_cast hh
  have hη' : (η : ℚ) + F.m + 1 = (B.X : ℚ) + F.tall.card + F.z := by exact_mod_cast hη
  have ha : (F.a : ℚ) = F.c + (F.z : ℚ) := by exact_mod_cast F.a_eq
  have hs : (∑ t ∈ F.roots, B.amount G 0 t) = (h : ℚ) - 2 := by
    rw [B.amount_sum hG 0 (fun _ => rfl), hgc, Nat.cast_zero]
    linarith only [heq, hη', ha]
  have hp : p = F.γ + (∑ t ∈ F.roots, B.amount G 0 t) + 2 := by
    rw [hs, Frame.γ]
    unfold p
    ring
  have hmin : (F.a : ℚ) ≤ 1 + F.m + ∑ t ∈ F.roots, B.amount G 0 t := by
    rw [hs]
    linarith only [heq]
  have hm := F.combine p (B.amount G 0) (B.fixedCredit p G)
    (fun _ ht => B.fixed_offer p hG ht) hp hmin
  rw [B.fixed_sum p hG, hgc] at hm
  have hpos : 0 ≤ (F.m : ℚ) * (F.exc.card * ((F.m : ℚ) + 1)) := by positivity
  have hsave : 0 ≤ 2 * two F p * B.doubles.card :=
    mul_nonneg (mul_nonneg (by norm_num) (le_max_left ..)) (Nat.cast_nonneg _)
  unfold p at hm hsave
  dsimp only
  split <;> linarith only [hm, hpos, hsave]

end Census
end KPW2003
