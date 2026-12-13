module

public import KPW2003.Payers

@[expose] public section

open scoped BigOperators Classical
open Finset

namespace KPW2003.Route

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → C → Prop} {S J : Finset V} {K A H Z : Finset C}
  {P : C → Finset V} {d k : ℕ} {x : V} (f : Route G L P d A)
  (e : Critical G L S K k d A P x) (h : Heavy G L S K A P d x H)

include e h in
theorem outside_bound (hJ : J ⊆ side P x H) (hs : Stable G J)
    (hz : Z ⊆ A) (hr : ∀ i ∈ Z, room P d i = d - 1)
    (hc : Z.card ≤ (big P d A).card) :
    (∑ y ∈ J, (f.clearHits y \ Z).card) + Z.card * d + 1 ≤ (k - (K \ A).card) * d := by
  have hc1 : (∑ y ∈ J, (f.clearHits y \ Z).card) ≤ ∑ i ∈ A \ Z, room P d i := by
    have he : ∀ y, f.clearHits y \ Z = (A \ Z).filter fun i => i ∈ f.clearHits y := by
      intro y
      ext i
      rw [mem_filter, mem_sdiff, mem_sdiff]
      have hp : i ∈ f.clearHits y → i ∈ A := fun hi =>
        (mem_filter.mp (mem_filter.mp hi).1).1
      tauto
    simp_rw [he]
    rw [card_exchange J (A \ Z) (fun y i => i ∈ f.clearHits y)]
    exact sum_le_sum fun _ hi => f.clear_bound e h hJ hs (mem_sdiff.mp hi).1
  have he := sum_sdiff hz (f := room P d)
  rw [sum_const_nat hr] at he
  have hm := e.accessible_size
  have hroom := e.rooms
  have hd : Z.card * (d - 1) + Z.card = Z.card * d := by
    have hd := e.data.capacity
    rw [← Nat.mul_succ, show (d - 1).succ = d by omega]
  omega

set_option maxHeartbeats 1800000 in
include f e h in
theorem independent_bound (hJ : J ⊆ side P x H) (hs : Stable G J)
    (cover : (side P x H).card ≤ ∑ y ∈ J, (1 + deg G (side P x H) y)) :
    k - (K \ A).card + 1 ≤ 2 * H.card := by
  let a := k - (K \ A).card
  let U := side P x H
  have hsize : U.card = H.card * d + 1 := e.side_card h.sub
  have hj : d < J.card := by
    have hc : (∑ y ∈ J, (1 + deg G U y)) ≤ J.card * H.card := by
      apply sum_upper
      intro y hy
      have hh := (e.payer_bounds h (hJ hy)).2
      change deg G U y + _ < _ at hh
      omega
    by_contra! hn
    have hh := (cover.trans hc).trans (Nat.mul_le_mul_right _ hn)
    rw [Nat.mul_comm d] at hh
    change U.card ≤ _ at hh
    omega
  by_contra! hn
  have hle : 2 * H.card ≤ a := by unfold a; omega
  have hlo : ∀ y ∈ J, (a - 2 * H.card) + 2 * (1 + deg G U y) ≤
      (f.clearHits y \ ∅).card := by
    intro y hy
    obtain ⟨h1, h2⟩ := e.payer_bounds h (hJ hy)
    have h3 := f.marked_loss e h (hJ hy)
    rw [sdiff_empty]
    unfold a U
    omega
  have hsum := sum_le_sum hlo
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, ← mul_sum] at hsum
  have hhi := f.outside_bound e h hJ hs (empty_subset A) (by simp) (by simp)
  rw [card_empty, zero_mul, add_zero] at hhi
  have hl := (Nat.add_le_add (Nat.mul_le_mul_right (a - 2 * H.card) hj.le)
    (Nat.mul_le_mul_left 2 cover)).trans hsum
  change d * _ + 2 * U.card ≤ _ at hl
  have he : d * (a - 2 * H.card) + 2 * (H.card * d) = a * d := by
    rw [Nat.mul_comm d, ← Nat.mul_assoc, ← Nat.add_mul, Nat.sub_add_cancel hle]
  change _ ≤ a * d at hhi
  omega

set_option maxHeartbeats 1800000 in
include e h in
theorem matching_bound :
    k - (K \ A).card + 1 ≤ 2 * H.card ∧
    ∃ M, Forest.Matching f.parent f.genuine M ∧
      k - (K \ A).card + 1 ≤ H.card + M.card := by
  let a := k - (K \ A).card
  let U := side P x H
  obtain ⟨J, hJ, hs, cover⟩ := independent_cover G U
  refine ⟨f.independent_bound e h hJ hs cover, ?_⟩
  obtain ⟨M, Z, hm, hz, he, hsub⟩ :=
    Forest.matching_cover f.parent f.genuine f.rank f.down
  refine ⟨M, hm, ?_⟩
  have hbig : M ⊆ big P d A := by
    intro i hi
    obtain ⟨ha, hf, _⟩ := mem_filter.mp (hm.1 hi)
    exact mem_filter.mpr ⟨ha, hf⟩
  have hzc := he.symm.trans_le (card_le_card hbig)
  have hza : Z ⊆ A := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := mem_image.mp (hsub hi)
    exact (f.edge _ (mem_filter.mp hw).1 (mem_filter.mp hw).2.1).1
  have hrs : ∀ i ∈ Z, room P d i = d - 1 := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := mem_image.mp (hsub hi)
    have := f.saturated e w hw
    unfold room
    omega
  have hhi := f.outside_bound e h hJ hs hza hrs hzc
  have hsize : U.card = H.card * d + 1 := e.side_card h.sub
  have hj : d ≤ J.card := by
    have hc : (∑ y ∈ J, (1 + deg G U y)) ≤ J.card * H.card := by
      apply sum_upper
      intro y hy
      have hh := (e.payer_bounds h (hJ hy)).2
      change deg G U y + _ < _ at hh
      omega
    by_contra! hn
    have hh := (cover.trans hc).trans (Nat.mul_le_mul_right _ hn.le)
    rw [Nat.mul_comm d] at hh
    omega
  by_contra! hn
  have hle : H.card + Z.card ≤ a := by unfold a; omega
  have hlo : ∀ y ∈ J, (a - (H.card + Z.card)) + (1 + deg G U y) ≤
      (f.clearHits y \ Z).card := by
    intro y hy
    obtain ⟨h1, h2⟩ := e.payer_bounds h (hJ hy)
    have h3 := f.cover_loss e h (hJ hy) hz
    unfold a U
    omega
  have hsum := sum_le_sum hlo
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul] at hsum
  have hl := (Nat.add_le_add (Nat.mul_le_mul_right (a - (H.card + Z.card)) hj) cover).trans hsum
  have heq : d * (a - (H.card + Z.card)) + (H.card * d + Z.card * d) = a * d := by
    rw [Nat.mul_comm d, ← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel hle]
  change _ ≤ a * d at hhi
  omega

end KPW2003.Route
