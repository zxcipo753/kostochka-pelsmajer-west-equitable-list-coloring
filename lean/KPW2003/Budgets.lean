module

public import KPW2003.Branches

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003.Frame

variable {V C : Type} [DecidableEq V] [DecidableEq C] (F : Frame V C) {t : C}

noncomputable def n (t : C) := (F.kids t).card
noncomputable def pairs (t : C) := F.kids t ∩ F.M
noncomputable def gap (t : C) := F.n t - (F.pairs t).card
noncomputable def tall := F.roots ∩ F.D
noncomputable def live := F.roots.filter fun t => t ∉ F.D ∧ 0 < F.n t
def Regular (t : C) := F.n t + 1 ≤ F.m ∧ 2 * F.gap t + 1 ≤ F.m
noncomputable def ctrl := F.live.filter F.Regular
noncomputable def exc := F.live \ F.ctrl

theorem block_split {α : Type} [AddCommMonoid α] (ht : t ∈ F.roots) (g : C → α) :
    (∑ i ∈ F.kids t, g i) + g t = ∑ i ∈ F.block t, g i :=
  sum_erase_add _ _ (F.in_block ht)

theorem pairs_le (t : C) : (F.pairs t).card ≤ F.n t := card_le_card inter_subset_left

theorem pairs_half (ht : t ∈ F.roots) : 2 * (F.pairs t).card ≤ F.n t + 1 := by
  have hs : F.pairs t ⊆ F.M := inter_subset_right
  have hh : F.pairs t ⊆ F.block t := inter_subset_left.trans (erase_subset ..)
  have hu : F.pairs t ∪ (F.pairs t).image F.par ⊆ F.block t := by
    refine union_subset hh ?_
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact F.block_up (hh hi) (F.par_needed _)
  rw [← Tree.two_endpoints F.match_children.2.1 F.match_children.2.2 hs,
    n, kids, card_erase_add_one (F.in_block ht)]
  exact card_le_card hu

theorem full_count : (∑ t ∈ F.roots, F.n t) + F.tall.card = F.c := by
  let g := fun i => if i ∈ F.D then 1 else 0
  have hb : ∀ t ∈ F.roots, (∑ i ∈ F.block t, g i) = F.n t + g t := by
    intro t ht
    rw [← F.block_split ht]
    have he : ∀ i ∈ F.kids t, g i = 1 := fun _ hi => ite_eq_left (F.in_kids hi).1
    unfold n
    rw [sum_const_nat he, mul_one]
  have hh := F.sum_blocks g
  rw [sum_congr rfl hb, sum_add_distrib] at hh
  unfold g at hh
  rw [← sum_filter, ← sum_filter, filter_mem_eq_inter, filter_mem_eq_of_subset F.D_sub,
    sum_const, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, mul_one, mul_one] at hh
  exact hh

theorem pair_count : ∑ t ∈ F.roots, (F.pairs t).card = F.M.card := by
  let g := fun i => if i ∈ F.M then 1 else 0
  have hs := F.M_sub.trans F.D_sub
  have hb : ∀ t ∈ F.roots, (∑ i ∈ F.block t, g i) = (F.pairs t).card := by
    intro t ht
    have hnt : t ∉ F.M := by
      intro h
      have hg := F.matchM.1 h
      have he := F.genuine_parent hg
      rw [(mem_filter.mp ht).2] at he
      exact (F.f.down t hg).ne (congrArg F.f.rank he.symm)
    rw [← F.block_split ht, show g t = 0 from ite_eq_right hnt, add_zero]
    unfold g pairs
    rw [← sum_filter, filter_mem_eq_inter, sum_const, Nat.nsmul_eq_mul, mul_one]
  have h := F.sum_blocks g
  rw [sum_congr rfl hb] at h
  unfold g at h
  rw [← sum_filter, filter_mem_eq_of_subset hs, sum_const, Nat.nsmul_eq_mul, mul_one] at h
  exact h

theorem gap_budget : (∑ t ∈ F.roots, F.gap t) + F.tall.card + F.z + 1 ≤ F.m := by
  have he : (∑ t ∈ F.roots, F.gap t) + F.M.card = ∑ t ∈ F.roots, F.n t := by
    rw [← F.pair_count, ← sum_add_distrib]
    exact sum_congr rfl fun t _ => Nat.sub_add_cancel (F.pairs_le t)
  have := F.full_count
  have := F.a_eq
  have := F.quota'
  omega

theorem root_budget : F.live.card * (F.d - 1) + 1 ≤ F.z * F.d := by
  have hs : F.live ⊆ F.R := by
    intro t ht
    obtain ⟨hr, hn, _⟩ := mem_filter.mp ht
    exact mem_sdiff.mpr ⟨(mem_filter.mp hr).1, hn⟩
  have hf : ∀ t ∈ F.live, F.size t = F.d - 1 := by
    intro t ht
    obtain ⟨hr, hn, hp⟩ := mem_filter.mp ht
    have := F.root_sized hr hn (card_pos.mp hp)
    omega
  have hh := sum_le_sum_of_subset (f := F.size) hs
  rw [sum_const_nat hf] at hh
  have := F.root_size
  omega

theorem root_bound : 2 * F.live.card + 1 ≤ 3 * F.z := by
  have hb := F.root_budget
  have hd := F.d3
  rw [Nat.mul_sub, mul_one] at hb
  have hh : F.live.card * F.d + 1 ≤ F.z * F.d + F.live.card := by omega
  by_contra! hn
  have h1 : F.z ≤ F.live.card := by omega
  have hle : F.z * F.d ≤ F.live.card * F.d := Nat.mul_le_mul_right F.d h1
  have h2 := Nat.mul_le_mul_right (F.live.card - F.z) hd
  rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm F.d F.live.card, Nat.mul_comm F.d F.z] at h2
  omega

theorem ctrl_in (ht : t ∈ F.ctrl) : t ∈ F.live := (mem_filter.mp ht).1
theorem ctrl_root (ht : t ∈ F.ctrl) : t ∈ F.roots := (mem_filter.mp (F.ctrl_in ht)).1
theorem exc_root (ht : t ∈ F.exc) : t ∈ F.roots := (mem_filter.mp (mem_sdiff.mp ht).1).1

theorem exc_big (ht : t ∈ F.exc) : F.m ≤ 2 * F.gap t + 1 := by
  have hh := F.pairs_half (F.exc_root ht)
  have hn : ¬F.Regular t := fun h =>
    (mem_sdiff.mp ht).2 (mem_filter.mpr ⟨(mem_sdiff.mp ht).1, h⟩)
  unfold Regular gap at *
  omega

noncomputable def giant := ∑ t ∈ F.exc, F.gap t
noncomputable def giantSize := ∑ t ∈ F.exc, F.n t
noncomputable def controlled := ∑ t ∈ F.ctrl, F.n t

theorem split_live : F.ctrl ∪ F.exc = F.live := union_sdiff_of_subset (filter_subset ..)

theorem live_sub : F.live ⊆ F.roots := filter_subset ..

theorem budget :
    (∑ t ∈ F.ctrl, F.gap t) + F.giant + F.tall.card + F.z + 1 ≤ F.m := by
  have hh := sum_le_sum_of_subset (f := F.gap) F.live_sub
  rw [← F.split_live, sum_union (show Disjoint F.ctrl F.exc from sdiff_disjoint.symm)] at hh
  unfold giant
  have := F.gap_budget
  omega

theorem sizes : F.controlled + F.giantSize + F.tall.card ≤ F.c := by
  have hh := sum_le_sum_of_subset (f := F.n) F.live_sub
  rw [← F.split_live, sum_union (show Disjoint F.ctrl F.exc from sdiff_disjoint.symm)] at hh
  unfold controlled giantSize
  have := F.full_count
  omega

theorem exc_count : F.exc.card ≤ 1 := by
  have hh := sum_le_sum (s := F.exc) fun _ h => F.exc_big h
  rw [sum_const, Nat.nsmul_eq_mul, sum_add_distrib, ← mul_sum, sum_const,
    Nat.nsmul_eq_mul, mul_one] at hh
  change F.exc.card * F.m ≤ 2 * F.giant + F.exc.card at hh
  by_contra! hn
  have := F.budget
  have hm := F.m_large
  have hz := F.z_pos
  have h2 := Nat.mul_le_mul_right (F.m - 1) (show 2 ≤ F.exc.card by omega)
  rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one] at h2
  omega

theorem giant_info :
    (F.exc.card = 0 ∧ F.giant = 0 ∧ F.giantSize = 0) ∨
    (F.exc.card = 1 ∧ F.m ≤ 2 * F.giant + 1 ∧ F.giant ≤ F.giantSize) := by
  rcases F.exc.eq_empty_or_nonempty with he | hn
  · left
    simp [giant, giantSize, he]
  right
  have hc := le_antisymm F.exc_count (one_le_card.mpr hn)
  obtain ⟨t, ht⟩ := card_eq_one.mp hc
  have hm := F.exc_big (show t ∈ F.exc by rw [ht]; exact mem_singleton_self _)
  refine ⟨hc, ?_, ?_⟩
  · simpa only [giant, ht, sum_singleton] using hm
  unfold giant giantSize
  exact sum_le_sum fun _ _ => Nat.sub_le ..

end KPW2003.Frame
