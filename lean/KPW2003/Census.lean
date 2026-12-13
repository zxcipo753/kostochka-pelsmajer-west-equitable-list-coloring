module

public import KPW2003.Controlled

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003

structure Census {V C : Type} [DecidableEq V] [DecidableEq C] (F : Frame V C) where
  x : C → ℕ
  cut : ∀ t ∈ F.ctrl, F.Cut t (x t)

namespace Frame

variable {V C : Type} [DecidableEq V] [DecidableEq C] (F : Frame V C)

theorem exists_census : Nonempty (Census F) := by
  have h : ∀ t, ∃ x, t ∈ F.ctrl → F.Cut t x := by
    intro t
    by_cases ht : t ∈ F.ctrl
    · obtain ⟨x, hx⟩ := F.cuts ht
      exact ⟨x, fun _ => hx⟩
    exact ⟨0, fun h => (ht h).elim⟩
  choose x hx using h
  exact ⟨⟨x, hx⟩⟩

end Frame

namespace Census

variable {V C : Type} [DecidableEq V] [DecidableEq C] {F : Frame V C}
  (B : Census F) {t : C}

noncomputable def X := ∑ t ∈ F.ctrl, B.x t
noncomputable def tight := F.ctrl.filter fun t => B.x t = F.gap t + 1
noncomputable def eligible := B.tight.filter fun t => F.n t + 2 ≤ F.m
noncomputable def singles := B.tight.filter fun t => F.n t = 1
noncomputable def doubles := B.tight.filter fun t => F.n t = 2

theorem tight_sub : B.tight ⊆ F.ctrl := filter_subset ..
theorem one_sub : B.singles ⊆ B.tight := filter_subset ..
theorem two_sub : B.doubles ⊆ B.tight := filter_subset ..
theorem dis : Disjoint B.singles B.doubles := by
  apply disjoint_left.mpr
  intro i hi hj
  have := (mem_filter.mp hi).2
  have := (mem_filter.mp hj).2
  omega

theorem X_le : B.X ≤ F.controlled :=
  sum_le_sum fun _ ht => (B.cut _ ht).1

theorem X_budget :
    B.X + F.tall.card + F.giant + F.z + 1 ≤ F.m + B.tight.card := by
  have hh : ∀ t ∈ F.ctrl, B.x t ≤ F.gap t + (if t ∈ B.tight then 1 else 0) := by
    intro t ht
    have hx := (B.cut t ht).2.1
    by_cases he : B.x t = F.gap t + 1
    · rw [ite_eq_left (show t ∈ B.tight from mem_filter.mpr ⟨ht, he⟩)]
      exact hx
    rw [ite_eq_right (show t ∉ B.tight from fun h => he (mem_filter.mp h).2)]
    omega
  have hs := sum_le_sum hh
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_of_subset B.tight_sub, sum_const,
    Nat.nsmul_eq_mul, mul_one] at hs
  unfold X
  have := F.budget
  omega

theorem tight_live : B.tight.card + F.exc.card ≤ F.live.card := by
  have hh := congrArg card F.split_live
  rw [card_union_of_disjoint (show Disjoint F.ctrl F.exc from sdiff_disjoint.symm)] at hh
  exact (Nat.add_le_add_right (card_le_card B.tight_sub) _).trans_eq hh

theorem little : B.singles.card + B.doubles.card ≤ B.tight.card := by
  rw [← card_union_of_disjoint B.dis]
  exact card_le_card (union_subset B.one_sub B.two_sub)

theorem node_budget : 3 * B.tight.card ≤
    F.controlled + 2 * B.singles.card + B.doubles.card := by
  have h : ∀ t ∈ B.tight, 3 ≤ F.n t + 2 * (if t ∈ B.singles then 1 else 0) +
      (if t ∈ B.doubles then 1 else 0) := by
    intro t ht
    have hp := (mem_filter.mp (F.ctrl_in (B.tight_sub ht))).2.2
    have h1 : t ∈ B.singles ↔ F.n t = 1 := by simp [singles, ht]
    have h2 : t ∈ B.doubles ↔ F.n t = 2 := by simp [doubles, ht]
    rw [if_congr h1 rfl rfl, if_congr h2 rfl rfl]
    split_ifs <;> omega
  have hh := sum_le_sum h
  rw [sum_const, Nat.nsmul_eq_mul, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← sum_filter, ← sum_filter, filter_mem_eq_of_subset B.one_sub,
    filter_mem_eq_of_subset B.two_sub, sum_const, sum_const, Nat.nsmul_eq_mul,
    Nat.nsmul_eq_mul, mul_one, mul_one] at hh
  have hn : (∑ t ∈ B.tight, F.n t) ≤ F.controlled := sum_le_sum_of_subset B.tight_sub
  omega

theorem star_budget : F.z + 1 + B.tight.card ≤ F.m + B.singles.card := by
  have h : ∀ t ∈ B.tight, 1 ≤ F.gap t + (if t ∈ B.singles then 1 else 0) := by
    intro t ht
    have hc := B.tight_sub ht
    have hn := (mem_filter.mp (F.ctrl_in hc)).2.2
    have hp := F.pairs_half (F.ctrl_root hc)
    by_cases he : F.n t = 1
    · rw [ite_eq_left (show t ∈ B.singles from mem_filter.mpr ⟨ht, he⟩)]
      omega
    unfold Frame.gap
    split <;> omega
  have hh := sum_le_sum h
  rw [sum_const, Nat.nsmul_eq_mul, mul_one, sum_add_distrib, ← sum_filter,
    filter_mem_eq_of_subset B.one_sub, sum_const, Nat.nsmul_eq_mul, mul_one] at hh
  have := sum_le_sum_of_subset (f := F.gap) B.tight_sub
  have := F.budget
  omega

theorem many_eligible : B.tight.card ≤ B.eligible.card + 1 := by
  let D := B.tight \ B.eligible
  have h : ∀ t ∈ D, F.m - 1 ≤ F.n t := by
    intro t ht
    obtain ⟨ht, hn⟩ := mem_sdiff.mp ht
    have hne : ¬ F.n t + 2 ≤ F.m := fun he => hn (mem_filter.mpr ⟨ht, he⟩)
    omega
  have hs := sum_lower h
  have hh : D.card * (F.m - 1) ≤ F.controlled :=
    hs.trans (sum_le_sum_of_subset (sdiff_subset.trans B.tight_sub))
  have hc := card_sdiff_add_card_eq_card (show B.eligible ⊆ B.tight from filter_subset ..)
  change D.card + _ = _ at hc
  by_contra! hn
  have h2 := Nat.mul_le_mul_right (F.m - 1) (show 2 ≤ D.card by omega)
  have := F.sizes
  have := F.twice'
  have := F.a_eq
  have := F.z_pos
  have := F.root_bound
  have := B.tight_live
  omega

theorem choices {η q : ℕ} (hη : η ≤ B.eligible.card) (hq : q ≤ η)
    (hq1 : q ≤ B.singles.card) (hm : q ≠ 0 → 3 ≤ F.m) :
    ∃ G Q : Finset C, Q ⊆ G ∧ G ⊆ B.eligible ∧ Q ⊆ B.singles ∧
      G.card = η ∧ Q.card = q := by
  obtain ⟨Q, hs, he⟩ := exists_subset_card_eq hq1
  have hsub : Q ⊆ B.eligible := by
    intro t ht
    have h := hs ht
    have hq' : 0 < q := he ▸ card_pos.mpr (show Q.Nonempty from ⟨_, ht⟩)
    refine mem_filter.mpr ⟨B.one_sub h, ?_⟩
    rw [(mem_filter.mp h).2]
    exact hm hq'.ne'
  have hc := card_sdiff_add_card_eq_card hsub
  obtain ⟨D, hd, hn⟩ := exists_subset_card_eq
    (show η - q ≤ (B.eligible \ Q).card by omega)
  refine ⟨D ∪ Q, Q, subset_union_right, union_subset (hd.trans sdiff_subset) hsub, hs, ?_, he⟩
  rw [card_union_of_disjoint (sdiff_disjoint.mono_left hd), hn, he, Nat.sub_add_cancel hq]

end Census
end KPW2003
