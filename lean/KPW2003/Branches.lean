module

public import KPW2003.Components

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003.Frame

variable {V C : Type} [DecidableEq V] [DecidableEq C] (F : Frame V C)
  {i j q t : C} {v : V}

noncomputable def children (t : C) := F.A.filter fun i => F.par i = t ∧ i ≠ t

theorem child_of (hi : i ∈ F.A) (hn : F.par i ≠ i) : i ∈ F.children (F.par i) :=
  mem_filter.mpr ⟨hi, rfl, hn.symm⟩

theorem child_data (hi : i ∈ F.children t) :
    i ∈ F.D ∧ F.needs i t ∧ F.f.rank t < F.f.rank i := by
  obtain ⟨ha, he, hn⟩ := mem_filter.mp hi
  have h := F.par_needed i
  rw [he] at h
  exact ⟨F.need_full ha h hn, h, F.need_rank ha h hn⟩

theorem match_children : Forest.Matching F.par F.D F.M := by
  have hp : ∀ i ∈ F.M, F.par i = F.f.parent i :=
    fun _ hi => F.genuine_parent (F.matchM.1 hi)
  refine ⟨F.M_sub, ?_, ?_⟩
  · intro a ha b hb he
    exact F.matchM.2.1 ha hb ((hp _ ha).symm.trans (he.trans (hp _ hb)))
  apply disjoint_left.mpr
  intro i hi hk
  obtain ⟨j, hj, he⟩ := mem_image.mp hk
  exact disjoint_left.mp F.matchM.2.2 hi (mem_image.mpr ⟨j, hj, (hp j hj).symm.trans he⟩)

-- Signed parameters are essential when the reverse count needs no boost.
def ε : ℤ := (F.a : ℤ) - F.m - 1
def hhat : ℤ := F.ε + 2

theorem matching_parameters : F.hhat ≤ F.M.card ∧ F.hhat ≤ F.m := by
  have hq : F.a + 1 ≤ F.m + F.M.card := F.quota
  have ht : F.a + 1 ≤ 2 * F.m := F.twice
  unfold hhat ε
  omega

theorem quota' : F.a + 1 ≤ F.m + F.M.card := F.quota
theorem twice' : F.a + 1 ≤ 2 * F.m := F.twice

theorem m_large : F.z + 1 ≤ F.m := by
  have hc : F.M.card ≤ F.c := card_le_card F.M_sub
  have := F.quota'
  have := F.a_eq
  omega

theorem branches (t : C) : (F.children t).card + F.z ≤ F.m := by
  have hh : F.children t ⊆ F.D.filter fun i => F.par i = t :=
    fun _ hi => mem_filter.mpr ⟨(F.child_data hi).1, (mem_filter.mp hi).2.1⟩
  have hc := Forest.branch_bound F.match_children t
  change _ + F.M.card ≤ F.c + 1 at hc
  have := card_le_card hh
  have := F.quota'
  have := F.a_eq
  omega

theorem child_in (hi : i ∈ F.children j) (hj : j ∈ F.block t) : i ∈ F.block t := by
  obtain ⟨hd, hn, _⟩ := F.child_data hi
  have ha := F.D_sub hd
  exact mem_filter.mpr ⟨ha, (F.source_up ha hn).trans (mem_filter.mp hj).2⟩

theorem marked_in (hi : i ∈ F.f.genuine) : i ∈ F.children (F.f.parent i) := by
  have ha := (mem_filter.mp hi).1
  exact mem_filter.mpr ⟨ha, F.genuine_parent hi,
    fun h => (F.f.down i hi).ne (congrArg F.f.rank h.symm)⟩

theorem root_sized (ht : t ∈ F.roots) (hts : t ∉ F.D) (hn : (F.kids t).Nonempty) :
    F.size t + 1 = F.d := by
  obtain ⟨i, hi, hmin⟩ := exists_min_image _ F.f.rank hn
  obtain ⟨hd, _⟩ := F.in_kids hi
  obtain ⟨ha, hf⟩ := mem_filter.mp hd
  obtain ⟨hp, hlt, hv, hfit, _⟩ := F.f.edge i ha hf
  obtain ⟨hne, hb⟩ := mem_erase.mp hi
  have hnt : F.needs i t := by
    have hh := (F.source_spec ha).2
    rwa [(mem_filter.mp hb).2] at hh
  have hpt := Need.follow hnt ha hne hv hfit
  have he : F.f.parent i = t := by
    by_contra hh
    have hbk : F.f.parent i ∈ F.block t :=
      mem_filter.mpr ⟨hp, F.source_eq hp (mem_filter.mp ht).2 hpt⟩
    exact hlt.not_ge (hmin _ (mem_erase.mpr ⟨hh, hbk⟩))
  rw [he] at hfit
  exact root_saturated F.e.peak.hole F.e.first F.d3 (F.e.peak.sub ha)
    (F.e.peak.sub (mem_filter.mp ht).1) (F.full hd)
    (F.small (mem_sdiff.mpr ⟨(mem_filter.mp ht).1, hts⟩)) hv hfit

theorem move_card (hi : i ∈ F.kids t) (hv : v ∈ F.P i) :
    (F.moves i v).card ≤ (F.kids t).card := by
  have hsub : F.moves i v ⊆ (F.block t).erase i := by
    intro j hj
    exact mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hj).1).1, F.move_block hi hv hj⟩
  have ht : t ∈ F.block t := by
    have hb := (mem_erase.mp hi).2
    have h := F.root_mem (F.block_sub _ hb)
    rw [(mem_filter.mp hb).2] at h
    exact F.in_block h
  have hc := card_le_card hsub
  rw [card_erase_of_mem (mem_erase.mp hi).2] at hc
  rwa [kids, card_erase_of_mem ht]

theorem star_out (ht : t ∈ F.roots) :
    (F.outgoing t : ℚ) ≤ (F.kids t).card * ((F.b : ℚ) + (F.kids t).card) := by
  let D := F.f.genuine.filter fun w => F.f.parent w = t
  have hs : D ⊆ F.kids t := by
    intro w hw
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    have hch := F.marked_in hw
    rw [he] at hch
    exact mem_erase.mpr ⟨(mem_filter.mp hch).2.2, F.child_in hch (F.in_block ht)⟩
  have hbound : ∀ w ∈ D, F.incoming w ≤ F.b + (F.kids t).card := by
    intro w hw
    have hkw := hs hw
    have hd := (F.in_kids hkw).1
    have hv := (mem_filter.mp (F.witness_bad hd)).1
    have hb := (Nat.cast_le (α := ℚ)).mpr (F.incoming_bound hd)
    have ht' := F.degree_recipient (F.sub (F.D_sub hd) hv)
    have h1 := F.tau_moves (F.D_sub hd) hv
    have h2 := (Nat.cast_le (α := ℚ)).mpr (F.move_card hkw hv)
    exact_mod_cast (show (F.incoming w : ℚ) ≤ (F.b : ℚ) + (F.kids t).card by
      linarith only [hb, ht', h1, h2])
  have hc := (sum_upper hbound).trans (Nat.mul_le_mul_right _ (card_le_card hs))
  rw [outgoing, ← sum_filter]
  exact_mod_cast hc

set_option maxHeartbeats 1800000 in
theorem deepest (ht : t ∈ F.roots) (hn : (F.kids t).Nonempty) :
    (F.m : ℚ) + 1 ≤ ∑ i ∈ F.kids t, (2 - F.E i) := by
  let parents := (F.block t).filter fun i => (F.children i).Nonempty
  have hn' : parents.Nonempty := by
    obtain ⟨i, hi⟩ := hn
    have hbk := (mem_erase.mp hi).2
    exact ⟨F.par i, mem_filter.mpr ⟨F.block_up hbk (F.par_needed _),
      i, F.child_of (F.block_sub t hbk) (F.in_kids hi).2⟩⟩
  obtain ⟨q, hq, hmax⟩ := exists_max_image parents F.f.rank hn'
  obtain ⟨hqb, hch⟩ := mem_filter.mp hq
  have sm : F.children q ⊆ F.kids t := by
    intro i hi
    have hb := F.child_in hi hqb
    refine mem_erase.mpr ⟨?_, hb⟩
    intro he
    subst i
    obtain ⟨_, hpar, hn⟩ := mem_filter.mp hi
    exact hn ((mem_filter.mp ht).2.symm.trans hpar)
  have leaf : ∀ i ∈ F.children q, F.outgoing i = 0 := by
    intro i hi
    apply sum_eq_zero
    intro w hw
    have hn : F.f.parent w ≠ i := by
      intro he
      have hch' := F.marked_in hw
      rw [he] at hch'
      exact (F.child_data hi).2.2.not_ge
        (hmax i (mem_filter.mpr ⟨F.child_in hi hqb, w, hch'⟩))
    rw [ite_eq_right hn]
  have direct : ∀ j ∈ F.A, j ≠ q → F.needs j q → j ∈ F.children q := by
    intro j hj hn h
    obtain ⟨hne, hp⟩ := F.step_need hj h hn
    refine mem_filter.mpr ⟨hj, ?_, hn⟩
    by_contra he
    have ha := F.par_in hj
    have hb : F.par j ∈ F.block t :=
      mem_filter.mpr ⟨ha, (F.source_up ha hp).trans (mem_filter.mp hqb).2⟩
    exact (F.need_rank ha hp he).not_ge
      (hmax _ (mem_filter.mpr ⟨hb, j, F.child_of hj hne⟩))
  have bound : ∀ i ∈ F.children q, F.T i ≤ (F.children q).card * F.N i := by
    intro i hi
    obtain ⟨ha, he, hn⟩ := mem_filter.mp hi
    apply F.T_bound (n := (F.children q).card) ha
    intro v hv
    have hsub : F.moves i v ⊆ (insert q (F.children q)).erase i := by
      intro j hj
      obtain ⟨hne, hja⟩ := mem_erase.mp (mem_filter.mp hj).1
      have h := F.move_up ha (fun e => hn (e.symm.trans he)) hv hj
      rw [he] at h
      exact mem_erase.mpr ⟨hne, mem_insert.mpr (or_iff_not_imp_left.mpr fun k =>
        direct j hja k h)⟩
    have hc := card_le_card hsub
    have h1 := card_erase_add_one (show i ∈ insert q (F.children q) from mem_insert_of_mem hi)
    have h2 := card_insert_le q (F.children q)
    omega
  have hlt : (F.children q).card < F.m := by
    have := F.branches q
    have := F.nontrivial.2.1
    omega
  exact (F.saving hch (fun _ h => (F.child_data h).1) hlt leaf bound).trans
    (sum_le_sum_of_subset_of_nonneg sm (fun _ h _ => sub_nonneg.mpr
      (F.full_cap (F.in_kids h).1)))

end KPW2003.Frame
