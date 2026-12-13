module

public import KPW2003.Reverse

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003.Frame

variable {V C : Type} [DecidableEq V] [DecidableEq C] (F : Frame V C)

-- With no full class there are no transfers. The contribution of every
-- bad vertex to the outgoing estimate is nonpositive.
set_option maxHeartbeats 1800000 in
theorem full_exists : F.D.Nonempty := by
  by_contra hn
  have hd : F.D = ∅ := not_nonempty_iff_eq_empty.mp hn
  have hm : F.M = ∅ := subset_empty.mp (by rw [← hd]; exact F.M_sub)
  have hg : F.f.genuine = ∅ := by
    apply subset_empty.mp
    rw [← hd]
    intro w hw
    obtain ⟨ha, hf, _⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨ha, hf⟩
  have ht : (F.a : ℚ) + 1 ≤ F.m := by
    have h : F.a + 1 ≤ F.m + F.M.card := F.quota
    rw [hm, card_empty, add_zero] at h
    exact_mod_cast h
  have hclass : ∀ i ∈ F.A, F.E i ≤ 0 := by
    intro i hi
    have hv : ∀ v ∈ F.P i, F.τ v ≤ if v ∈ F.bad i then (F.m : ℚ) else 0 := by
      intro v hvi
      by_cases h : F.Good i v
      · have hb : v ∉ F.bad i := fun hh => (mem_filter.mp hh).2 h
        rw [ite_eq_right hb]
        have hu := F.tau_moves hi hvi
        rw [F.moves_empty hi hvi h, card_empty, Nat.cast_zero] at hu
        exact hu
      rw [ite_eq_left (show v ∈ F.bad i from mem_filter.mpr ⟨hvi, h⟩)]
      have h0 : (0 : ℚ) ≤ ∑ j ∈ F.A, (deg F.G (F.P j) v : ℚ) :=
        sum_nonneg fun _ _ => Nat.cast_nonneg _
      unfold τ
      linarith only [ht, h0]
    have hs := sum_le_sum hv
    rw [← sum_filter, filter_mem_eq_of_subset (show F.bad i ⊆ F.P i from filter_subset ..),
      sum_const, nsmul_eq_mul] at hs
    have he := F.outgoing_bound hi
    rw [outgoing, hg, sum_empty, Nat.cast_zero] at he
    unfold T N at he
    linarith only [he, hs]
  have hsum := F.total_charge.trans (sum_le_sum hclass)
  rw [sum_const_zero] at hsum
  have ha : (0 : ℚ) < F.a := by
    exact_mod_cast (Nat.zero_le F.c).trans_lt F.c_lt
  unfold γ at hsum
  linarith only [hsum, ha, Nat.cast_nonneg (α := ℚ) F.b,
    Nat.cast_nonneg (α := ℚ) F.m, Nat.cast_nonneg (α := ℚ) F.miss]

theorem saturated_short : ∃ t ∈ F.R, F.size t + 1 = F.d := by
  obtain ⟨w, hw, hmin⟩ := exists_min_image F.D F.f.rank F.full_exists
  obtain ⟨ha, hf⟩ := mem_filter.mp hw
  obtain ⟨hp, hlt, hv, hfit, _⟩ := F.f.edge w ha hf
  have hs : F.f.parent w ∈ F.R :=
    mem_sdiff.mpr ⟨hp, fun h => hlt.not_ge (hmin _ h)⟩
  exact ⟨_, hs, root_saturated F.e.peak.hole F.e.first F.d3 (F.e.peak.sub ha)
    (F.e.peak.sub hp) (F.full hw) (F.small hs) hv hfit⟩

-- If z = 1 the single class of size d - 1 exhausts the short budget.
-- No singleton remains, so the unused-color lemma forces all lists to
-- coincide. Apply the balanced partition theorem with that common list.
set_option maxHeartbeats 1800000 in
theorem z_two : 2 ≤ F.z := by
  by_contra! hn
  have hz : F.z = 1 := by have := F.z_pos; omega
  obtain ⟨t, ht, hs⟩ := F.saturated_short
  have hsize := F.root_size
  rw [hz, one_mul, ← sum_erase_add F.R F.size ht] at hsize
  have no_other : ∀ i ∈ F.R, 0 < F.size i → i = t := by
    intro i hi hpos
    by_contra he
    have hh : F.size i ≤ ∑ j ∈ F.R.erase t, F.size j :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨he, hi⟩)
    omega
  have hall : ∀ v ∈ F.S, ∀ i ∈ F.K, F.L v i → 0 < F.size i := by
    intro v hv i hi hl
    by_contra! he
    have hempty : F.P i = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
    obtain ⟨j, hj, _, h1⟩ := F.e.unused hv hi hempty hl
    change F.size j = 1 at h1
    have hd := F.d3
    have hr : j ∈ F.R := mem_sdiff.mpr ⟨hj, fun h => by have := F.full h; omega⟩
    have h := no_other j hr (by omega)
    subst j
    omega
  let J := (F.K \ F.A) ∪ insert t F.D
  have hj : J ⊆ F.K := union_subset sdiff_subset
    (insert_subset (F.e.peak.sub (F.R_sub ht)) (F.D_sub.trans F.e.peak.sub))
  have hl : ∀ v ∈ F.S, F.K.filter (F.L v) ⊆ J := by
    intro v hv i hi
    obtain ⟨hk, hli⟩ := mem_filter.mp hi
    by_cases ha : i ∈ F.A
    · apply mem_union_right
      by_cases hd : i ∈ F.D
      · exact mem_insert_of_mem hd
      exact mem_insert.mpr (Or.inl (no_other i (mem_sdiff.mpr ⟨ha, hd⟩) (hall v hv i hk hli)))
    exact mem_union_left _ (mem_sdiff.mpr ⟨hk, ha⟩)
  have hu : J.card ≤ F.k := by
    have h : J.card ≤ F.b + (F.c + 1) :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_insert_le t F.D) _)
    have := F.a_eq
    have := F.a_b
    omega
  have he : ∀ v ∈ F.S, F.K.filter (F.L v) = J := by
    intro v hv
    exact eq_of_subset_of_card_le (hl v hv) (by rw [F.e.data.lists v hv]; exact hu)
  have hc : J.card = F.k :=
    (congrArg card (he F.x F.e.peak.hole.mem)).symm.trans (F.e.data.lists _ F.e.peak.hole.mem)
  have hne : J.Nonempty := card_pos.mp (by rw [hc]; exact F.e.data.positive)
  obtain ⟨P, l, hp⟩ := balanced_partition F.G F.S J hne
    (fun v hv => (F.e.data.degree v hv).trans_eq hc.symm)
  have hbound := hp.balanced_upper (d := F.d) (by rw [hc]; exact F.e.data.order)
  let Q := fun i => if i ∈ J then P i else ∅
  have hq : ∀ i, ∀ v, v ∈ Q i ↔ i ∈ J ∧ v ∈ P i := by
    intro i v
    by_cases hi : i ∈ J <;> simp [Q, hi]
  apply F.e.peak.impossible
  refine ⟨Q, ?_⟩
  constructor
  · exact fun i _ v hv => hp.sub i ((hq i v).mp hv).1 ((hq i v).mp hv).2
  · intro v hv
    obtain ⟨i, hi, hvi⟩ := hp.covers v hv
    exact ⟨i, hj hi, (hq i v).mpr ⟨hi, hvi⟩⟩
  · intro i _ j _ v hvi hvj
    rw [hq] at hvi hvj
    exact hp.sep i hvi.1 j hvj.1 v hvi.2 hvj.2
  · intro i _ v hv w hw
    rw [hq] at hv hw
    exact hp.stable i hv.1 v hv.2 w hw.2
  · intro i _ v hv
    rw [hq] at hv
    have hm := hv.1
    rw [← he v (hp.sub i hm hv.2)] at hm
    exact (mem_filter.mp hm).2
  intro i _
  refine ⟨Nat.zero_le _, ?_⟩
  by_cases hi : i ∈ J
  · rw [show Q i = P i from ite_eq_left hi]
    exact hbound i hi
  rw [show Q i = ∅ from ite_eq_right hi, card_empty]
  exact Nat.zero_le _

theorem nontrivial : 1 ≤ F.c ∧ 2 ≤ F.z ∧ 3 ≤ F.a ∧ 2 ≤ F.m := by
  have hc : 1 ≤ F.c := one_le_card.mpr F.full_exists
  have hz := F.z_two
  have ha := F.a_eq
  have hm : F.a + 1 ≤ 2 * F.m := F.twice
  omega

end KPW2003.Frame
