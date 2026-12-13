module

public import KPW2003.Routes

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → C → Prop} {S J : Finset V} {K A H Z : Finset C}
  {P : C → Finset V} {d k : ℕ} {x y v : V} {i : C}

noncomputable def hits (G : SimpleGraph V) (L : V → C → Prop) (P : C → Finset V)
    (A : Finset C) (y : V) := A.filter fun i => L y i ∧ deg G (P i) y = 1

noncomputable def extra (G : SimpleGraph V) (L : V → C → Prop) (P : C → Finset V)
    (A : Finset C) (y : V) :=
  A.filter fun i => 0 < deg G (P i) y ∧ i ∉ hits G L P A y

noncomputable def big (P : C → Finset V) (d : ℕ) (A : Finset C) :=
  A.filter fun i => ¬ (P i).card < d

noncomputable def room (P : C → Finset V) (d : ℕ) (i : C) :=
  min (P i).card (d - 1)

theorem Heavy.incl (h : Heavy G L S K A P d x H) (e : Critical G L S K k d A P x) :
    A ⊆ K \ H :=
  fun _ hi => mem_sdiff.mpr ⟨e.peak.sub hi, fun h' => (mem_sdiff.mp (h.sub h')).2 hi⟩

namespace Critical

variable (e : Critical G L S K k d A P x)

include e

theorem listed_A (y : V) (hy : y ∈ S) :
    (A.filter (L y)).card = k - (K \ A).card + (omissions L (K \ A) y).card := by
  have hc := e.listed_count (sdiff_subset : K \ A ⊆ K) y hy
  have hA : K \ (K \ A) = A := by
    ext i
    simp only [mem_sdiff]
    constructor
    · rintro ⟨hk, hn⟩
      exact of_not_not fun ha => hn ⟨hk, ha⟩
    exact fun ha => ⟨e.peak.sub ha, fun h => h.2 ha⟩
  rw [hA] at hc
  have := e.fewer Subset.rfl
  omega

theorem accessible_size :
    (∑ i ∈ A, (P i).card) + 1 ≤ (k - (K \ A).card) * d := by
  have hsub : A.biUnion P ⊆ S :=
    biUnion_subset.mpr fun _ hi => (e.peak.hole.pack.sub _ (e.peak.sub hi)).trans (erase_subset ..)
  have he : (outside S P A).card + (A.biUnion P).card = S.card :=
    card_sdiff_add_card_eq_card hsub
  rw [e.peak.outside_card, e.peak.hole.pack.mass e.peak.sub] at he
  have hmul : (k - (K \ A).card) * d + (K \ A).card * d = k * d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (e.fewer Subset.rfl).le]
  have := e.data.order
  omega

theorem rooms :
    (∑ i ∈ A, room P d i) + (big P d A).card = ∑ i ∈ A, (P i).card := by
  have hbig : (big P d A).card = ∑ i ∈ A, if ¬(P i).card < d then 1 else 0 := by
    unfold big
    rw [← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one]
  rw [hbig, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have := (e.peak.hole.pack.size i (e.peak.sub hi)).2
  have := e.data.capacity
  unfold room
  split <;> omega

set_option maxHeartbeats 1800000 in
theorem payer_bounds (h : Heavy G L S K A P d x H) (hy : y ∈ side P x H) :
    k - (K \ A).card ≤ (hits G L P A y).card + (extra G L P A y).card ∧
    deg G (side P x H) y + (extra G L P A y).card < H.card := by
  have hs := e.side_sub h.sub hy
  have hyS := outside_sub _ _ _ hs
  have hk : H ⊆ K := h.sub.trans sdiff_subset
  let E := extra G L P A y
  have hes : E ⊆ A := filter_subset ..
  constructor
  · have hsub : A.filter (L y) ⊆ hits G L P A y ∪ E := by
      intro i hi
      obtain ⟨ha, hl⟩ := mem_filter.mp hi
      by_cases hh : i ∈ hits G L P A y
      · exact mem_union_left _ hh
      exact mem_union_right _ (mem_filter.mpr ⟨ha, e.peak.meets hs ha hl, hh⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [e.listed_A y hyS] at hc
    exact (Nat.le_add_right ..).trans hc
  have hdeg : ∀ i ∈ K \ H, (if L y i then 1 else 0) +
      (if i ∈ E then 1 else 0) ≤ deg G (P i) y := by
    intro i hi
    by_cases hl : L y i
    · have hp := h.closed y hy i hi hl
      rw [ite_eq_left hl]
      by_cases he : i ∈ E
      · have hn : deg G (P i) y ≠ 1 := fun hh =>
          (mem_filter.mp he).2.2 (mem_filter.mpr ⟨hes he, hl, hh⟩)
        rw [ite_eq_left he]
        omega
      rw [ite_eq_right he]
      omega
    rw [ite_eq_right hl]
    by_cases he : i ∈ E
    · rw [ite_eq_left he, zero_add]
      exact (mem_filter.mp he).2.1
    rw [ite_eq_right he, zero_add]
    exact Nat.zero_le _
  have hc := sum_le_sum hdeg
  rw [sum_add_distrib, ← sum_filter, ← sum_filter,
    filter_mem_eq_of_subset (hes.trans (h.incl e)), sum_const, sum_const,
    Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, mul_one, mul_one] at hc
  have hfilt : ((K \ H).filter fun i => L y i).card = ((K \ H).filter (L y)).card := by
    congr 1
  rw [hfilt] at hc
  have hb := e.peak.hole.pack.degree_bound (erase_subset x S)
    (sdiff_subset : K \ H ⊆ K) Subset.rfl y
  have hl := e.listed_count hk y hyS
  have hd := e.data.degree y hyS
  rw [e.complement_side hk]
  change _ + E.card < _
  omega

end Critical

namespace Route

variable (f : Route G L P d A)

noncomputable def clearHits (f : Route G L P d A) (y : V) :=
  (hits G L P A y).filter fun i => ¬ f.Marked y i

theorem marker_extra (e : Critical G L S K k d A P x)
    (h : Heavy G L S K A P d x H) (hy : y ∈ side P x H)
    (hi : i ∈ f.genuine) (ha : G.Adj y (f.witness i)) :
    i ∈ extra G L P A y := by
  obtain ⟨hiA, hf, _⟩ := mem_filter.mp hi
  have hw := (f.edge i hiA hf).2.2.1
  refine mem_filter.mpr ⟨hiA, deg_pos.mpr ⟨_, hw, ha⟩, ?_⟩
  intro ht
  obtain ⟨_, hl, ho⟩ := mem_filter.mp ht
  exact f.witness_no_solo e hiA hf (h.deletable e hy) (solo_of_one hl hw ha ho)

theorem marked_loss (e : Critical G L S K k d A P x) (h : Heavy G L S K A P d x H)
    (hy : y ∈ side P x H) :
    (hits G L P A y).card ≤ (f.clearHits y).card + (extra G L P A y).card := by
  have sub : hits G L P A y ⊆ f.clearHits y ∪ (extra G L P A y).image f.parent := by
    intro i hi
    by_cases hm : f.Marked y i
    · obtain ⟨w, hw, he, ha⟩ := hm
      exact mem_union_right _ (mem_image.mpr ⟨w, f.marker_extra e h hy hw ha, he⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hi, hm⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))

theorem cover_loss (e : Critical G L S K k d A P x) (h : Heavy G L S K A P d x H)
    (hy : y ∈ side P x H) (hz : Forest.Cover f.parent f.genuine Z) :
    (hits G L P A y).card ≤ (f.clearHits y \ Z).card + Z.card := by
  let D := hits G L P A y
  have sub : D ⊆ (f.clearHits y \ Z) ∪ ((Z ∩ D) ∪ (Z \ D).image f.parent) := by
    intro i hi
    by_cases hiz : i ∈ Z
    · exact mem_union_right _ (mem_union_left _ (mem_inter.mpr ⟨hiz, hi⟩))
    by_cases hm : f.Marked y i
    · obtain ⟨w, hw, he, ha⟩ := hm
      have hwz := (hz w hw).resolve_right (fun k => hiz (he ▸ k))
      have hwd := (mem_filter.mp (f.marker_extra e h hy hw ha)).2.2
      exact mem_union_right _ (mem_union_right _
        (mem_image.mpr ⟨w, mem_sdiff.mpr ⟨hwz, hwd⟩, he⟩))
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hi, hm⟩, hiz⟩)
  have hc := (card_le_card sub).trans (card_union_le _ _)
  have hh := (card_union_le (Z ∩ D) ((Z \ D).image f.parent)).trans
    (Nat.add_le_add_left card_image_le _)
  rw [card_inter_add_card_sdiff] at hh
  exact hc.trans (Nat.add_le_add_left hh _)

set_option maxHeartbeats 1800000 in
theorem clear_bound (e : Critical G L S K k d A P x) (h : Heavy G L S K A P d x H)
    (hJ : J ⊆ side P x H) (hs : Stable G J) (hi : i ∈ A) :
    (J.filter fun y => i ∈ f.clearHits y).card ≤ room P d i := by
  let D := J.filter fun y => i ∈ f.clearHits y
  let R := if (P i).card < d then P i else (P i).erase (f.witness i)
  have hr : R ⊆ P i := by
    unfold R
    split
    · exact Subset.rfl
    exact erase_subset ..
  have hc : R.card ≤ room P d i := by
    have := (e.peak.hole.pack.size _ (e.peak.sub hi)).2
    unfold R room
    split
    next => omega
    next hn =>
      have := card_erase_add_one (f.edge i hi hn).2.2.1
      omega
  have solo : ∀ y ∈ D, ∀ v ∈ P i, G.Adj y v → Solo G L P y i v := by
    intro y hy v hv ha
    obtain ⟨_, hl, he⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hy).2).1
    exact solo_of_one hl hv ha he
  have cover : D ⊆ R.biUnion (fun v => D.filter fun y => G.Adj y v) := by
    intro y hy
    have hyj := (mem_filter.mp hy).1
    have he := (mem_filter.mp (mem_filter.mp (mem_filter.mp hy).2).1).2.2
    obtain ⟨v, hv, ha, _⟩ := deg_one.mp he
    refine mem_biUnion.mpr ⟨v, ?_, mem_filter.mpr ⟨hy, ha⟩⟩
    unfold R
    split
    · exact hv
    next hn =>
      refine mem_erase.mpr ⟨?_, hv⟩
      intro eq
      exact f.witness_no_solo e hi hn (h.deletable e (hJ hyj)) (eq ▸ solo y hy v hv ha)
  refine (card_le_card cover).trans (card_biUnion_le.trans
    ((sum_upper (k := 1) ?_).trans (by rw [mul_one]; exact hc)))
  intro v hv
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy, ey⟩ := mem_filter.mp hy
  obtain ⟨hz, ez⟩ := mem_filter.mp hz
  obtain ⟨hyj, hyc⟩ := mem_filter.mp hy
  have hzj := (mem_filter.mp hz).1
  have hd := h.deletable e (hJ hyj)
  have sy := solo y hy v (hr hv) ey
  obtain ⟨Q, hQ⟩ := hd.replace e.peak.sub hi sy
  have hready := f.unmarked_survives e hi hd sy hQ (mem_filter.mp hyc).2
  by_contra hne
  exact hs z hzj y hyj (e.peak.other_payer hQ hready hi (e.side_sub h.sub (hJ hzj))
    (solo z hz v (hr hv) ez) (fun h => hne h.symm))

end Route
end KPW2003
