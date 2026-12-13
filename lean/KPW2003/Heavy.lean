module

public import KPW2003.Reduction

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → C → Prop} {S : Finset V} {K A H : Finset C}
  {P : C → Finset V} {d k : ℕ} {x : V}

def side (P : C → Finset V) (x : V) (H : Finset C) := insert x (H.biUnion P)

def Mobile (G : SimpleGraph V) (L : V → C → Prop) (S : Finset V)
    (K : Finset C) (P : C → Finset V) (d : ℕ) (x : V) (H : Finset C) : Prop :=
  ∀ y ∈ side P x H, Deletable G L S K (K \ H) P 0 d y

structure Heavy (G : SimpleGraph V) (L : V → C → Prop) (S : Finset V)
    (K A : Finset C) (P : C → Finset V) (d : ℕ) (x : V) (H : Finset C) : Prop where
  sub : H ⊆ K \ A
  mobile : Mobile G L S K P d x H
  closed : ∀ y ∈ side P x H, ∀ i ∈ K \ H, L y i → 0 < deg G (P i) y
  alt : H = K \ A ∨ (K \ A).card ≤ ∑ y ∈ outside S P A, (omissions L (K \ A) y).card

namespace Critical

variable (e : Critical G L S K k d A P x)

include e

theorem complement_side (hs : H ⊆ K) : side P x H = outside S P (K \ H) := by
  have h := e.peak.hole
  ext y
  constructor
  · intro hy
    rcases mem_insert.mp hy with he | hv
    · subst y
      refine mem_sdiff.mpr ⟨h.mem, ?_⟩
      intro ha
      obtain ⟨i, hi, hx⟩ := mem_biUnion.mp ha
      exact h.out (mem_sdiff.mp hi).1 hx
    obtain ⟨i, hi, hv⟩ := mem_biUnion.mp hv
    refine mem_sdiff.mpr ⟨(mem_erase.mp (h.pack.sub _ (hs hi) hv)).2, ?_⟩
    intro ha
    obtain ⟨j, hj, hw⟩ := mem_biUnion.mp ha
    have he := h.pack.sep i (hs hi) j (mem_sdiff.mp hj).1 y hv hw
    exact (mem_sdiff.mp hj).2 (he ▸ hi)
  intro hy
  obtain ⟨hyS, hn⟩ := mem_sdiff.mp hy
  by_cases he : y = x
  · exact mem_insert.mpr (.inl he)
  obtain ⟨i, hi, hv⟩ := h.pack.covers y (mem_erase.mpr ⟨he, hyS⟩)
  have hiH : i ∈ H := by
    by_contra h'
    exact hn (mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨hi, h'⟩, hv⟩)
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨i, hiH, hv⟩)

theorem side_B : side P x (K \ A) = outside S P A := by
  rw [e.complement_side sdiff_subset]
  have he : K \ (K \ A) = A := by
    ext i
    simp only [mem_sdiff]
    constructor
    · rintro ⟨hk, hn⟩
      exact of_not_not fun ha => hn ⟨hk, ha⟩
    exact fun ha => ⟨e.peak.sub ha, fun h => h.2 ha⟩
  rw [he]

theorem side_sub (hs : H ⊆ K \ A) : side P x H ⊆ outside S P A := by
  rw [← e.side_B]
  exact insert_subset_insert _ (biUnion_subset_biUnion_of_subset_left _ hs)

theorem side_card (hs : H ⊆ K \ A) :
    (side P x H).card = H.card * d + 1 := by
  have sub := hs.trans (sdiff_subset : K \ A ⊆ K)
  have hn : x ∉ H.biUnion P := by
    intro h
    obtain ⟨i, hi, hx⟩ := mem_biUnion.mp h
    exact e.peak.hole.out (sub hi) hx
  rw [side, card_insert_of_notMem hn, e.peak.hole.pack.mass sub,
    sum_const_nat (s := H) (f := fun i => (P i).card) (m := d) (fun _ hi => e.peak.full (hs hi))]

theorem fewer (hs : H ⊆ K \ A) : H.card < k := by
  have h1 := (card_le_card ((e.side_sub hs).trans (outside_sub ..))).trans e.data.order
  rw [e.side_card hs] at h1
  by_contra! hn
  have := Nat.mul_le_mul_right d hn
  omega

theorem listed_count (hs : H ⊆ K) (y : V) (hy : y ∈ S) :
    ((K \ H).filter (L y)).card + H.card = k + (omissions L H y).card := by
  have hh := card_filter_add_card_filter_not (s := H) (L y)
  have he := e.data.lists y hy
  have hu : (K \ H).filter (L y) ∪ H.filter (L y) = K.filter (L y) := by
    rw [← filter_union, sdiff_union_of_subset hs]
  have hd : Disjoint ((K \ H).filter (L y)) (H.filter (L y)) :=
    sdiff_disjoint.mono (filter_subset ..) (filter_subset ..)
  have hc := congrArg card hu
  rw [card_union_of_disjoint hd] at hc
  unfold omissions
  omega

theorem side_degree (hs : H ⊆ K \ A) (y : V) (hy : y ∈ side P x H)
    (meet : ∀ i ∈ K \ H, L y i → 0 < deg G (P i) y) :
    deg G (side P x H) y + (omissions L H y).card < H.card := by
  have hu : H ⊆ K := hs.trans sdiff_subset
  have hyS := outside_sub _ _ _ (e.side_sub hs hy)
  have he := e.listed_count hu y hyS
  have hb := e.data.degree y hyS
  have hd := e.peak.hole.pack.degree_bound (erase_subset x S)
    (sdiff_subset : K \ H ⊆ K) (filter_subset (L y) _) y
  have ht : ((K \ H).filter (L y)).card * 1 ≤
      ∑ i ∈ (K \ H).filter (L y), deg G (P i) y :=
    sum_lower fun i hi => meet _ (mem_filter.mp hi).1 (mem_filter.mp hi).2
  rw [e.complement_side hu]
  omega

theorem meet_B (y : V) (hy : y ∈ side P x (K \ A))
    (i : C) (hi : i ∈ K \ (K \ A)) (hl : L y i) : 0 < deg G (P i) y := by
  rw [e.side_B] at hy
  exact e.peak.meets hy (by
    obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
    by_contra h
    exact hn (mem_sdiff.mpr ⟨hi, h⟩)) hl

theorem degree_B (y : V) (hy : y ∈ outside S P A) :
    deg G (outside S P A) y < (K \ A).card := by
  rw [← e.side_B] at hy ⊢
  exact (Nat.le_add_right _ _).trans_lt
    (e.side_degree Subset.rfl y hy (e.meet_B y hy))

set_option maxHeartbeats 1800000 in
theorem heavy_exists : ∃ H, Heavy G L S K A P d x H := by
  by_cases few : (∑ y ∈ outside S P A, (omissions L (K \ A) y).card) < (K \ A).card
  · refine ⟨K \ A, Subset.rfl, ?_, e.meet_B, Or.inl rfl⟩
    intro y hy
    rw [e.side_B] at hy
    obtain ⟨Q, hq, he⟩ := e.peak.few_deletable (Nat.zero_le d) e.degree_B few y hy
    refine ⟨Q, hq, fun i hi => he i ?_⟩
    obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
    by_contra h
    exact hn (mem_sdiff.mpr ⟨hi, h⟩)
  let F := (K \ A).powerset.filter (Mobile G L S K P d x)
  have hz : ∅ ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), ?_⟩
    intro y hy
    have he : y = x := by simpa [side] using hy
    subst y
    exact ⟨P, e.peak.hole, fun _ _ => rfl⟩
  obtain ⟨H, hH, hmax⟩ := exists_max_image F card ⟨_, hz⟩
  obtain ⟨hs, hm⟩ := mem_filter.mp hH
  have hs' := mem_powerset.mp hs
  refine ⟨H, hs', hm, ?_, Or.inr (le_of_not_gt few)⟩
  intro y hy i hi hl
  by_contra hn
  have hiK := (mem_sdiff.mp hi).1
  have hiH := (mem_sdiff.mp hi).2
  have hiA : i ∉ A := fun ha => hn (e.peak.meets (e.side_sub hs' hy) ha hl)
  have hnew : insert i H ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset (mem_sdiff.mpr
      ⟨hiK, hiA⟩) hs'), ?_⟩
    intro z hz
    have incl : K \ insert i H ⊆ K \ H := sdiff_subset_sdiff Subset.rfl (subset_insert ..)
    by_cases hzi : z ∈ P i
    · obtain ⟨R, hr, he⟩ := hm y hy
      have hzR : z ∈ R i := by rw [he i hi]; exact hzi
      have hno : ∀ w ∈ R i, G.Adj y w → w = z := by
        rw [he i hi]
        exact fun w hw h => (hn (deg_pos.mpr ⟨w, hw, h⟩)).elim
      obtain ⟨hq, _⟩ := hr.swap hiK hzR hl hno
      refine ⟨_, hq, ?_⟩
      intro j hj
      have hne : j ≠ i := fun hh => (mem_sdiff.mp hj).2 (mem_insert.mpr (.inl hh))
      exact (unchanged hne).trans (he j (incl hj))
    have hz' : z ∈ side P x H := by
      rw [side, biUnion_insert, mem_insert, mem_union] at hz
      exact mem_insert.mpr (hz.imp_right (fun h => h.resolve_left hzi))
    obtain ⟨Q, hq, he⟩ := hm z hz'
    exact ⟨Q, hq, fun j hj => he j (incl hj)⟩
  have hc := hmax _ hnew
  rw [card_insert_of_notMem hiH] at hc
  omega

end Critical
end KPW2003
