module

public import KPW2003.Dominator
public import KPW2003.TreeCounts

@[expose] public section

open scoped Classical
open Finset

namespace KPW2003.Forest

variable {V : Type} [DecidableEq V] {p : V → V} {E M Z : Finset V}

-- The edge indexed by x joins x to p x. It is present exactly when x ∈ E.
def Matching (p : V → V) (E M : Finset V) : Prop :=
  M ⊆ E ∧ Set.InjOn p (↑M : Set V) ∧ Disjoint M (M.image p)

def Cover (p : V → V) (E Z : Finset V) : Prop := ∀ x ∈ E, x ∈ Z ∨ p x ∈ Z

theorem weak_duality (hm : Matching p E M) (hz : Cover p E Z) : M.card ≤ Z.card := by
  let f := fun x => if x ∈ Z then x else p x
  apply card_le_card_of_injOn f
  · intro x hx
    change f x ∈ Z
    by_cases he : x ∈ Z
    · rw [show f x = x from ite_eq_left he]
      exact he
    rw [show f x = p x from ite_eq_right he]
    exact (hz x (hm.1 hx)).resolve_left he
  intro x hx y hy he
  have hxy := disjoint_left.mp hm.2.2 hx
  have hyx := disjoint_left.mp hm.2.2 hy
  unfold f at he
  split_ifs at he
  · exact he
  · exact (hxy (mem_image.mpr ⟨y, hy, he.symm⟩)).elim
  · exact (hyx (mem_image.mpr ⟨x, hx, he⟩)).elim
  exact hm.2.1 hx hy he

set_option maxHeartbeats 1800000 in
theorem matching_cover (p : V → V) (E : Finset V) (rank : V → ℕ)
    (down : ∀ x ∈ E, rank (p x) < rank x) :
    ∃ M Z, Matching p E M ∧ Cover p E Z ∧ M.card = Z.card ∧ Z ⊆ E.image p := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with he | hn
    · subst E
      refine ⟨∅, ∅, ⟨Subset.rfl, ?_, by simp⟩, ?_, rfl, empty_subset _⟩
      · simp
      simp [Cover]
    obtain ⟨x, hx, hmax⟩ := E.exists_max_image rank hn
    have leaf : ∀ y ∈ E, p y ≠ x := by
      intro y hy he
      have hd := down y hy
      rw [he] at hd
      exact hd.not_ge (hmax y hy)
    let D := E.filter fun y => y ≠ p x ∧ p y ≠ p x
    have hd : D ⊆ E := filter_subset ..
    have hxD : x ∉ D := fun h => (mem_filter.mp h).2.2 rfl
    obtain ⟨M, Z, hm, hz, hcard, hs⟩ :=
      ih D ⟨hd, fun h => hxD (h hx)⟩ (fun y hy => down _ (hd hy))
    have hxM : x ∉ M := fun h => hxD (hm.1 h)
    have hxZ : p x ∉ Z := by
      intro h
      obtain ⟨y, hy, he⟩ := mem_image.mp (hs h)
      exact (mem_filter.mp hy).2.2 he
    refine ⟨insert x M, insert (p x) Z, ⟨insert_subset hx (hm.1.trans hd), ?_, ?_⟩,
      ?_, ?_, insert_subset (mem_image_of_mem p hx) (hs.trans (image_subset_image hd))⟩
    · intro a ha b hb he
      rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
      · rfl
      · exact ((mem_filter.mp (hm.1 hb')).2.2 he.symm).elim
      · exact ((mem_filter.mp (hm.1 ha')).2.2 he).elim
      exact hm.2.1 ha' hb' he
    · apply disjoint_left.mpr
      intro a ha hpa
      obtain ⟨b, hb, he⟩ := mem_image.mp hpa
      have hbe := insert_subset hx (hm.1.trans hd) hb
      rcases mem_insert.mp ha with ha' | ha'
      · exact leaf b hbe (he.trans ha')
      rcases mem_insert.mp hb with rfl | hb'
      · exact (mem_filter.mp (hm.1 ha')).2.1 he.symm
      exact disjoint_left.mp hm.2.2 ha' (mem_image.mpr ⟨b, hb', he⟩)
    · intro y hy
      by_cases h : y = p x
      · exact .inl (mem_insert.mpr (.inl h))
      by_cases k : p y = p x
      · exact .inr (mem_insert.mpr (.inl k))
      exact (hz y (mem_filter.mpr ⟨hy, h, k⟩)).imp mem_insert_of_mem mem_insert_of_mem
    rw [card_insert_of_notMem hxM, card_insert_of_notMem hxZ, hcard]

theorem konig (p : V → V) (E : Finset V) (rank : V → ℕ)
    (down : ∀ x ∈ E, rank (p x) < rank x) :
    ∃ M Z, Matching p E M ∧ Cover p E Z ∧ M.card = Z.card ∧ Z ⊆ E.image p ∧
      (∀ N, Matching p E N → N.card ≤ M.card) ∧
      (∀ Y, Cover p E Y → Z.card ≤ Y.card) := by
  obtain ⟨M, Z, hm, hz, he, hs⟩ := matching_cover p E rank down
  exact ⟨M, Z, hm, hz, he, hs, fun _ h => (weak_duality h hz).trans_eq he.symm,
    fun _ h => he.symm.trans_le (weak_duality hm h)⟩

theorem branch_bound (hm : Matching p E M) (x : V) :
    (E.filter fun y => p y = x).card + M.card ≤ E.card + 1 := by
  let D := E.filter fun y => p y = x
  have hi : (D ∩ M).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha, ha'⟩ := mem_inter.mp ha
    obtain ⟨hb, hb'⟩ := mem_inter.mp hb
    exact hm.2.1 ha' hb' ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hs := card_le_card (union_subset (show D ⊆ E from filter_subset ..) hm.1)
  have hh := card_union_add_card_inter D M
  change D.card + M.card ≤ _
  omega

end KPW2003.Forest
