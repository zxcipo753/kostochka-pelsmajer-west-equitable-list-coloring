module

public import KPW2003.AuxTheorems

@[expose] public section

open scoped Classical
open Finset

namespace KPW2003

variable {V C I : Type} [DecidableEq V] [DecidableEq C] [DecidableEq I]

set_option maxHeartbeats 1800000 in
omit [DecidableEq I] in
theorem distinct_remaining [Nonempty C] (S : Finset V) (K : Finset I) (f : V → I)
    (hf : ∀ x ∈ S, f x ∈ K) (hs : S.card ≤ K.card * 2)
    (L : V → Finset C) (hl : ∀ x ∈ S, K.card ≤ (L x).card)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y → Disjoint (L x) (L y)) :
    ∃ g : V → C, (∀ v ∈ S, g v ∈ L v) ∧ Set.InjOn g (↑S : Set V) := by
  let N := fun x : S => L x.val
  have hc : ∀ T : Finset S, T.card ≤ (T.biUnion N).card := by
    intro T
    by_cases ht : T.card ≤ K.card
    · rcases T.eq_empty_or_nonempty with h | ⟨v, hv⟩
      · simp [h]
      exact ht.trans ((hl _ v.property).trans (card_le_card (subset_biUnion_of_mem N hv)))
    obtain ⟨x, hx, y, hy, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (lt_of_not_ge ht) (f := fun v : S => f v.val) (fun v _ => hf v.val v.property)
    have dis := hd x.val x.property y.val y.property (fun h => hne (Subtype.ext h)) he
    have hxy := card_le_card (union_subset (subset_biUnion_of_mem N hx)
      (subset_biUnion_of_mem N hy))
    rw [card_union_of_disjoint dis] at hxy
    have hb := card_le_univ T
    rw [Fintype.card_coe] at hb
    exact (show T.card ≤ (L x).card + (L y).card by
      have := hl _ x.property
      have := hl _ y.property
      omega).trans hxy
  obtain ⟨g, hi, hg⟩ := (hall N).mp hc
  let F := fun v => if h : v ∈ S then g ⟨v, h⟩ else Classical.arbitrary C
  refine ⟨F, ?_, ?_⟩
  · intro v hv
    rw [show F v = g ⟨v, hv⟩ from dite_eq_left hv]
    exact hg _
  intro x hx y hy he
  change x ∈ S at hx
  change y ∈ S at hy
  rw [show F x = g ⟨x, hx⟩ from dite_eq_left hx, show F y = g ⟨y, hy⟩ from dite_eq_left hy] at he
  exact congrArg Subtype.val (hi he)

set_option maxHeartbeats 1800000 in
theorem pairs_recolor [Nonempty C] (S : Finset V) (K : Finset I) (f : V → I)
    (hf : ∀ x ∈ S, f x ∈ K)
    (h2 : ∀ i ∈ K, (S.filter fun v => f v = i).card ≤ 2)
    (L : V → Finset C) (hl : ∀ x ∈ S, K.card ≤ (L x).card) :
    ∃ g : V → C, (∀ x ∈ S, g x ∈ L x) ∧
      ∀ x ∈ S, ∀ y ∈ S, g x = g y → f x = f y := by
  induction K using Finset.strongInductionOn generalizing S L with
  | _ K ih =>
    by_cases hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → f x = f y → Disjoint (L x) (L y)
    · have hsum : S.card ≤ K.card * 2 :=
        (card_eq_sum_card_fiberwise (f := f) (t := K)
          (s := S) (fun x hx => hf x hx)).trans_le (sum_upper h2)
      obtain ⟨g, hg, hi⟩ := distinct_remaining S K f hf hsum L hl hd
      exact ⟨g, hg, fun _ hx _ hy he => congrArg f (hi hx hy he)⟩
    push Not at hd
    obtain ⟨x, hx, y, hy, hne, he, hxy⟩ := hd
    obtain ⟨c, hcx, hcy⟩ := not_disjoint_iff.mp hxy
    let T := S.filter fun v => f v ≠ f x
    let M := fun v => (L v).erase c
    have hxk := hf x hx
    have htf : ∀ v ∈ T, f v ∈ K.erase (f x) :=
      fun v hv => mem_erase.mpr ⟨(mem_filter.mp hv).2, hf v (mem_filter.mp hv).1⟩
    have ht2 : ∀ i ∈ K.erase (f x), (T.filter fun v => f v = i).card ≤ 2 := by
      intro i hi
      exact (card_le_card (filter_subset_filter _ (show T ⊆ S from filter_subset ..))).trans
        (h2 i (mem_erase.mp hi).2)
    have htl : ∀ v ∈ T, (K.erase (f x)).card ≤ (M v).card := by
      intro v hv
      have hh := hl v (mem_filter.mp hv).1
      have hk := card_erase_add_one hxk
      unfold M
      by_cases hcv : c ∈ L v
      · have := card_erase_add_one hcv
        omega
      rw [erase_eq_of_notMem hcv]
      omega
    obtain ⟨g, hg, hr⟩ := ih _ (erase_ssubset hxk) T htf ht2 M htl
    have eq : (S.filter fun v => f v = f x) = {x, y} := by
      have sub : ({x, y} : Finset V) ⊆ S.filter fun v => f v = f x :=
        insert_subset (mem_filter.mpr ⟨hx, rfl⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy, he.symm⟩))
      exact (eq_of_subset_of_card_le sub ((h2 _ hxk).trans (by simp [hne]))).symm
    refine ⟨fun v => if f v = f x then c else g v, ?_, ?_⟩
    · intro v hv
      dsimp only
      split
      next h =>
        have hmem : v ∈ ({x, y} : Finset V) := by
          rw [← eq]
          exact mem_filter.mpr ⟨hv, h⟩
        rcases mem_insert.mp hmem with rfl | h'
        · exact hcx
        rw [mem_singleton.mp h']
        exact hcy
      next h => exact (mem_erase.mp (hg _ (mem_filter.mpr ⟨hv, h⟩))).2
    intro a ha b hb hab
    dsimp only at hab
    by_cases ea : f a = f x
    · rw [ite_eq_left ea] at hab
      by_cases eb : f b = f x
      · exact ea.trans eb.symm
      rw [ite_eq_right eb] at hab
      exact ((mem_erase.mp (hg b (mem_filter.mpr ⟨hb, eb⟩))).1 hab.symm).elim
    rw [ite_eq_right ea] at hab
    by_cases eb : f b = f x
    · rw [ite_eq_left eb] at hab
      exact ((mem_erase.mp (hg a (mem_filter.mpr ⟨ha, ea⟩))).1 hab).elim
    rw [ite_eq_right eb] at hab
    exact hr a (mem_filter.mpr ⟨ha, ea⟩) b (mem_filter.mpr ⟨hb, eb⟩) hab

set_option maxHeartbeats 1800000 in
theorem small : SpecGate.small_capacities_theorem := by
  intro r k hk W D _ _ G _ hg hn L hl
  have hk' : 0 < k := by omega
  by_cases h : Fintype.card W ≤ k
  · obtain ⟨f, hi, hf⟩ := distinct_of_card L (fun v => h.trans (hl v))
    refine ⟨f, hf, fun _ _ he => hi.ne he.ne, ?_⟩
    intro c
    rcases isEmpty_or_nonempty W with hw | hw
    · simp
    have h1 : (univ.filter fun v => f v = c).card ≤ 1 :=
      card_le_one.mpr fun _ hx _ hy =>
        hi ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    have hp : 0 < Fintype.card W := Fintype.card_pos
    exact h1.trans ((capacity_iff_mul _ _ _ hk').mpr (by rw [mul_one]; omega))
  have hn' : 0 < Fintype.card W := by omega
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hn'
  obtain ⟨c, _⟩ := card_pos.mp (hk'.trans_le (hl v))
  let : Nonempty D := ⟨c⟩
  have hb : ∀ w ∈ (univ : Finset W), deg G univ w < (univ : Finset (Fin k)).card := by
    intro w _
    rw [deg_univ, card_univ, Fintype.card_fin]
    have := (G.degree_le_maxDegree w).trans hg
    omega
  obtain ⟨P, l, hp⟩ := balanced_partition G univ (univ : Finset (Fin k)) ⟨⟨0, hk'⟩, mem_univ _⟩ hb
  obtain ⟨f, _, proper, he, _⟩ := hp.toFunction
  have h2 : ∀ i ∈ (univ : Finset (Fin k)), (univ.filter fun w => f w = i).card ≤ 2 := by
    intro i hi
    rw [he i hi]
    apply hp.balanced_upper _ _ hi
    rw [card_univ, card_univ, Fintype.card_fin, Nat.mul_comm]
    exact hn
  obtain ⟨g, hL, hc⟩ := pairs_recolor univ univ f (fun _ _ => mem_univ _) h2 L
    (fun w _ => by rw [card_univ, Fintype.card_fin]; exact hl w)
  refine ⟨g, fun w => hL w (mem_univ _),
    fun u w e eq => proper u w e (hc u (mem_univ _) w (mem_univ _) eq), ?_⟩
  intro ξ
  let T := univ.filter fun w => g w = ξ
  change T.card ≤ _
  rcases T.eq_empty_or_nonempty with hz | ⟨w, hw⟩
  · simp [hz]
  have hsub : T ⊆ univ.filter fun a => f a = f w := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, hc _ (mem_univ _) _ (mem_univ _)
      ((mem_filter.mp ha).2.trans (mem_filter.mp hw).2.symm)⟩
  exact ((card_le_card hsub).trans (h2 _ (mem_univ _))).trans
    ((capacity_iff_mul _ _ _ hk').mpr (by omega))

end KPW2003
