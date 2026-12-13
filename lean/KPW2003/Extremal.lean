module

public import KPW2003.Moves
public import KPW2003.Counting

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → C → Prop} {S : Finset V} {K A : Finset C}
  {P Q : C → Finset V} {lo d : ℕ} {i j : C} {x y : V}

-- Removing one member of the excess class gives the equivalent state with
-- one hole. The inaccessible side includes this uncolored vertex.
noncomputable def short (K : Finset C) (P : C → Finset V) (d : ℕ) :=
  K.filter fun i => (P i).card < d ∧ 0 < (P i).card

structure Peak (G : SimpleGraph V) (L : V → C → Prop) (S : Finset V) (K A : Finset C)
    (P : C → Finset V) (lo d : ℕ) (x : V) : Prop where
  hole : Hole G L S K P lo d x
  sub : A ⊆ K
  ready : Ready G L P d A
  impossible : ¬ ∃ Q, Pack G L S K Q lo d
  best : ∀ (Q : C → Finset V) (y : V) (B : Finset C), Hole G L S K Q lo d y →
    B ⊆ K → Ready G L Q d B → short K P d ⊆ short K Q d → B.card ≤ A.card

theorem peak_exists (hh : Hole G L S K P lo d x) (hr : Ready G L P d A)
    (ha : A ⊆ K) (bad : ¬ ∃ Q, Pack G L S K Q lo d) :
    ∃ Q y B, Peak G L S K B Q lo d y ∧ A.card ≤ B.card := by
  let F := K.powerset.filter fun B =>
    ∃ (Q : C → Finset V) (y : V), Hole G L S K Q lo d y ∧ Ready G L Q d B
  have hA : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr ha, P, x, hh, hr⟩
  obtain ⟨B, hb, hmax⟩ := exists_max_image F card ⟨A, hA⟩
  obtain ⟨hbk, Q, y, hy, hq⟩ := mem_filter.mp hb
  refine ⟨Q, y, B, ⟨hy, mem_powerset.mp hbk, hq, bad, ?_⟩, hmax A hA⟩
  exact fun R z D hz hd ht _ => hmax D (mem_filter.mpr ⟨mem_powerset.mpr hd, R, z, hz, ht⟩)

-- First maximize the number of nonempty short classes. Empty names are
-- available as destinations but do not earn credit in this objective.
theorem lex_peak (hh : Hole G L S K P lo d x)
    (bad : ¬ ∃ Q, Pack G L S K Q lo d) :
    ∃ Q y A, Peak G L S K A Q lo d y ∧
      ∀ R z, Hole G L S K R lo d z → (short K R d).card ≤ (short K Q d).card := by
  let F := K.powerset.filter fun D =>
    ∃ R z, Hole G L S K R lo d z ∧ short K R d = D
  have hF : ∀ R z, Hole G L S K R lo d z → short K R d ∈ F :=
    fun R z h => mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..), R, z, h, rfl⟩
  obtain ⟨D, hd, hmax⟩ := exists_max_image F card ⟨_, hF P x hh⟩
  obtain ⟨_, T, v, ht, het⟩ := mem_filter.mp hd
  let H := K.powerset.filter fun A =>
    ∃ R z, Hole G L S K R lo d z ∧ Ready G L R d A ∧ D.card ≤ (short K R d).card
  have he : ∅ ∈ H := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), T, v, ht,
    Ready.nil, (congrArg card het).ge⟩
  obtain ⟨A, ha, hb⟩ := exists_max_image H card ⟨_, he⟩
  obtain ⟨has, Q, y, hy, hr, hs⟩ := mem_filter.mp ha
  refine ⟨Q, y, A, ⟨hy, mem_powerset.mp has, hr, bad, ?_⟩, ?_⟩
  · exact fun R z B hz hk hready hm => hb B (mem_filter.mpr
      ⟨mem_powerset.mpr hk, R, z, hz, hready, hs.trans (card_le_card hm)⟩)
  exact fun R z hz => (hmax _ (hF R z hz)).trans hs

namespace Peak

variable (e : Peak G L S K A P lo d x)

include e

theorem cannot_add (hy : Hole G L S K Q lo d y) (hr : Ready G L Q d A)
    (hi : i ∈ K) (hn : i ∉ A) (hs : Step G L Q d i A)
    (same : short K P d ⊆ short K Q d) : False := by
  have h := e.best Q y (insert i A) hy (insert_subset hi e.sub) (hr.add hn hs) same
  rw [card_insert_of_notMem hn] at h
  omega

theorem full (hi : i ∈ K \ A) : (P i).card = d := by
  obtain ⟨hik, hn⟩ := mem_sdiff.mp hi
  exact le_antisymm (e.hole.pack.size i hik).2
    (le_of_not_gt fun h => e.cannot_add e.hole e.ready hik hn (.inl h) Subset.rfl)

theorem short_sub : short K P d ⊆ A := by
  intro i hi
  obtain ⟨hik, hlt⟩ := mem_filter.mp hi
  by_contra hn
  exact hlt.1.ne (e.full (mem_sdiff.mpr ⟨hik, hn⟩))

theorem hole_outside : x ∈ outside S P A := by
  refine mem_sdiff.mpr ⟨e.hole.mem, ?_⟩
  intro hx
  obtain ⟨i, hi, hv⟩ := mem_biUnion.mp hx
  exact e.hole.out (e.sub hi) hv

theorem outside_card : (outside S P A).card = (K \ A).card * d + 1 := by
  have he : (outside S P A).erase x = (K \ A).biUnion P := by
    ext v
    constructor
    · intro hv
      obtain ⟨hne, hs⟩ := mem_erase.mp hv
      obtain ⟨hvS, hn⟩ := mem_sdiff.mp hs
      obtain ⟨i, hi, hvi⟩ := e.hole.pack.covers v (mem_erase.mpr ⟨hne, hvS⟩)
      exact mem_biUnion.mpr ⟨i, mem_sdiff.mpr ⟨hi,
        fun h => hn (mem_biUnion.mpr ⟨i, h, hvi⟩)⟩, hvi⟩
    intro hv
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    obtain ⟨hik, hni⟩ := mem_sdiff.mp hi
    obtain ⟨hn, hs⟩ := mem_erase.mp (e.hole.pack.sub i hik hvi)
    refine mem_erase.mpr ⟨hn, mem_sdiff.mpr ⟨hs, ?_⟩⟩
    intro ht
    obtain ⟨j, hj, hvj⟩ := mem_biUnion.mp ht
    have heq := e.hole.pack.sep _ hik _ (e.sub hj) _ hvi hvj
    exact hni (heq.symm ▸ hj)
  rw [← card_erase_add_one e.hole_outside, he, e.hole.pack.mass sdiff_subset,
    sum_const_nat (s := K \ A) (f := fun i => (P i).card) (m := d) (fun _ hi => e.full hi)]

theorem meets (hy : y ∈ outside S P A) (hi : i ∈ A) (hl : L y i) :
    0 < deg G (P i) y := by
  by_contra hn
  have hf : Fits G L P y i := ⟨hl, fun v hv he => hn (deg_pos.mpr ⟨v, hv, he⟩)⟩
  by_cases h : y = x
  · subst y
    exact e.impossible (e.ready.augment e.sub e.hole hi hf)
  obtain ⟨hs, ho⟩ := mem_sdiff.mp hy
  obtain ⟨j, hj, hv⟩ := e.hole.pack.covers y (mem_erase.mpr ⟨h, hs⟩)
  have hn' : j ∉ A := fun k => ho (mem_biUnion.mpr ⟨j, k, hv⟩)
  exact e.cannot_add e.hole e.ready hj hn' (.inr ⟨i, hi, y, hv, hf⟩) Subset.rfl

set_option maxHeartbeats 1800000 in
theorem reassemble (hy : y ∈ outside S P A)
    (hq : Pack G L ((outside S P A).erase y) (K \ A) Q lo d) :
    ∃ R, Hole G L S K R lo d y ∧ ∀ i ∈ A, R i = P i := by
  let R := fun i => if i ∈ A then P i else Q i
  have pos : ∀ i ∈ A, R i = P i := fun i hi => ite_eq_left hi
  have neg : ∀ i ∉ A, R i = Q i := fun i hi => ite_eq_right hi
  obtain ⟨hys, hya⟩ := mem_sdiff.mp hy
  have memA : ∀ i ∈ A, ∀ v ∈ P i, v ∈ A.biUnion P :=
    fun i hi _ hv => mem_biUnion.mpr ⟨i, hi, hv⟩
  have memB : ∀ i ∈ K \ A, ∀ v ∈ Q i, v ∉ A.biUnion P :=
    fun _ hi _ hv => (mem_sdiff.mp (mem_erase.mp (hq.sub _ hi hv)).2).2
  refine ⟨R, ⟨hys, ?_⟩, pos⟩
  constructor
  · intro i hi v hv
    by_cases ha : i ∈ A
    · rw [pos i ha] at hv
      exact mem_erase.mpr ⟨fun he => hya (he ▸ memA i ha v hv),
        (mem_erase.mp (e.hole.pack.sub _ hi hv)).2⟩
    rw [neg i ha] at hv
    exact erase_subset_erase _ (outside_sub ..) (hq.sub i (mem_sdiff.mpr ⟨hi, ha⟩) hv)
  · intro v hv
    by_cases ht : v ∈ A.biUnion P
    · obtain ⟨i, hi, hv⟩ := mem_biUnion.mp ht
      exact ⟨i, e.sub hi, by rw [pos i hi]; exact hv⟩
    obtain ⟨hn, hs⟩ := mem_erase.mp hv
    obtain ⟨i, hi, hv⟩ := hq.covers v (mem_erase.mpr ⟨hn, mem_sdiff.mpr ⟨hs, ht⟩⟩)
    exact ⟨i, (mem_sdiff.mp hi).1, by rw [neg i (mem_sdiff.mp hi).2]; exact hv⟩
  · intro i hi j hj v hv hw
    by_cases ha : i ∈ A
    · rw [pos i ha] at hv
      by_cases hb : j ∈ A
      · rw [pos j hb] at hw
        exact e.hole.pack.sep _ hi _ hj _ hv hw
      rw [neg j hb] at hw
      exact (memB j (mem_sdiff.mpr ⟨hj, hb⟩) v hw (memA i ha v hv)).elim
    rw [neg i ha] at hv
    have hbi := mem_sdiff.mpr (show i ∈ K ∧ i ∉ A from ⟨hi, ha⟩)
    by_cases hb : j ∈ A
    · rw [pos j hb] at hw
      exact (memB i hbi v hv (memA j hb v hw)).elim
    rw [neg j hb] at hw
    exact hq.sep _ hbi _ (mem_sdiff.mpr ⟨hj, hb⟩) _ hv hw
  · intro i hi
    by_cases ha : i ∈ A
    · rw [pos i ha]
      exact e.hole.pack.stable i hi
    rw [neg i ha]
    exact hq.stable i (mem_sdiff.mpr ⟨hi, ha⟩)
  · intro i hi
    by_cases ha : i ∈ A
    · rw [pos i ha]
      exact e.hole.pack.listed i hi
    rw [neg i ha]
    exact hq.listed i (mem_sdiff.mpr ⟨hi, ha⟩)
  intro i hi
  by_cases ha : i ∈ A
  · rw [pos i ha]
    exact e.hole.pack.size i hi
  rw [neg i ha]
  exact hq.size i (mem_sdiff.mpr ⟨hi, ha⟩)

end Peak
end KPW2003
