module

public import KPW2003.AuxTheorems

@[expose] public section

open scoped BigOperators Classical
open Finset

namespace KPW2003

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → C → Prop} {U S : Finset V} {B K A : Finset C}
  {P : C → Finset V} {lo d : ℕ} {x : V}

noncomputable def omissions (L : V → C → Prop) (B : Finset C) (y : V) :=
  B.filter fun c => ¬ L y c

-- Cyclic translations suffice for the permutation average. For each fixed
-- class, t ↦ i + t visits each label once, so each omission spoils one t.
omit [DecidableEq V] [DecidableEq C] in
theorem avoid_omissions {b : ℕ} [NeZero b] {Q : Fin b → Finset V}
    (h : Pack G Free U univ Q lo d) (e : ↥B ≃ Fin b)
    (hm : (∑ y ∈ U, (omissions L B y).card) < b) :
    ∃ σ : Equiv.Perm (Fin b), ∀ i, ∀ y ∈ Q i, L y (e.symm (σ i)).val := by
  let bad := fun y => univ.filter fun t : Fin b =>
    ∃ i : Fin b, y ∈ Q i ∧ ¬ L y (e.symm (i + t)).val
  have hb : ∀ y ∈ U, (bad y).card ≤ (omissions L B y).card := by
    intro y hy
    obtain ⟨i, _, hi⟩ := h.covers y hy
    apply card_le_card_of_injOn (fun t : Fin b => (e.symm (i + t)).val)
    · intro t ht
      obtain ⟨j, hj, hn⟩ := (mem_filter.mp ht).2
      have he := h.sep i (mem_univ _) j (mem_univ _) y hi hj
      subst j
      exact mem_filter.mpr ⟨(e.symm (i + t)).property, hn⟩
    intro t _ u _ he
    exact add_left_cancel (e.symm.injective (Subtype.ext he))
  have hlt : (U.biUnion bad).card < (univ : Finset (Fin b)).card := by
    rw [card_univ, Fintype.card_fin]
    exact (card_biUnion_le.trans (sum_le_sum hb)).trans_lt hm
  obtain ⟨t, _, ht⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨Equiv.addRight t, ?_⟩
  intro i y hy
  by_contra hn
  exact ht (mem_biUnion.mpr ⟨y, h.sub i (mem_univ _) hy, mem_filter.mpr
    ⟨mem_univ _, i, hy, hn⟩⟩)

set_option maxHeartbeats 1800000 in
theorem few_omissions (hu : U.card = B.card * d)
    (hb : ∀ y ∈ U, deg G U y < B.card)
    (hm : (∑ y ∈ U, (omissions L B y).card) < B.card) :
    ∃ R, Pack G L U B R d d := by
  have hp := (Nat.zero_le _).trans_lt hm
  let : NeZero B.card := ⟨hp.ne'⟩
  let K' := (univ : Finset (Fin B.card))
  have hk : K'.card = B.card := by rw [show K' = univ from rfl, card_univ, Fintype.card_fin]
  obtain ⟨Q, j, hQ⟩ := balanced_partition G U K' ⟨⟨0, hp⟩, mem_univ _⟩
    (fun y hy => (hb y hy).trans_eq hk.symm)
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe B)
  obtain ⟨σ, hσ⟩ := avoid_omissions hQ e hm
  let R := fun i => if h : i ∈ B then Q (σ.symm (e ⟨i, h⟩)) else ∅
  have hr : ∀ i (hi : i ∈ B), R i = Q (σ.symm (e ⟨i, hi⟩)) := fun i hi => dite_eq_left hi
  refine ⟨R, ?_⟩
  constructor
  · intro i hi
    rw [hr i hi]
    exact hQ.sub _ (mem_univ _)
  · intro y hy
    obtain ⟨i, _, hi⟩ := hQ.covers y hy
    refine ⟨(e.symm (σ i)).val, (e.symm (σ i)).property, ?_⟩
    rw [hr _ (e.symm (σ i)).property]
    simpa using hi
  · intro i hi k hk' y h1 h2
    rw [hr i hi] at h1
    rw [hr k hk'] at h2
    have he := hQ.sep _ (mem_univ _) _ (mem_univ _) y h1 h2
    exact congrArg Subtype.val (e.injective (σ.symm.injective he))
  · intro i hi
    rw [hr i hi]
    exact hQ.stable _ (mem_univ _)
  · intro i hi y hy
    rw [hr i hi] at hy
    simpa using hσ _ y hy
  intro i hi
  rw [hr i hi, hQ.balanced_exact (d := d) (by rw [hk]; exact hu) _ (mem_univ _)]
  exact ⟨le_rfl, le_rfl⟩

theorem Peak.few_deletable (e : Peak G L S K A P lo d x) (hl : lo ≤ d)
    (hb : ∀ y ∈ outside S P A, deg G (outside S P A) y < (K \ A).card)
    (hm : (∑ y ∈ outside S P A, (omissions L (K \ A) y).card) < (K \ A).card)
    (y : V) (hy : y ∈ outside S P A) : Deletable G L S K A P lo d y := by
  have hc : ((outside S P A).erase y).card = (K \ A).card * d :=
    Nat.add_right_cancel ((card_erase_add_one hy).trans e.outside_card)
  have hd : ∀ z ∈ (outside S P A).erase y, deg G ((outside S P A).erase y) z < (K \ A).card :=
    fun z hz => (deg_mono G (erase_subset ..) z).trans_lt (hb z (mem_erase.mp hz).2)
  have hm' : (∑ z ∈ (outside S P A).erase y, (omissions L (K \ A) z).card) < (K \ A).card :=
    (sum_le_sum_of_subset (erase_subset ..)).trans_lt hm
  obtain ⟨R, hr⟩ := few_omissions hc hd hm'
  exact e.reassemble hy (hr.changeBounds fun i hi =>
    ⟨hl.trans (hr.size i hi).1, (hr.size i hi).2⟩)

end KPW2003
