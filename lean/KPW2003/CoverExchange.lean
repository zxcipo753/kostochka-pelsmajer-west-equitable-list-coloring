module

public import KPW2003.WeightedCover

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003.Route

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → C → Prop} {S : Finset V} {K A H : Finset C}
  {P : C → Finset V} {d k : ℕ} {x : V} (f : Route G L P d A)
  (e : Critical G L S K k d A P x) (h : Heavy G L S K A P d x H)

noncomputable def recipients (i : C) :=
  if (P i).card < d then P i else (P i).erase (f.witness i)

include e in
theorem recipients_card {i : C} (hi : i ∈ A) : (f.recipients i).card = room P d i := by
  have := (e.peak.hole.pack.size i (e.peak.sub hi)).2
  unfold recipients room
  split
  · omega
  next hn =>
    have := card_erase_add_one (f.edge i hi hn).2.2.1
    omega

-- The hole is on the inaccessible side. Thus the slack in the accessible
-- count is exactly k*d - |S|, even when empty colors are retained.
include e in
theorem recipients_total :
    (∑ i ∈ A, (f.recipients i).card) + (big P d A).card + 1 + (k * d - S.card) =
      (k - (K \ A).card) * d := by
  rw [sum_congr rfl (fun _ hi => f.recipients_card e hi), e.rooms]
  have hsub : A.biUnion P ⊆ S :=
    biUnion_subset.mpr fun _ hi => (e.peak.hole.pack.sub _ (e.peak.sub hi)).trans (erase_subset ..)
  have he : (outside S P A).card + (A.biUnion P).card = S.card :=
    card_sdiff_add_card_eq_card hsub
  rw [e.peak.outside_card, e.peak.hole.pack.mass e.peak.sub] at he
  have hm : (k - (K \ A).card) * d + (K \ A).card * d = k * d := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (e.fewer Subset.rfl).le]
  have := e.data.order
  omega

noncomputable def diagram (S : Finset V) (K H : Finset C) (k : ℕ) (x : V) :
    Cover.Diagram V C :=
  ⟨G, side P x H, A, f.genuine, f.parent, f.witness, f.recipients, hits G L P A,
    k - (K \ A).card, H.card, d, (big P d A).card, k * d - S.card⟩

set_option maxHeartbeats 2400000 in
include e h in
theorem diagram_valid : (f.diagram S K H k x).Valid := by
  refine ⟨e.side_card h.sub, f.recipients_total e, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hs : i ∈ A ∧ d ≤ (P i).card + 1 := by
      rcases mem_union.mp hi with he | he
      · obtain ⟨ha, hf, _⟩ := mem_filter.mp (show i ∈ f.genuine from he)
        exact ⟨ha, by omega⟩
      obtain ⟨j, hj, rfl⟩ := mem_image.mp (show i ∈ f.genuine.image f.parent from he)
      exact ⟨(f.edge _ (mem_filter.mp hj).1 (mem_filter.mp hj).2.1).1, f.saturated e j hj⟩
    refine ⟨hs.1, ?_⟩
    change (f.recipients i).card + 1 = d
    rw [f.recipients_card e hs.1]
    have := e.data.capacity
    unfold room
    omega
  · intro y hy
    have hyH : y ∈ side P x H := hy
    obtain ⟨ha, hd⟩ := e.payer_bounds h hyH
    have hs : (f.diagram S K H k x).residual ∅ y ⊆ extra G L P A y := by
      intro i hi
      obtain ⟨hi, _, _, hadj⟩ := mem_filter.mp hi
      exact f.marker_extra e h hyH hi hadj
    refine ⟨filter_subset .., ?_, ?_, fun i hi hadj => (mem_filter.mp
      (f.marker_extra e h hyH hi hadj)).2.2⟩
    · change k - (K \ A).card + (1 + deg G (side P x H) y) ≤ H.card + (hits G L P A y).card
      omega
    change 1 + deg G (side P x H) y + ((f.diagram S K H k x).residual ∅ y).card ≤ H.card
    have := card_le_card hs
    omega
  · intro y hy i hi
    have hh : i ∈ hits G L P A y := (mem_filter.mp hi).1
    obtain ⟨ha, hl, ho⟩ := mem_filter.mp hh
    obtain ⟨v, hv, hadj, _⟩ := deg_one.mp ho
    refine ⟨v, ?_, hadj⟩
    change v ∈ f.recipients i
    unfold recipients
    split
    · exact hv
    next hn =>
      refine mem_erase.mpr ⟨?_, hv⟩
      intro he
      subst v
      exact f.witness_no_solo e ha hn (h.deletable e hy) (solo_of_one hl hv hadj ho)
  intro i hi v hv y hy z hz hiy hiz hey hez hne
  have hv' : v ∈ P i := by
    change v ∈ f.recipients i at hv
    unfold recipients at hv
    split at hv
    · exact hv
    exact (mem_erase.mp hv).2
  have hyy : i ∈ hits G L P A y := (mem_filter.mp hiy).1
  have hzz : i ∈ hits G L P A z := (mem_filter.mp hiz).1
  have hu : ¬ f.Marked y i := (mem_filter.mp hiy).2
  obtain ⟨_, hl, ho⟩ := mem_filter.mp hyy
  obtain ⟨_, hlz, hoz⟩ := mem_filter.mp hzz
  have sy := solo_of_one hl hv' (show G.Adj y v from hey) ho
  have sz := solo_of_one hlz hv' (show G.Adj z v from hez) hoz
  have hd := h.deletable e hy
  obtain ⟨Q, hQ⟩ := hd.replace e.peak.sub hi sy
  have hr := f.unmarked_survives e hi hd sy hQ hu
  exact (e.peak.other_payer hQ hr hi (e.side_sub h.sub hz) sz hne.symm).symm

-- This version starts before Frame, so neither matching conclusion is an input.
include e h in
theorem weighted_matching :
    k - (K \ A).card + 1 ≤ 2 * H.card ∧
    ∃ M, Forest.Matching f.parent f.genuine M ∧
      k - (K \ A).card + 1 ≤ H.card + M.card := by
  have hs : f.genuine ⊆ big P d A := by
    intro i hi
    obtain ⟨ha, hf, _⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨ha, hf⟩
  exact Cover.Diagram.consequences (f.diagram_valid e h)
    (Cover.reciprocal_feasible G (side P x H)) (card_le_card hs) f.rank f.down

end KPW2003.Route
