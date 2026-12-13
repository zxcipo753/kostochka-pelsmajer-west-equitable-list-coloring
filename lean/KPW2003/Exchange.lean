module

public import KPW2003.Extremal

@[expose] public section

open scoped Classical
open Finset

namespace KPW2003

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → C → Prop} {S : Finset V} {K A : Finset C}
  {P Q : C → Finset V} {lo d : ℕ} {i j : C} {x y z v : V}

structure Solo (G : SimpleGraph V) (L : V → C → Prop) (P : C → Finset V)
    (y : V) (i : C) (v : V) : Prop where
  listed : L y i
  mem : v ∈ P i
  edge : G.Adj y v
  only : ∀ w ∈ P i, G.Adj y w → w = v

omit [DecidableEq V] [DecidableEq C] in
theorem solo_of_one (hl : L y i) (hv : v ∈ P i) (he : G.Adj y v)
    (ho : deg G (P i) y = 1) : Solo G L P y i v := by
  obtain ⟨u, _, _, hn⟩ := deg_one.mp ho
  exact ⟨hl, hv, he, fun w hw ha => (hn w hw ha).trans (hn v hv he).symm⟩

def Deletable (G : SimpleGraph V) (L : V → C → Prop) (S : Finset V) (K A : Finset C)
    (P : C → Finset V) (lo d : ℕ) (y : V) : Prop :=
  ∃ Q, Hole G L S K Q lo d y ∧ ∀ i ∈ A, Q i = P i

structure Replaced (G : SimpleGraph V) (L : V → C → Prop) (S : Finset V) (K A : Finset C)
    (P Q : C → Finset V) (lo d : ℕ) (y : V) (i : C) (v : V) : Prop where
  hole : Hole G L S K Q lo d v
  here : Q i = insert y ((P i).erase v)
  size : (Q i).card = (P i).card
  away : ∀ j ∈ A.erase i, Q j = P j

theorem Deletable.replace (h : Deletable G L S K A P lo d y)
    (ha : A ⊆ K) (hi : i ∈ A) (hs : Solo G L P y i v) :
    ∃ Q, Replaced G L S K A P Q lo d y i v := by
  obtain ⟨R, hr, he⟩ := h
  have hv : v ∈ R i := by rw [he i hi]; exact hs.mem
  have hu : ∀ w ∈ R i, G.Adj y w → w = v := by rw [he i hi]; exact hs.only
  obtain ⟨hq, hc⟩ := hr.swap (ha hi) hv hs.listed hu
  refine ⟨_, hq, ?_, hc.trans (congrArg card (he i hi)), ?_⟩
  · rw [replaced, he i hi]
  exact fun _ hj => (unchanged (mem_erase.mp hj).1).trans (he _ (mem_erase.mp hj).2)

namespace Peak

variable (e : Peak G L S K A P lo d x)

include e

theorem witness_exclusion (h : Replaced G L S K A P Q lo d y i v)
    (hj : j ∈ A.erase i) (hr : Ready G L P d (A.erase i)) :
    ¬ Fits G L P v j := by
  intro hf
  have fit : Fits G L Q v j := by unfold Fits; rw [h.away _ hj]; exact hf
  exact e.impossible ((hr.congr h.away).augment ((erase_subset ..).trans e.sub) h.hole hj fit)

theorem terminal_survives (h : Replaced G L S K A P Q lo d y i v)
    (ht : i ∈ terminals G L P d A) : Ready G L Q d A := by
  obtain ⟨hi, hr⟩ := mem_filter.mp ht
  have step : Step G L Q d i (A.erase i) := by
    rcases e.ready.step hi with hs | ⟨j, hj, w, hw, hf⟩
    · exact .inl (by rw [h.size]; exact hs)
    have hn : w ≠ v := by
      rintro rfl
      exact e.witness_exclusion h hj hr hf
    refine .inr ⟨j, hj, w, ?_, ?_⟩
    · rw [h.here]
      exact mem_insert_of_mem (mem_erase.mpr ⟨hn, hw⟩)
    unfold Fits
    rw [h.away _ hj]
    exact hf
  have hq := (hr.congr h.away).add (notMem_erase i A) step
  rwa [insert_erase hi] at hq

theorem no_move_after (h : Replaced G L S K A P Q lo d y i v)
    (hr : Ready G L Q d A) (hj : j ∈ A.erase i) : ¬ Fits G L P v j := by
  intro hf
  have fit : Fits G L Q v j := by unfold Fits; rw [h.away _ hj]; exact hf
  exact e.impossible (hr.augment e.sub h.hole (mem_erase.mp hj).2 fit)

theorem other_payer (h : Replaced G L S K A P Q lo d y i v)
    (hr : Ready G L Q d A) (hi : i ∈ A)
    (hz : z ∈ outside S P A) (hs : Solo G L P z i v)
    (hne : z ≠ y) : G.Adj z y := by
  by_contra hn
  obtain ⟨hzS, hzA⟩ := mem_sdiff.mp hz
  obtain ⟨j, hj, hzj⟩ := h.hole.pack.covers z (mem_erase.mpr ⟨hs.edge.ne, hzS⟩)
  have hjn : j ∉ A := by
    intro ha
    by_cases he : j = i
    · subst j
      rw [h.here] at hzj
      exact hzA (mem_biUnion.mpr ⟨i, hi, (mem_erase.mp
        ((mem_insert.mp hzj).resolve_left hne)).2⟩)
    rw [h.away _ (mem_erase.mpr ⟨he, ha⟩)] at hzj
    exact hzA (mem_biUnion.mpr ⟨j, ha, hzj⟩)
  have same : short K P d ⊆ short K Q d := by
    intro k hk
    have hka := e.short_sub hk
    obtain ⟨hkk, hlt⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨hkk, ?_⟩
    by_cases he : k = i
    · subst k
      rw [h.size]
      exact hlt
    rw [h.away _ (mem_erase.mpr ⟨he, hka⟩)]
    exact hlt
  refine e.cannot_add h.hole hr hj hjn ?_ same
  refine .inr ⟨i, hi, z, hzj, hs.listed, ?_⟩
  rw [h.here]
  intro w hw he
  rcases mem_insert.mp hw with rfl | hw
  · exact hn he
  exact (mem_erase.mp hw).1 (hs.only w (mem_erase.mp hw).2 he)

end Peak
end KPW2003
