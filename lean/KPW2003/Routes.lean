module

public import KPW2003.Heavy
public import KPW2003.ForestMatching

@[expose] public section

open scoped Classical
open Finset

namespace KPW2003

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → C → Prop} {S : Finset V} {K A H : Finset C}
  {P Q : C → Finset V} {d k : ℕ} {x y v : V} {i j : C}

-- Need i j says that no route from i to a vacancy avoids j.
def Need (G : SimpleGraph V) (L : V → C → Prop) (P : C → Finset V)
    (d : ℕ) (A : Finset C) (i j : C) : Prop :=
  ∀ B ⊆ A, Ready G L P d B → i ∈ B → j ∈ B

omit [DecidableEq V] in
theorem Ready.largest (G : SimpleGraph V) (L : V → C → Prop) (P : C → Finset V)
    (d : ℕ) (A : Finset C) :
    ∃ B ⊆ A, Ready G L P d B ∧ (∀ i ∈ A, Step G L P d i B → i ∈ B) ∧
      ∀ D ⊆ A, Ready G L P d D → D ⊆ B := by
  let F := A.powerset.filter (Ready G L P d)
  have hn : (∅ : Finset C) ∈ F :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), Ready.nil⟩
  obtain ⟨B, hb, hmax⟩ := exists_max_image F card ⟨_, hn⟩
  obtain ⟨hs, hr⟩ := mem_filter.mp hb
  have hsub := mem_powerset.mp hs
  have hcl : ∀ i ∈ A, Step G L P d i B → i ∈ B := by
    intro i hi h
    by_contra he
    have hc := hmax (insert i B)
      (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi hsub), hr.add he h⟩)
    rw [card_insert_of_notMem he] at hc
    omega
  refine ⟨B, hsub, hr, hcl, ?_⟩
  intro D hd hD
  by_contra hn'
  obtain ⟨i, hi, hni, hs⟩ := hD.some_step hn'
  exact hni (hcl i (hd hi) hs)

omit [DecidableEq V] in
theorem Need.follow (h : Need G L P d A i j) (hi : i ∈ A) (hne : i ≠ j)
    {q : C} (hv : v ∈ P i) (hf : Fits G L P v q) : Need G L P d A q j := by
  intro B hB hr hq
  by_cases hb : i ∈ B
  · exact h B hB hr hb
  have hh := h (insert i B) (insert_subset hi hB)
    (hr.add hb (.inr ⟨q, hq, v, hv, hf⟩)) (mem_insert_self ..)
  exact (mem_insert.mp hh).resolve_left hne.symm

structure Route (G : SimpleGraph V) (L : V → C → Prop) (P : C → Finset V)
    (d : ℕ) (A : Finset C) where
  rank : C → ℕ
  parent : C → C
  witness : C → V
  order : ∀ i ∈ A, rank i < A.card
  edge : ∀ i ∈ A, ¬ (P i).card < d →
    parent i ∈ A ∧ rank (parent i) < rank i ∧ witness i ∈ P i ∧
    Fits G L P (witness i) (parent i) ∧
    ∃ B ⊆ A.erase i, Ready G L P d B ∧ parent i ∈ B

omit [DecidableEq V] in
theorem Ready.routes (hr : Ready G L P d A) (x : V) : Nonempty (Route G L P d A) := by
  induction hr with
  | nil => exact ⟨⟨fun _ => 0, id, fun _ => x, by simp, by simp⟩⟩
  | @add B i hB hn hs ih =>
    obtain ⟨f⟩ := ih
    obtain ⟨j, v, hnew⟩ : ∃ j v, ¬ (P i).card < d →
        j ∈ B ∧ v ∈ P i ∧ Fits G L P v j := by
      rcases hs with h | ⟨j, hj, v, hv⟩
      · exact ⟨i, x, fun k => (k h).elim⟩
      exact ⟨j, v, fun _ => ⟨hj, hv⟩⟩
    have ne : ∀ a ∈ B, a ≠ i := fun _ ha e => hn (e ▸ ha)
    refine ⟨⟨Function.update f.rank i B.card, Function.update f.parent i j,
      Function.update f.witness i v, ?_, ?_⟩⟩
    · intro a ha
      rw [card_insert_of_notMem hn]
      rcases mem_insert.mp ha with he | ha
      · subst a
        rw [Function.update_self]
        exact Nat.lt_succ_self _
      rw [Function.update_of_ne (ne a ha)]
      exact Nat.lt_succ_of_lt (f.order a ha)
    intro a ha hfull
    rcases mem_insert.mp ha with he | ha
    · subst a
      obtain ⟨hj, hv, hf⟩ := hnew hfull
      rw [Function.update_self, Function.update_self, Function.update_self,
        Function.update_of_ne (ne j hj), erase_insert hn]
      exact ⟨mem_insert_of_mem hj, f.order _ hj, hv, hf, B, Subset.rfl, hB, hj⟩
    obtain ⟨hp, hlt, hv, hf, T, ht, hr, hm⟩ := f.edge a ha hfull
    rw [Function.update_of_ne (ne a ha), Function.update_of_ne (ne a ha),
      Function.update_of_ne (ne a ha), Function.update_of_ne (ne _ hp)]
    exact ⟨mem_insert_of_mem hp, hlt, hv, hf, T,
      ht.trans (erase_subset_erase _ (subset_insert ..)), hr, hm⟩

namespace Route

variable (f : Route G L P d A)

noncomputable def genuine (f : Route G L P d A) : Finset C :=
  A.filter fun w => ¬ (P w).card < d ∧ Need G L P d A w (f.parent w)

def Marked (f : Route G L P d A) (y : V) (i : C) : Prop :=
  ∃ w ∈ f.genuine, f.parent w = i ∧ G.Adj y (f.witness w)

omit [DecidableEq V] in
theorem down (w : C) (hw : w ∈ f.genuine) : f.rank (f.parent w) < f.rank w :=
  (f.edge w (mem_filter.mp hw).1 (mem_filter.mp hw).2.1).2.1

theorem saturated (e : Critical G L S K k d A P x) (w : C) (hw : w ∈ f.genuine) :
    d ≤ (P (f.parent w)).card + 1 := by
  obtain ⟨ha, hfull, _⟩ := mem_filter.mp hw
  obtain ⟨hp, _, hv, hf, _⟩ := f.edge w ha hfull
  by_cases hs : (P (f.parent w)).card < d
  · have hsize := (e.peak.hole.pack.size w (e.peak.sub ha)).2
    exact (root_saturated e.peak.hole e.first e.data.capacity (e.peak.sub ha) (e.peak.sub hp)
      (by omega) hs hv hf).ge
  omega

theorem witness_no_solo (e : Critical G L S K k d A P x) (hi : i ∈ A)
    (hfull : ¬ (P i).card < d) (hd : Deletable G L S K A P 0 d y) :
    ¬ Solo G L P y i (f.witness i) := by
  intro hs
  obtain ⟨R, hR⟩ := hd.replace e.peak.sub hi hs
  obtain ⟨_, _, _, fit, T, ht, hr, hp⟩ := f.edge i hi hfull
  have hr' := hr.congr (Q := R) (fun _ hj => hR.away _ (ht hj))
  have hf : Fits G L R (f.witness i) (f.parent i) := by
    unfold Fits
    rw [hR.away _ (ht hp)]
    exact fit
  exact e.peak.impossible (hr'.augment (ht.trans ((erase_subset ..).trans e.peak.sub))
    hR.hole hp hf)

set_option maxHeartbeats 1800000 in
theorem unmarked_survives (e : Critical G L S K k d A P x) (hi : i ∈ A)
    (hd : Deletable G L S K A P 0 d y) (hs : Solo G L P y i v)
    (h : Replaced G L S K A P Q 0 d y i v) (un : ¬ f.Marked y i) : Ready G L Q d A := by
  obtain ⟨B, hb, hr, close, large⟩ := Ready.largest G L Q d A
  suffices ha : A ⊆ B by rwa [Subset.antisymm ha hb]
  by_contra hn
  obtain ⟨w, hw, hmin⟩ := exists_min_image (A \ B) f.rank (sdiff_nonempty.mpr hn)
  obtain ⟨hwa, hwb⟩ := mem_sdiff.mp hw
  have hsize : (Q w).card = (P w).card := by
    by_cases he : w = i
    · subst w
      exact h.size
    rw [h.away w (mem_erase.mpr ⟨he, hwa⟩)]
  have hfull : ¬ (P w).card < d := fun hlt => hwb (close w hwa (.inl (hsize.trans_lt hlt)))
  obtain ⟨hp, hlt, hv, hf, _⟩ := f.edge w hwa hfull
  have hpb : f.parent w ∈ B := by
    by_contra hnp
    exact hlt.not_ge (hmin _ (mem_sdiff.mpr ⟨hp, hnp⟩))
  apply hwb
  apply close w hwa
  refine .inr ⟨f.parent w, hpb, f.witness w, ?_, hf.1, ?_⟩
  · by_cases he : w = i
    · subst w
      have hn' : f.witness i ≠ v :=
        fun eq => f.witness_no_solo e hi hfull hd (eq.symm ▸ hs)
      rw [h.here]
      exact mem_insert_of_mem (mem_erase.mpr ⟨hn', hv⟩)
    rw [h.away w (mem_erase.mpr ⟨he, hwa⟩)]
    exact hv
  by_cases he : f.parent w = i
  · have need : Need G L P d A w i := by
      intro T ht htR hwT
      by_contra hni
      have heq : ∀ a ∈ T, Q a = P a :=
        fun _ ha => h.away _ (mem_erase.mpr ⟨fun h' => hni (h' ▸ ha), ht ha⟩)
      exact hwb (large T ht (htR.congr heq) hwT)
    have genuineW : w ∈ f.genuine := mem_filter.mpr ⟨hwa, hfull, he.symm ▸ need⟩
    rw [he, h.here]
    intro z hz ha
    rcases mem_insert.mp hz with rfl | hz
    · exact un ⟨w, genuineW, he, ha.symm⟩
    exact hf.2 _ (by rw [he]; exact (mem_erase.mp hz).2) ha
  rw [h.away _ (mem_erase.mpr ⟨he, hp⟩)]
  exact hf.2

end Route

theorem Heavy.deletable (h : Heavy G L S K A P d x H) (e : Critical G L S K k d A P x)
    (hy : y ∈ side P x H) : Deletable G L S K A P 0 d y := by
  obtain ⟨Q, hQ, he⟩ := h.mobile y hy
  exact ⟨Q, hQ, fun i hi => he i (mem_sdiff.mpr
    ⟨e.peak.sub hi, fun h' => (mem_sdiff.mp (h.sub h')).2 hi⟩)⟩

end KPW2003
