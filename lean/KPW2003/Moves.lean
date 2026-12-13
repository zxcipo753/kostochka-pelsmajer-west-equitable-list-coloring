module

public import KPW2003.Packing

@[expose] public section

open scoped Classical
open Finset

namespace KPW2003

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → C → Prop} {S : Finset V} {K A B : Finset C}
  {P Q : C → Finset V} {lo d : ℕ} {i j : C} {x : V}

def Step (G : SimpleGraph V) (L : V → C → Prop) (P : C → Finset V) (d : ℕ)
    (i : C) (A : Finset C) : Prop :=
  (P i).card < d ∨ ∃ j ∈ A, ∃ v ∈ P i, Fits G L P v j

-- An insertion order both certifies accessibility and selects an acyclic
-- forest of witnesses. A move goes to a color already inserted.
inductive Ready (G : SimpleGraph V) (L : V → C → Prop) (P : C → Finset V)
    (d : ℕ) : Finset C → Prop where
  | nil : Ready G L P d ∅
  | add {A : Finset C} {i : C} : Ready G L P d A → i ∉ A → Step G L P d i A →
      Ready G L P d (insert i A)

omit [DecidableEq V] in
theorem Ready.congr (h : Ready G L P d A) (he : ∀ i ∈ A, Q i = P i) :
    Ready G L Q d A := by
  induction h with
  | nil => exact .nil
  | @add B i _ hn hs ih =>
    apply Ready.add (ih fun j hj => he j (mem_insert_of_mem hj)) hn
    have hi := he i (mem_insert_self ..)
    rcases hs with hs | ⟨j, hj, v, hv, hf⟩
    · exact .inl (by rw [hi]; exact hs)
    refine .inr ⟨j, hj, v, hi.symm ▸ hv, hf.1, ?_⟩
    rw [he j (mem_insert_of_mem hj)]
    exact hf.2

omit [DecidableEq V] in
theorem Ready.step (h : Ready G L P d A) (hi : i ∈ A) :
    Step G L P d i (A.erase i) := by
  induction h with
  | nil => simp at hi
  | @add B j _ hn hs ih =>
    rcases mem_insert.mp hi with rfl | hi
    · rw [erase_insert hn]
      exact hs
    rcases ih hi with h | ⟨k, hk, hv⟩
    · exact .inl h
    exact .inr ⟨k, mem_erase.mpr ⟨(mem_erase.mp hk).1,
      mem_insert_of_mem (mem_erase.mp hk).2⟩, hv⟩

theorem Ready.augment (h : Ready G L P d A) (hA : A ⊆ K)
    (hx : Hole G L S K P lo d x) (hi : i ∈ A) (hf : Fits G L P x i) :
    ∃ Q, Pack G L S K Q lo d := by
  suffices aux : ∀ (Q : C → Finset V) (y : V) (c : C), (∀ j ∈ A, Q j = P j) →
      Hole G L S K Q lo d y → c ∈ A → Fits G L Q y c → ∃ R, Pack G L S K R lo d by
    exact aux P x i (fun _ _ => rfl) hx hi hf
  clear hx hi hf
  induction h with
  | nil => simp
  | @add B j _ hn hs ih =>
    intro Q y c he hy hc hfit
    have hBK : B ⊆ K := (subset_insert _ _).trans hA
    have hQB : ∀ k ∈ B, Q k = P k := fun k hk => he k (mem_insert_of_mem hk)
    rcases mem_insert.mp hc with ec | hc
    · subst j
      have hcK := hA (mem_insert_self ..)
      have eqc := he c (mem_insert_self ..)
      rcases hs with h | ⟨k, hk, v, hv, hf'⟩
      · exact ⟨_, hy.fill hcK (by rw [eqc]; exact h) hfit⟩
      have hv' : v ∈ Q c := eqc.symm ▸ hv
      obtain ⟨hy', _⟩ := hy.swap hcK hv' hfit.1 (fun w hw e => (hfit.2 w hw e).elim)
      have he' : ∀ a ∈ B, replaceAt Q c y v a = P a :=
        fun a ha => (unchanged (fun (e : a = c) => hn (e ▸ ha))).trans (hQB a ha)
      have fit : Fits G L (replaceAt Q c y v) v k := by
        unfold Fits
        rw [he' k hk]
        exact hf'
      exact ih hBK _ _ _ he' hy' hk fit
    exact ih hBK _ _ _ hQB hy hc hfit

omit [DecidableEq V] in
theorem Ready.some_step (h : Ready G L P d A) (hn : ¬ A ⊆ B) :
    ∃ i ∈ A, i ∉ B ∧ Step G L P d i B := by
  induction h with
  | nil => exact (hn (empty_subset _)).elim
  | @add T i _ _ hs ih =>
    by_cases ht : T ⊆ B
    · refine ⟨i, mem_insert_self .., fun hi => hn (insert_subset hi ht), ?_⟩
      rcases hs with h | ⟨j, hj, hv⟩
      · exact .inl h
      exact .inr ⟨j, ht hj, hv⟩
    obtain ⟨j, hj, hj', hs'⟩ := ih ht
    exact ⟨j, mem_insert_of_mem hj, hj', hs'⟩

noncomputable def terminals (G : SimpleGraph V) (L : V → C → Prop)
    (P : C → Finset V) (d : ℕ) (A : Finset C) : Finset C :=
  A.filter fun i => Ready G L P d (A.erase i)

-- A terminal w with a large set B of classes it cannot move to. This
-- cardinal formulation avoids choosing a linear order on the color type.
set_option maxHeartbeats 1800000 in
omit [DecidableEq V] in
theorem Ready.terminal (h : Ready G L P d A) (ha : A.Nonempty) :
    ∃ w ∈ terminals G L P d A, ∃ B ⊆ A, w ∉ B ∧
      A.card ≤ B.card + (terminals G L P d A).card + 1 ∧
      ∀ j ∈ B, ∀ v ∈ P w, ¬ Fits G L P v j := by
  let T := terminals G L P d A
  let F := A.powerset.filter fun B => Ready G L P d B ∧ ∀ i ∈ A, i ∉ B → i ∈ T
  have haf : A ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (Subset.rfl), h, fun _ hi hn => (hn hi).elim⟩
  obtain ⟨D, hD, hmin⟩ := exists_min_image F card ⟨A, haf⟩
  obtain ⟨hd, hr, ht⟩ := mem_filter.mp hD
  have hda := mem_powerset.mp hd
  cases hr with
  | nil =>
    obtain ⟨w, hw⟩ := ha
    have hat : A ⊆ T := fun i hi => ht i hi (notMem_empty i)
    exact ⟨w, hat hw, ∅, empty_subset _, notMem_empty _, by
      change A.card ≤ _ + T.card + 1
      have := card_le_card hat
      omega, by simp⟩
  | @add D i hr hn _ =>
    have hi := hda (mem_insert_self ..)
    have hdas : D ⊆ A := (subset_insert _ _).trans hda
    have hnt : i ∉ T := by
      intro hit
      have hd' : D ∈ F := by
        refine mem_filter.mpr ⟨mem_powerset.mpr hdas, hr, ?_⟩
        intro j hj hjd
        by_cases he : j = i
        · exact he.symm ▸ hit
        exact ht _ hj (fun k => hjd ((mem_insert.mp k).resolve_left he))
      have hc := hmin D hd'
      rw [card_insert_of_notMem hn] at hc
      omega
    let H := (A.erase i).powerset.filter fun B => D ⊆ B ∧ Ready G L P d B
    have hd' : D ∈ H := mem_filter.mpr ⟨mem_powerset.mpr
      (fun _ hz => mem_erase.mpr ⟨fun e => hn (e ▸ hz), hdas hz⟩), Subset.rfl, hr⟩
    obtain ⟨B, hb, hmax⟩ := exists_max_image H card ⟨D, hd'⟩
    obtain ⟨hba, hdb, hrb⟩ := mem_filter.mp hb
    have hbs := mem_powerset.mp hba
    have hns : ¬ A.erase i ⊆ B := by
      intro he
      exact hnt (mem_filter.mpr ⟨hi, (Subset.antisymm hbs he) ▸ hrb⟩)
    obtain ⟨w, hw, hwb⟩ := not_subset.mp hns
    obtain ⟨hwi, hwa⟩ := mem_erase.mp hw
    have hsub : A ⊆ insert i (B ∪ T) := by
      intro v hv
      by_cases he : v = i
      · exact mem_insert.mpr (.inl he)
      by_cases hvb : v ∈ B
      · exact mem_insert_of_mem (mem_union_left _ hvb)
      exact mem_insert_of_mem (mem_union_right _ (ht _ hv
        (fun k => hvb (hdb ((mem_insert.mp k).resolve_left he)))))
    refine ⟨w, ht _ hwa (fun k => hwb (hdb ((mem_insert.mp k).resolve_left hwi))),
      B, hbs.trans (erase_subset ..), hwb, ?_, ?_⟩
    · exact (card_le_card hsub).trans ((card_insert_le _ _).trans
        (Nat.add_le_add_right (card_union_le B T) 1))
    intro j hj v hv hf
    have hnew : insert w B ∈ H := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hw hbs), hdb.trans (subset_insert _ _),
        hrb.add hwb (.inr ⟨j, hj, v, hv, hf⟩)⟩
    have hc := hmax _ hnew
    rw [card_insert_of_notMem hwb] at hc
    omega

end KPW2003
