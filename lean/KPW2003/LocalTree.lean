module

public import KPW2003.Budgets
public import KPW2003.PrefixTail

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003.Frame

variable {V C : Type} [DecidableEq V] [DecidableEq C] (F : Frame V C) {t i : C}

noncomputable def basepoint (ht : t ∈ F.roots) : ↥(F.block t) := ⟨t, F.in_block ht⟩
noncomputable def localPar (t : C) (i : ↥(F.block t)) : ↥(F.block t) :=
  ⟨F.par i.val, F.block_up i.property (F.par_needed _)⟩

theorem local_up (t : C) (u v : ↥(F.block t)) :
    Above (F.localPar t) u v ↔ F.needs u.val v.val := by
  have he : ∀ n, ((F.localPar t)^[n] u).val = F.par^[n] u.val := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' F.par]
      exact congrArg F.par ih
  rw [← F.ancestors (F.block_sub _ u.property)]
  exact ⟨fun ⟨n, h⟩ => ⟨n, (he n).symm.trans (congrArg Subtype.val h)⟩,
    fun ⟨n, h⟩ => ⟨n, Subtype.ext ((he n).trans h)⟩⟩

theorem local_root (ht : t ∈ F.roots) : Rooted (F.localPar t) (F.basepoint ht) := by
  refine ⟨Subtype.ext (mem_filter.mp ht).2, ?_⟩
  intro u
  apply (F.local_up t u (F.basepoint ht)).mpr
  obtain ⟨ha, he⟩ := mem_filter.mp u.property
  have h := (F.source_spec ha).2
  rw [he] at h
  exact h

theorem local_full (ht : t ∈ F.roots) (u : ↥(F.block t)) :
    u ∈ Tree.full (F.basepoint ht) ↔ u.val ∈ F.kids t := by
  rw [Tree.mem_full, kids, mem_erase, and_iff_left u.property]
  exact not_congr Subtype.ext_iff

theorem full_subtype (ht : t ∈ F.roots) :
    Tree.full (F.basepoint ht) = (F.kids t).subtype (· ∈ F.block t) := by
  ext u
  rw [F.local_full ht, mem_subtype]

theorem local_count (ht : t ∈ F.roots) : (Tree.full (F.basepoint ht)).card = F.n t := by
  unfold n
  rw [F.full_subtype ht, card_subtype,
    filter_true_of_mem (s := F.kids t) (fun _ hx => erase_subset _ _ hx)]

theorem local_match (ht : t ∈ F.roots) :
    ∃ M : Finset ↥(F.block t), M.card = (F.pairs t).card ∧
      M ⊆ Tree.full (F.basepoint ht) ∧
      Set.InjOn (F.localPar t) (↑M : Set ↥(F.block t)) ∧ Disjoint M (M.image (F.localPar t)) := by
  let M := (F.pairs t).subtype (· ∈ F.block t)
  have hs : F.pairs t ⊆ F.kids t := inter_subset_left
  have hm : ∀ u ∈ M, u.val ∈ F.M :=
    fun _ hu => (mem_inter.mp (mem_subtype.mp hu)).2
  refine ⟨M, ?_, fun u hu => (F.local_full ht u).mpr (hs (mem_subtype.mp hu)), ?_, ?_⟩
  · unfold M
    rw [card_subtype, filter_true_of_mem (fun _ hx => (hs.trans (erase_subset ..)) hx)]
  · intro u hu v hv he
    exact Subtype.ext (F.match_children.2.1 (hm _ hu) (hm _ hv) (congrArg Subtype.val he))
  apply disjoint_left.mpr
  intro u hu h
  obtain ⟨v, hv, he⟩ := mem_image.mp h
  exact disjoint_left.mp F.match_children.2.2 (hm _ hu)
    (mem_image.mpr ⟨v.val, hm _ hv, congrArg Subtype.val he⟩)

noncomputable def extendRate (t : C) (g : ↥(F.block t) → ℚ) (i : C) :=
  if h : i ∈ F.block t then g ⟨i, h⟩ else 0

theorem extend_eq (g : ↥(F.block t) → ℚ) (u : ↥(F.block t)) :
    F.extendRate t g u.val = g u := dite_eq_left u.property

theorem move_cost (ht : t ∈ F.roots) (u : ↥(F.block t))
    (hu : u ∈ Tree.full (F.basepoint ht)) {v : V} (hv : v ∈ F.P u.val)
    (ρ : ↥(F.block t) → ℚ) (hr : ∀ a, 0 ≤ ρ a ∧ ρ a ≤ 1) :
    (∑ j ∈ F.moves u.val v, (1 + F.extendRate t ρ u.val - F.extendRate t ρ j)) ≤
      Tree.cost (F.basepoint ht) (F.localPar t) ρ u := by
  let p := F.localPar t
  let root := F.basepoint ht
  let D := (F.moves u.val v).subtype (· ∈ F.block t)
  have hkid := (F.local_full ht u).mp hu
  have hsub : D ⊆ (insert (p u) (Tree.desc root p (p u))).erase u := by
    intro z hz
    have hj := mem_subtype.mp hz
    have hn := (mem_erase.mp (mem_filter.mp hj).1).1
    refine mem_erase.mpr ⟨fun he => hn (congrArg Subtype.val he), ?_⟩
    by_cases he : z = p u
    · exact mem_insert.mpr (.inl he)
    have hh := F.move_up (F.block_sub _ u.property) (F.in_kids hkid).2 hv hj
    have htop : Above p z (p u) := (F.local_up ..).mpr hh
    have hne : z ≠ root := by
      intro h
      obtain ⟨n, hh⟩ := htop
      rw [h, Function.iterate_fixed (F.local_root ht).fixed] at hh
      exact he (h.trans hh)
    exact mem_insert_of_mem (Tree.mem_desc.mpr ⟨hne, he, htop⟩)
  rw [← sum_subtype_of_mem (s := F.moves u.val v) (fun j => 1 + F.extendRate t ρ u.val - F.extendRate t ρ j)
    (p := fun j => j ∈ F.block t) (fun _ hj => F.move_block hkid hv hj)]
  simp_rw [F.extend_eq]
  exact sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => by
    linarith only [(hr u).1, (hr z).2]

-- The integer x fixes the size of the prefix, g selects the one-unit boost.
def Rates (t : C) (x g : ℕ) : Prop :=
  ∃ r a : C → ℚ, r t = 0 ∧
    (∀ i ∈ F.kids t, 0 ≤ r i ∧ r i ≤ 1 ∧ 0 ≤ a i ∧ a i ≤ 1) ∧
    ((∑ i ∈ F.kids t, r i) + x = (F.n t : ℚ) + g) ∧
    (∀ i ∈ F.kids t, F.par i = t → a i = ((x : ℚ) + g) / F.m) ∧
    (∀ i ∈ F.kids t, F.par i ≠ t → a (F.par i) + a i ≤ 1) ∧
    ∀ i ∈ F.kids t, ∀ v ∈ F.P i,
      (∑ j ∈ F.moves i v, (1 + r i - r j)) ≤ F.m * a i

set_option maxHeartbeats 1800000 in
theorem lift_rates (ht : t ∈ F.roots) (x g : ℕ)
    (ρ α : ↥(F.block t) → ℚ) (h0 : ρ (F.basepoint ht) = 0)
    (hρ : ∀ u, 0 ≤ ρ u ∧ ρ u ≤ 1)
    (hm : (∑ u ∈ Tree.full (F.basepoint ht), ρ u) + x = (F.n t : ℚ) + g)
    (hα : ∀ u ∈ Tree.full (F.basepoint ht), 0 ≤ α u ∧ α u ≤ 1 ∧
      Tree.cost (F.basepoint ht) (F.localPar t) ρ u ≤ F.m * α u)
    (hc : ∀ u ∈ Tree.full (F.basepoint ht), F.localPar t u ≠ F.basepoint ht →
      α (F.localPar t u) + α u ≤ 1)
    (hp : ∀ u ∈ Tree.full (F.basepoint ht), F.localPar t u = F.basepoint ht →
      α u = ((x : ℚ) + g) / F.m) : F.Rates t x g := by
  let u := fun (i : C) (hi : i ∈ F.kids t) =>
    (⟨i, (mem_erase.mp hi).2⟩ : ↥(F.block t))
  have hu : ∀ i (hi : i ∈ F.kids t), u i hi ∈ Tree.full (F.basepoint ht) :=
    fun _ h => (F.local_full ht _).mpr h
  refine ⟨F.extendRate t ρ, F.extendRate t α, (F.extend_eq ρ (F.basepoint ht)).trans h0,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hh := hα _ (hu i hi)
    rw [show F.extendRate t ρ i = ρ (u i hi) from F.extend_eq ρ (u i hi),
      show F.extendRate t α i = α (u i hi) from F.extend_eq α (u i hi)]
    exact ⟨(hρ _).1, (hρ _).2, hh.1, hh.2.1⟩
  · rw [← sum_subtype_of_mem (s := F.kids t) (F.extendRate t ρ) (p := fun i => i ∈ F.block t)
      (fun _ hi => (mem_erase.mp hi).2), ← F.full_subtype ht]
    simp_rw [F.extend_eq]
    exact hm
  · intro i hi he
    exact (F.extend_eq α (u i hi)).trans (hp _ (hu i hi) (Subtype.ext he))
  · intro i hi he
    have hh := hc _ (hu i hi) (fun eq => he (congrArg Subtype.val eq))
    rw [show F.extendRate t α (F.par i) = α (F.localPar t (u i hi)) from
        F.extend_eq α (F.localPar t (u i hi)),
      show F.extendRate t α i = α (u i hi) from F.extend_eq α (u i hi)]
    exact hh
  intro i hi v hv
  rw [show F.extendRate t α i = α (u i hi) from F.extend_eq α (u i hi)]
  exact (F.move_cost ht _ (hu i hi) hv ρ hρ).trans (hα _ (hu i hi)).2.2

def Cut (t : C) (x : ℕ) : Prop :=
  x ≤ F.n t ∧ x ≤ F.gap t + 1 ∧ F.Rates t x 0 ∧
    (x = F.gap t + 1 → F.n t + 2 ≤ F.m → F.Rates t x 1)

set_option maxHeartbeats 1800000 in
theorem cuts (ht : t ∈ F.ctrl) : ∃ x, F.Cut t x := by
  have hrt := F.ctrl_root ht
  obtain ⟨h1, h2⟩ := (mem_filter.mp ht).2
  obtain ⟨M, he, hs, hi, hd⟩ := F.local_match hrt
  have hn := F.local_count hrt
  have hgap : (Tree.full (F.basepoint hrt)).card - M.card = F.gap t := by
    unfold gap
    rw [hn, he]
  obtain ⟨X, Y, hu, hdis, _, hx, reg, boost⟩ :=
    Tree.decompose (F.local_root hrt) hs hi hd (m := F.m)
      (by rw [hn]; exact h1) (by rw [hgap]; exact h2)
  have hxy := congrArg card hu
  rw [card_union_of_disjoint hdis, hn] at hxy
  have hsub : Y ⊆ Tree.full (F.basepoint hrt) := by
    rw [← hu]
    exact subset_union_right
  rw [hgap] at hx
  refine ⟨X.card, by omega, hx, ?_, ?_⟩
  · let ρ := fun u => if u ∈ Y then (1 : ℚ) else 0
    let α := fun u => Tree.cost (F.basepoint hrt) (F.localPar t) ρ u / F.m
    obtain ⟨ha, hc, hp⟩ := reg
    apply F.lift_rates hrt _ _ ρ α
    · exact ite_eq_right (fun h => (Tree.mem_full.mp (hsub h)) rfl)
    · intro u
      unfold ρ
      split <;> norm_num
    · unfold ρ
      rw [← sum_filter, filter_mem_eq_of_subset hsub, sum_const, nsmul_eq_mul, mul_one,
        Nat.cast_zero, add_zero, add_comm]
      exact_mod_cast hxy
    · intro u h
      refine ⟨(ha u h).1, (ha u h).2, ?_⟩
      unfold α
      rw [mul_div_cancel₀ _ (by exact_mod_cast F.m_pos.ne' : (F.m : ℚ) ≠ 0)]
    · exact hc
    intro u h e
    rw [Nat.cast_zero, add_zero]
    exact hp u h e
  intro hxe hsmall
  obtain ⟨ρ, α, hr, hw, hsum, ha, hc, hp⟩ :=
    boost (by rw [hgap]; exact hxe) (by rw [hn]; exact hsmall)
  refine F.lift_rates hrt _ _ ρ α hr hw ?_ ha hc ?_
  · have hh : (X.card : ℚ) + Y.card = F.n t := by exact_mod_cast hxy
    rw [Nat.cast_one]
    linarith only [hsum, hh]
  rw [Nat.cast_one]
  exact hp

end KPW2003.Frame
