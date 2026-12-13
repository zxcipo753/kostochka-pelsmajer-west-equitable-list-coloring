module

public import KPW2003.Weights
public import KPW2003.Paths

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003.Frame

variable {V C : Type} [DecidableEq V] [DecidableEq C] (F : Frame V C)
  {i j t q : C}

def needs (i j : C) := Need F.G F.L F.P F.d F.A i j

theorem needs_self (i : C) : F.needs i i := fun _ _ _ h => h
theorem needs_trans (h : F.needs i j) (k : F.needs j q) : F.needs i q :=
  fun T hs hr hi => k _ hs hr (h T hs hr hi)
theorem needed_in (h : F.needs i j) (hi : i ∈ F.A) : j ∈ F.A :=
  h _ Subset.rfl F.e.peak.ready hi

theorem need_full (hi : i ∈ F.A) (h : F.needs i j) (hn : i ≠ j) : i ∈ F.D := by
  refine mem_filter.mpr ⟨hi, ?_⟩
  intro hl
  have ht := h {i} (singleton_subset_iff.mpr hi) (Ready.nil.add (notMem_empty _) (.inl hl))
    (mem_singleton_self i)
  exact hn (mem_singleton.mp ht).symm

theorem need_rank (hi : i ∈ F.A) (h : F.needs i j) (hn : i ≠ j) :
    F.f.rank j < F.f.rank i := by
  induction i using (measure F.f.rank).wf.induction with
  | _ i ih =>
    have hf := (mem_filter.mp (F.need_full hi h hn)).2
    obtain ⟨hp, hd, hv, hm, _⟩ := F.f.edge i hi hf
    by_cases he : F.f.parent i = j
    · exact he ▸ hd
    exact (ih _ hd hp (Need.follow h hi hn hv hm) he).trans hd

theorem comparable (hi : i ∈ F.A) (h : F.needs i j) (k : F.needs i q) :
    F.needs j q ∨ F.needs q j := by
  have hd := need_iff_dom F.G F.L F.P F.d F.A
  rcases Dominator.comparable (F.e.peak.ready.reach hi) ((hd i j).mp h)
      ((hd i q).mp k) with h' | h'
  · exact Or.inl ((hd j q).mpr h')
  exact Or.inr ((hd q j).mpr h')

theorem earlier (hi : i ∈ F.A) (h : F.needs i j) (k : F.needs i q)
    (hr : F.f.rank q ≤ F.f.rank j) : F.needs j q := by
  rcases F.comparable hi h k with h' | h'
  · exact h'
  by_cases he : q = j
  · subst q
    exact F.needs_self j
  exact ((F.need_rank (F.needed_in k hi) h' he).not_ge hr).elim

noncomputable def strict (i : C) := (F.A.erase i).filter (F.needs i)

noncomputable def par (i : C) :=
  if h : (F.strict i).Nonempty then
    Classical.choose (exists_max_image (F.strict i) F.f.rank h) else i

theorem par_spec (i : C) : F.par i = i ∨
    (F.par i ∈ F.strict i ∧ ∀ j ∈ F.strict i, F.f.rank j ≤ F.f.rank (F.par i)) := by
  unfold par
  split
  · right
    exact Classical.choose_spec (exists_max_image _ _ ‹(F.strict i).Nonempty›)
  exact Or.inl rfl

theorem par_needed (i : C) : F.needs i (F.par i) := by
  rcases F.par_spec i with he | ⟨hm, _⟩
  · rw [he]
    exact F.needs_self i
  exact (mem_filter.mp hm).2

theorem par_in (hi : i ∈ F.A) : F.par i ∈ F.A := F.needed_in (F.par_needed i) hi

theorem step_need (hi : i ∈ F.A) (h : F.needs i j) (hn : i ≠ j) :
    F.par i ≠ i ∧ F.needs (F.par i) j := by
  have hj : j ∈ F.strict i := mem_filter.mpr
    ⟨mem_erase.mpr ⟨hn.symm, F.needed_in h hi⟩, h⟩
  have hh : (F.strict i).Nonempty := ⟨j, hj⟩
  have hp : F.par i ∈ F.strict i ∧ ∀ q ∈ F.strict i, F.f.rank q ≤ F.f.rank (F.par i) := by
    rw [par, dite_eq_left hh]
    exact Classical.choose_spec (exists_max_image _ _ hh)
  exact ⟨(mem_erase.mp (mem_filter.mp hp.1).1).1,
    F.earlier hi (F.par_needed i) h (hp.2 _ hj)⟩

theorem strict_drop (hi : i ∈ F.A) (hne : F.par i ≠ i) :
    F.f.rank (F.par i) < F.f.rank i := F.need_rank hi (F.par_needed i) hne.symm

theorem ancestors (hi : i ∈ F.A) : Above F.par i j ↔ F.needs i j := by
  constructor
  · rintro ⟨n, rfl⟩
    induction n generalizing i with
    | zero => exact F.needs_self i
    | succ n ih =>
      rw [Function.iterate_succ_apply]
      apply F.needs_trans (F.par_needed i)
      apply ih
      exact F.par_in hi
  induction i using (measure F.f.rank).wf.induction with
  | _ i ih =>
    intro h
    by_cases hn : i = j
    · rw [hn]
      exact Above.refl ..
    obtain ⟨hp, hh⟩ := F.step_need hi h hn
    exact (Above.step F.par i).trans (ih _ (F.strict_drop hi hp) (F.par_in hi) hh)

theorem genuine_parent (hi : i ∈ F.f.genuine) : F.par i = F.f.parent i := by
  obtain ⟨ha, hf, hn⟩ := mem_filter.mp hi
  obtain ⟨hp, hd, hv, hm, _⟩ := F.f.edge i ha hf
  have hne : i ≠ F.f.parent i := fun he => hd.ne (congrArg F.f.rank he.symm)
  obtain ⟨hk, h⟩ := F.step_need ha hn hne
  by_contra he
  have hr := F.need_rank (F.par_in ha) h he
  exact hr.asymm (F.need_rank hp (Need.follow (F.par_needed i) ha hk.symm hv hm) (fun hh => he hh.symm))

theorem root_of_short (hi : i ∈ F.R) : F.par i = i := by
  by_contra h
  exact (mem_sdiff.mp hi).2 (F.need_full (F.R_sub hi) (F.par_needed i) (fun hh => h hh.symm))

theorem root_exists (hi : i ∈ F.A) : ∃ t, F.par t = t ∧ F.needs i t := by
  induction i using (measure F.f.rank).wf.induction with
  | _ i ih =>
    by_cases he : F.par i = i
    · exact ⟨i, he, F.needs_self i⟩
    obtain ⟨t, ht, h⟩ := ih _ (F.strict_drop hi he) (F.par_in hi)
    exact ⟨t, ht, F.needs_trans (F.par_needed i) h⟩

noncomputable def source (i : C) :=
  if hi : i ∈ F.A then Classical.choose (F.root_exists hi) else i

theorem source_spec (hi : i ∈ F.A) : F.par (F.source i) = F.source i ∧ F.needs i (F.source i) := by
  rw [source, dite_eq_left hi]
  exact Classical.choose_spec (F.root_exists hi)

theorem source_eq (hi : i ∈ F.A) (ht : F.par t = t) (h : F.needs i t) : F.source i = t := by
  have hh := F.source_spec hi
  by_contra hn
  rcases F.comparable hi hh.2 h with h' | h'
  · exact (F.step_need (F.needed_in hh.2 hi) h' hn).1 hh.1
  exact (F.step_need (F.needed_in h hi) h' (fun hh => hn hh.symm)).1 ht

theorem source_up (hi : i ∈ F.A) (h : F.needs i j) : F.source i = F.source j :=
  F.source_eq hi (F.source_spec (F.needed_in h hi)).1
    (F.needs_trans h (F.source_spec (F.needed_in h hi)).2)

noncomputable def roots := F.A.filter fun t => F.par t = t

noncomputable def block (t : C) := F.A.filter fun i => F.source i = t

noncomputable def kids (t : C) := (F.block t).erase t

theorem root_mem (hi : i ∈ F.A) : F.source i ∈ F.roots :=
  mem_filter.mpr ⟨F.needed_in (F.source_spec hi).2 hi, (F.source_spec hi).1⟩

theorem in_block (ht : t ∈ F.roots) : t ∈ F.block t := by
  obtain ⟨ha, hp⟩ := mem_filter.mp ht
  exact mem_filter.mpr ⟨ha, F.source_eq ha hp (F.needs_self _)⟩

theorem block_sub (t : C) : F.block t ⊆ F.A := filter_subset ..

theorem block_up (hi : i ∈ F.block t) (h : F.needs i j) : j ∈ F.block t := by
  obtain ⟨ha, he⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨F.needed_in h ha, (F.source_up ha h).symm.trans he⟩

theorem in_kids (hi : i ∈ F.kids t) : i ∈ F.D ∧ F.par i ≠ i := by
  obtain ⟨hn, hb⟩ := mem_erase.mp hi
  obtain ⟨ha, he⟩ := mem_filter.mp hb
  have h := (F.source_spec ha).2
  rw [he] at h
  exact ⟨F.need_full ha h hn, (F.step_need ha h hn).1⟩

theorem move_up {v : V} (hi : i ∈ F.A) (hn : F.par i ≠ i) (hv : v ∈ F.P i)
    (hj : j ∈ F.moves i v) : F.needs j (F.par i) :=
  Need.follow (F.par_needed i) hi hn.symm hv (mem_filter.mp hj).2

theorem move_block {v : V} (hi : i ∈ F.kids t) (hv : v ∈ F.P i) (hj : j ∈ F.moves i v) :
    j ∈ F.block t := by
  have hja := (mem_erase.mp (mem_filter.mp hj).1).2
  have h := F.move_up (F.D_sub (F.in_kids hi).1) (F.in_kids hi).2 hv hj
  have hp := F.block_up (mem_erase.mp hi).2 (F.par_needed i)
  exact mem_filter.mpr ⟨hja, (F.source_up hja h).trans (mem_filter.mp hp).2⟩

theorem sum_blocks {α : Type} [AddCommMonoid α] (g : C → α) :
    (∑ t ∈ F.roots, ∑ i ∈ F.block t, g i) = ∑ i ∈ F.A, g i :=
  sum_fiberwise_of_maps_to (fun _ hi => F.root_mem hi) g

end KPW2003.Frame
