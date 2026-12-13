module

public import KPW2003.Routes

@[expose] public section

open Finset Relation

namespace KPW2003

variable {V C : Type} [DecidableEq C] {G : SimpleGraph V} {L : V → C → Prop}
  {P : C → Finset V} {A B : Finset C} {d : ℕ} {i j : C}

-- A common terminal is represented by none. The usable edges between
-- colors are precisely the witnessed moves within the accessible family.
def Arc (G : SimpleGraph V) (L : V → C → Prop) (P : C → Finset V)
    (d : ℕ) (A : Finset C) : Option C → Option C → Prop
  | none, _ => False
  | some a, none => a ∈ A ∧ (P a).card < d
  | some a, some b => a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ ∃ v ∈ P a, Fits G L P v b

theorem Ready.walk (h : Ready G L P d B) (R : Option C → Option C → Prop)
    (shortEdge : ∀ a ∈ B, (P a).card < d → R (some a) none)
    (moveEdge : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → ∀ v ∈ P a, Fits G L P v b → R (some a) (some b)) :
    ∀ a ∈ B, ReflTransGen R (some a) none := by
  induction h with
  | nil => simp
  | @add T w _ hn hs ih =>
    have old : ∀ a ∈ T, ReflTransGen R (some a) none :=
      ih (fun a ha => shortEdge a (mem_insert_of_mem ha))
        (fun a ha b hb => moveEdge a (mem_insert_of_mem ha) b (mem_insert_of_mem hb))
    intro a ha
    rcases mem_insert.mp ha with he | ha
    · subst a
      rcases hs with hshort | ⟨b, hb, v, hv, hf⟩
      · exact ReflTransGen.single (shortEdge _ (mem_insert_self ..) hshort)
      have hne : w ≠ b := fun e => hn (e.symm ▸ hb)
      exact (old b hb).head (moveEdge w (mem_insert_self ..) b (mem_insert_of_mem hb)
        hne v hv hf)
    exact old a ha

theorem Ready.reach (h : Ready G L P d A) (hi : i ∈ A) :
    ReflTransGen (Arc G L P d A) (some i) none :=
  h.walk (Arc G L P d A) (fun _ ha hs => ⟨ha, hs⟩)
    (fun _ ha _ hb hn v hv hf => ⟨ha, hb, hn, v, hv, hf⟩) i hi

-- A certificate of accessibility avoiding j is equivalent to a walk
-- avoiding j. In the backwards direction, close all moves in A minus j.
theorem need_iff_dom (G : SimpleGraph V) (L : V → C → Prop) (P : C → Finset V)
    (d : ℕ) (A : Finset C) (i j : C) :
    Need G L P d A i j ↔ Dominator.Dom (Arc G L P d A) none (some i) (some j) := by
  let R := fun u v => Arc G L P d A u v ∧ u ≠ some j
  constructor
  · rintro need ⟨_, path⟩
    obtain ⟨B, hb, hr, closed, _⟩ := Ready.largest G L P d (A.erase j)
    have hpath : ∀ a, ReflTransGen R a none → ∀ w, a = some w → w ∈ B := by
      intro a ha
      induction ha using ReflTransGen.head_induction_on with
      | refl =>
        intro w hw
        cases hw
      | @head a b e _ ih =>
        intro w hw
        subst a
        have hne : w ≠ j := fun h => e.2 (congrArg some h)
        cases b with
        | none =>
          obtain ⟨ha, hs⟩ : w ∈ A ∧ (P w).card < d := e.1
          exact closed w (mem_erase.mpr ⟨hne, ha⟩) (Or.inl hs)
        | some b =>
          obtain ⟨ha, _, _, v, hv, hf⟩ : w ∈ A ∧ b ∈ A ∧ w ≠ b ∧
              ∃ v ∈ P w, Fits G L P v b := e.1
          exact closed w (mem_erase.mpr ⟨hne, ha⟩) (Or.inr ⟨b, ih b rfl, v, hv, hf⟩)
    exact notMem_erase j A (hb (need B (hb.trans (erase_subset ..)) hr (hpath _ path i rfl)))
  intro h B hb hr hiB
  by_contra hn
  have ne : ∀ a ∈ B, some a ≠ some j :=
    fun _ ha e => hn (Option.some.inj e ▸ ha)
  exact h ⟨by simp, hr.walk R (fun a ha hs => ⟨⟨hb ha, hs⟩, ne a ha⟩)
    (fun a ha _ hb' hn' v hv hf => ⟨⟨hb ha, hb hb', hn', v, hv, hf⟩, ne a ha⟩) i hiB⟩

end KPW2003
