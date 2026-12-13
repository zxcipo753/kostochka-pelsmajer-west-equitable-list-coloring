module

public import KPW2003.Rooted

@[expose] public section

open scoped Classical
open Finset Relation

namespace KPW2003.Dominator

variable {V : Type} {E : V → V → Prop} {r x y z : V}

-- The relation includes the trivial dominator x of x.
def Dom (E : V → V → Prop) (r x y : V) : Prop :=
  ¬ (r ≠ y ∧ ReflTransGen (fun u v => E u v ∧ u ≠ y) x r)

theorem self (E : V → V → Prop) (r x : V) : Dom E r x x := by
  rintro ⟨hr, h⟩
  rcases h.cases_head with he | ⟨_, he, _⟩
  · exact hr he.symm
  exact he.2 rfl

theorem root (E : V → V → Prop) (r x : V) : Dom E r x r :=
  fun h => h.1 rfl

theorem atRoot (h : Dom E r r y) : r = y := by
  by_contra hn
  exact h ⟨hn, .refl⟩

theorem along (h : Dom E r x z) (hne : x ≠ z) (e : E x y) : Dom E r y z :=
  fun k => h ⟨k.1, k.2.head ⟨e, hne⟩⟩

theorem Dom.trans (h : Dom E r x y) (k : Dom E r y z) : Dom E r x z := by
  rintro ⟨hr, path⟩
  induction path using ReflTransGen.head_induction_on with
  | refl =>
    have he := atRoot h
    subst y
    exact hr (atRoot k)
  | @head a b e path ih =>
    by_cases he : a = y
    · subst a
      exact k ⟨hr, path.head e⟩
    exact ih (along h he e.1)

theorem comparable (path : ReflTransGen E x r) (h : Dom E r x y) (k : Dom E r x z) :
    Dom E r y z ∨ Dom E r z y := by
  induction path using ReflTransGen.head_induction_on with
  | refl => rw [← atRoot h]; exact Or.inl k
  | @head a b e _ ih =>
    by_cases hy : a = y
    · subst a
      exact Or.inl k
    by_cases hz : a = z
    · subst a
      exact Or.inr h
    exact ih (along h hy e) (along k hz e)

theorem antisymm (path : ReflTransGen E x r) (h : Dom E r x y) (k : Dom E r y x) :
    x = y := by
  by_contra hn
  have aux : ∀ a, ReflTransGen E a r → Dom E r a x → Dom E r a y → False := by
    intro a ha
    induction ha using ReflTransGen.head_induction_on with
    | refl => exact fun hx hy => hn ((atRoot hx).symm.trans (atRoot hy))
    | @head a b e _ ih =>
      intro hx hy
      by_cases he : a = x
      · have hb := along hy (fun ha => hn (he.symm.trans ha)) e
        exact ih (hb.trans k) hb
      have hb := along hx he e
      exact ih hb (hb.trans h)
  exact aux x path (self E r x) h

def Immediate (E : V → V → Prop) (r x y : V) : Prop :=
  x ≠ y ∧ Dom E r x y ∧ ∀ z, x ≠ z → Dom E r x z → Dom E r y z

-- An actual arc to a strict dominator is necessarily an immediate parent arc.
theorem genuine (e : E x y) (hne : x ≠ y) (h : Dom E r x y) : Immediate E r x y :=
  ⟨hne, h, fun _ hne' k => along k hne' e⟩

theorem unique (reach : ∀ a, ReflTransGen E a r)
    (h : Immediate E r x y) (k : Immediate E r x z) : y = z :=
  antisymm (reach y) (h.2.2 z k.1 k.2.1) (k.2.2 y h.1 h.2.1)

variable [Fintype V]

noncomputable def chain (E : V → V → Prop) (r x : V) : Finset V :=
  univ.filter (Dom E r x)

theorem mem_chain : y ∈ chain E r x ↔ Dom E r x y := by simp [chain]

theorem shorter (reach : ∀ a, ReflTransGen E a r) (hne : x ≠ y) (h : Dom E r x y) :
    (chain E r y).card < (chain E r x).card := by
  apply card_lt_card
  refine ⟨fun _ hz => mem_chain.mpr (h.trans (mem_chain.mp hz)), ?_⟩
  intro hs
  exact hne (antisymm (reach x) h (mem_chain.mp (hs (mem_chain.mpr (self E r x)))))

theorem parent_exists (reach : ∀ a, ReflTransGen E a r) (hx : x ≠ r) :
    ∃ y, Immediate E r x y := by
  have hr : r ∈ (chain E r x).erase x :=
    mem_erase.mpr ⟨hx.symm, mem_chain.mpr (root E r x)⟩
  obtain ⟨y, hy, hmax⟩ := exists_max_image ((chain E r x).erase x) (fun t => (chain E r t).card) ⟨r, hr⟩
  obtain ⟨hyx, hy⟩ := mem_erase.mp hy
  have hd := mem_chain.mp hy
  refine ⟨y, hyx.symm, hd, ?_⟩
  intro z hxz hz
  rcases comparable (reach x) hd hz with h | h
  · exact h
  by_cases he : z = y
  · subst z
    exact self E r y
  exact ((shorter reach he h).not_ge (hmax z
    (mem_erase.mpr ⟨hxz.symm, mem_chain.mpr hz⟩))).elim

theorem ancestors (reach : ∀ a, ReflTransGen E a r) {p : V → V}
    (fixed : p r = r) (par : ∀ a, a ≠ r → Immediate E r a (p a)) (x y : V) :
    Above p x y ↔ Dom E r x y := by
  constructor
  · rintro ⟨n, rfl⟩
    induction n generalizing x with
    | zero => exact self E r x
    | succ n ih =>
      have hd : Dom E r x (p x) := by
        by_cases hx : x = r
        · rw [hx, fixed]
          exact self E r r
        exact (par x hx).2.1
      exact hd.trans (ih (p x))
  · induction x using (measure fun a => (chain E r a).card).wf.induction with
    | _ x ih =>
      intro hd
      by_cases he : x = y
      · rw [he]
        exact Above.refl p y
      have hx : x ≠ r := by
        intro hx
        subst x
        exact he (atRoot hd)
      have hp := par x hx
      exact (Above.step p x).trans (ih (p x) (shorter reach hp.1 hp.2.1) (hp.2.2 y he hd))

theorem build : SpecGate.dominator_forest_theorem := by
  intro W _ E r _sink reach
  have h : ∀ x, ∃ y, (x = r → y = r) ∧ (x ≠ r → Immediate E r x y) := by
    intro x
    by_cases hx : x = r
    · exact ⟨r, fun _ => rfl, fun k => (k hx).elim⟩
    obtain ⟨y, hy⟩ := parent_exists reach hx
    exact ⟨y, fun e => (hx e).elim, fun _ => hy⟩
  choose p hp using h
  have fixp := (hp r).1 rfl
  have par := fun x => (hp x).2
  have ha := ancestors reach fixp par
  refine ⟨p, ⟨fixp, fun x => (ha x r).mpr (root E r x), fun x y _ => ha x y⟩, ?_⟩
  rintro q ⟨hq, hqr, hqd⟩
  have tree : Rooted q r := ⟨hq, hqr⟩
  funext x
  by_cases hx : x = r
  · rw [hx, hq, fixp]
  have hn := (tree.parent_ne hx).symm
  apply unique reach _ (par x hx)
  refine ⟨hn, (hqd x (q x) hn).mp (Above.step q x), ?_⟩
  intro z hz hd
  by_cases he : q x = z
  · rw [he]
    exact self E r z
  have hu : Above q x z := (hqd x z hz).mpr hd
  exact (hqd (q x) z he).mp (hu.tail hz)

end KPW2003.Dominator
