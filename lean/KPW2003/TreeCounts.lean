module

public import KPW2003.Rooted

@[expose] public section

open scoped Classical
open Finset

namespace KPW2003.Tree

variable {V : Type} [Fintype V] [DecidableEq V] {p : V → V} {r a b x : V} {m : ℕ}

def full (r : V) : Finset V := univ.erase r

noncomputable def desc (r : V) (p : V → V) (y : V) : Finset V :=
  (full r).filter fun z => z ≠ y ∧ Above p z y

theorem mem_full : x ∈ full r ↔ x ≠ r := by simp [full]

theorem mem_desc : x ∈ desc r p a ↔ x ≠ r ∧ x ≠ a ∧ Above p x a := by
  rw [desc, mem_filter, mem_full]

theorem desc_sub (r : V) (p : V → V) (a : V) : desc r p a ⊆ full r :=
  filter_subset _ _

theorem not_desc (r : V) (p : V → V) (x : V) : x ∉ desc r p x :=
  fun h => (mem_desc.mp h).2.1 rfl

theorem card_full (r : V) : (univ : Finset V).card = (full r).card + 1 :=
  (card_erase_add_one (mem_univ r)).symm

theorem desc_root (t : Rooted p r) : desc r p r = full r := by
  apply Subset.antisymm (desc_sub ..)
  exact fun x hx => mem_desc.mpr ⟨mem_full.mp hx, mem_full.mp hx, t.reaches x⟩

theorem child (t : Rooted p r) (hx : x ≠ r) : x ∈ desc r p (p x) :=
  mem_desc.mpr ⟨hx, (t.parent_ne hx).symm, Above.step p x⟩

theorem nested (t : Rooted p r) (hab : Above p a b) : desc r p a ⊆ desc r p b := by
  intro z hz
  obtain ⟨hr, hn, h⟩ := mem_desc.mp hz
  refine mem_desc.mpr ⟨hr, ?_, h.trans hab⟩
  rintro rfl
  exact hn (t.antisymm h hab)

theorem desc_lt (t : Rooted p r) (h : a ∈ desc r p b) :
    (desc r p a).card < (desc r p b).card :=
  card_lt_card ⟨nested t (mem_desc.mp h).2.2, fun k => not_desc r p a (k h)⟩

theorem parent_inside (t : Rooted p r) (h : a ∈ desc r p b) (hne : p a ≠ b) :
    p a ∈ desc r p b := by
  have hab := (mem_desc.mp h).2.2.tail (mem_desc.mp h).2.1
  have hn : p a ≠ r := by
    intro he
    have hr : Above p r b := he ▸ hab
    obtain ⟨n, hn⟩ := hr
    exact hne (he.trans ((Function.iterate_fixed t.fixed n).symm.trans hn))
  exact mem_desc.mpr ⟨hn, hne, hab⟩

def Splits (r : V) (p : V → V) (m : ℕ) (a : V) : Prop :=
  ∃ v, v ≠ r ∧ p v = a ∧ m ≤ (desc r p a).card + (desc r p v).card

def Mark (r : V) (p : V → V) (m : ℕ) (a : V) : Prop :=
  a = r ∨ Splits r p m a

noncomputable def front (r : V) (p : V → V) (m : ℕ) : Finset V :=
  (full r).filter fun v => Mark r p m (p v)

theorem mem_front : x ∈ front r p m ↔ x ≠ r ∧ Mark r p m (p x) := by
  rw [front, mem_filter, mem_full]

theorem front_sub (r : V) (p : V → V) (m : ℕ) : front r p m ⊆ full r :=
  filter_subset _ _

theorem parent_mark (t : Rooted p r) (h : Mark r p m x) : Mark r p m (p x) := by
  by_cases he : x = r
  · exact .inl (by rw [he, t.fixed])
  obtain ⟨v, hv, hvx, hm⟩ := h.resolve_left he
  have hd := desc_lt t (child t hv)
  rw [hvx] at hd
  have hx := desc_lt t (child t he)
  exact .inr ⟨x, he, rfl, by omega⟩

theorem mark_up (t : Rooted p r) (h : Mark r p m x) (hxa : Above p x a) :
    Mark r p m a := by
  obtain ⟨n, rfl⟩ := hxa
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact parent_mark t ih

theorem closed (t : Rooted p r) (h : x ∈ front r p m) (hxa : Above p x a)
    (ha : a ≠ r) : a ∈ front r p m := by
  by_cases he : x = a
  · exact he ▸ h
  exact mem_front.mpr ⟨ha, parent_mark t
    (mark_up t (mem_front.mp h).2 (hxa.tail he))⟩

theorem clear_below (t : Rooted p r) (hn : ¬ Mark r p m a) :
    Disjoint (desc r p a) (front r p m) := by
  apply disjoint_left.mpr
  intro y hy hf
  obtain ⟨_, hya, hu⟩ := mem_desc.mp hy
  exact hn (mark_up t (mem_front.mp hf).2 (hu.tail hya))

omit [Fintype V] in
theorem two_endpoints {M S : Finset V} (hinj : Set.InjOn p (↑M : Set V))
    (hd : Disjoint M (M.image p)) (hs : S ⊆ M) :
    (S ∪ S.image p).card = 2 * S.card := by
  have hdis : Disjoint S (S.image p) := hd.mono hs (image_subset_image hs)
  have hi : Set.InjOn p (↑S : Set V) :=
    fun _ ha _ hb hab => hinj (hs ha) (hs hb) hab
  rw [card_union_of_disjoint hdis, card_image_of_injOn hi, two_mul]

theorem matching_half {M : Finset V} (r : V) (hi : Set.InjOn p (↑M : Set V))
    (hd : Disjoint M (M.image p)) : 2 * M.card ≤ (full r).card + 1 := by
  rw [← two_endpoints hi hd (Subset.rfl : M ⊆ M), ← card_full r]
  exact card_le_card (subset_univ _)

-- At a deepest splitting parent q at most one child endpoint from the
-- prefix is strictly below q. All its matched parents avoid the subtree.
theorem front_match {M : Finset V} (hi : Set.InjOn p (↑M : Set V))
    (hd : Disjoint M (M.image p)) (t : Rooted p r) (q : V)
    (deep : ∀ z ∈ desc r p q, ¬ Splits r p m z) :
    2 * (front r p m ∩ M).card + (desc r p q).card ≤ (full r).card + 2 := by
  let S := front r p m ∩ M
  let D := desc r p q
  have hp : ∀ v ∈ S, p v ∉ D := by
    intro v hv h
    exact deep _ h ((mem_front.mp (mem_inter.mp hv).1).2.resolve_left (mem_desc.mp h).1)
  have hq : ∀ v ∈ S ∩ D, p v = q := by
    intro v hv
    obtain ⟨hs, hvd⟩ := mem_inter.mp hv
    by_contra he
    exact hp v hs (parent_inside t hvd he)
  have h1 : (S ∩ D).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact hi (mem_inter.mp (mem_inter.mp ha).1).2 (mem_inter.mp (mem_inter.mp hb).1).2
      ((hq _ ha).trans (hq _ hb).symm)
  have hh : S ∪ S.image p ⊆ (univ \ D) ∪ (S ∩ D) := by
    intro v hv
    by_cases he : v ∈ D
    · rcases mem_union.mp hv with h | h
      · exact mem_union_right _ (mem_inter.mpr ⟨h, he⟩)
      obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      exact (hp w hw he).elim
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ v, he⟩)
  have hu := (card_le_card hh).trans (card_union_le _ _)
  rw [two_endpoints hi hd (show S ⊆ M from inter_subset_right)] at hu
  have hc := card_sdiff_add_card_eq_card (subset_univ D)
  rw [card_full r] at hc
  change 2 * S.card + D.card ≤ _
  omega

theorem tail_match {M : Finset V} (hi : Set.InjOn p (↑M : Set V))
    (hd : Disjoint M (M.image p)) (t : Rooted p r) (v : V) :
    2 * (desc r p v ∩ M).card ≤ (desc r p v).card + 1 := by
  let S := desc r p v ∩ M
  have hs : S ∪ S.image p ⊆ insert v (desc r p v) := by
    intro w hw
    rcases mem_union.mp hw with h | h
    · exact mem_insert_of_mem (mem_inter.mp h).1
    obtain ⟨x, hx, rfl⟩ := mem_image.mp h
    by_cases he : p x = v
    · exact mem_insert.mpr (.inl he)
    exact mem_insert_of_mem (parent_inside t (mem_inter.mp hx).1 he)
  rw [← two_endpoints hi hd (show S ⊆ M from inter_subset_right)]
  exact (card_le_card hs).trans (card_insert_le _ _)

theorem split_bound {M : Finset V} (hM : M ⊆ full r) (hi : Set.InjOn p (↑M : Set V))
    (hd : Disjoint M (M.image p)) (t : Rooted p r) (hs : ∃ a, Splits r p m a) :
    2 * (front r p m).card + m ≤ 2 * ((full r).card - M.card) + (full r).card + 3 := by
  let P := univ.filter (Splits r p m)
  obtain ⟨a, ha⟩ := hs
  have hn : P.Nonempty := ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  obtain ⟨q, hq, hmax⟩ := exists_max_image P t.depth hn
  have deep : ∀ z ∈ desc r p q, ¬ Splits r p m z := by
    intro z hz h
    exact (t.depth_lt (mem_desc.mp hz).2.2 (mem_desc.mp hz).2.1).not_ge
      (hmax z (mem_filter.mpr ⟨mem_univ _, h⟩))
  obtain ⟨v, hv, hvq, hm⟩ := (mem_filter.mp hq).2
  have hvd := child t hv
  rw [hvq] at hvd
  have dis := clear_below t (show ¬ Mark r p m v from
    fun h => deep _ hvd (h.resolve_left hv))
  have hu : (desc r p v \ M) ∪ (front r p m \ M) ⊆ full r \ M := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact mem_sdiff.mpr ⟨desc_sub r p v (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
    exact mem_sdiff.mpr ⟨front_sub r p m (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have hbound := card_le_card hu
  rw [card_union_of_disjoint (dis.mono sdiff_subset sdiff_subset),
    card_sdiff_of_subset hM] at hbound
  have hf := front_match hi hd t q deep
  have ht := tail_match hi hd t v
  have h1 := card_sdiff_add_card_inter (front r p m) M
  have h2 := card_sdiff_add_card_inter (desc r p v) M
  omega

theorem front_bound {M : Finset V} (hM : M ⊆ full r) (hi : Set.InjOn p (↑M : Set V))
    (hd : Disjoint M (M.image p)) (t : Rooted p r) (hm : (full r).card + 1 ≤ m) :
    (front r p m).card ≤ (full r).card - M.card + 1 := by
  by_cases hs : ∃ a, Splits r p m a
  · have := split_bound hM hi hd t hs
    omega
  have hp : ∀ a ∈ front r p m, p a = r :=
    fun a ha => (mem_front.mp ha).2.resolve_right (fun h => hs ⟨p a, h⟩)
  have hone : (front r p m ∩ M).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact hi (mem_inter.mp ha).2 (mem_inter.mp hb).2
      ((hp a (mem_inter.mp ha).1).trans (hp b (mem_inter.mp hb).1).symm)
  have hu := card_le_card (show front r p m \ M ⊆ full r \ M from
    fun _ h => mem_sdiff.mpr ⟨front_sub r p m (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩)
  rw [card_sdiff_of_subset hM] at hu
  have := card_sdiff_add_card_inter (front r p m) M
  omega

end KPW2003.Tree
