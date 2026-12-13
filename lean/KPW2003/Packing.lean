module

public import KPW2003.Capacity

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003

variable {V C : Type} [DecidableEq V] [DecidableEq C]
  {G : SimpleGraph V} {L : V → C → Prop} {S U : Finset V} {K A : Finset C}
  {P Q : C → Finset V} {lo d : ℕ} {i j : C} {x y z : V}

def Stable (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

def Fits (G : SimpleGraph V) (L : V → C → Prop) (P : C → Finset V) (x : V) (i : C) : Prop :=
  L x i ∧ ∀ v ∈ P i, ¬ G.Adj x v

-- Both a fixed lower quota and an upper quota are useful for the balanced case.
structure Pack (G : SimpleGraph V) (L : V → C → Prop) (S : Finset V)
    (K : Finset C) (P : C → Finset V) (lo d : ℕ) : Prop where
  sub : ∀ i ∈ K, P i ⊆ S
  covers : ∀ x ∈ S, ∃ i ∈ K, x ∈ P i
  sep : ∀ i ∈ K, ∀ j ∈ K, ∀ x ∈ P i, x ∈ P j → i = j
  stable : ∀ i ∈ K, Stable G (P i)
  listed : ∀ i ∈ K, ∀ x ∈ P i, L x i
  size : ∀ i ∈ K, lo ≤ (P i).card ∧ (P i).card ≤ d

theorem Stable.insert (h : Stable G S) (hx : ∀ y ∈ S, ¬ G.Adj x y) :
    Stable G (insert x S) := by
  intro a ha b hb hab
  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
  · exact hab.ne rfl
  · exact hx _ hb' hab
  · exact hx _ ha' hab.symm
  exact h _ ha' _ hb' hab

omit [DecidableEq C] in
theorem Pack.mass (h : Pack G L S K P lo d) (ha : A ⊆ K) :
    (A.biUnion P).card = ∑ i ∈ A, (P i).card := by
  apply card_biUnion
  intro i hi j hj hn
  exact disjoint_left.mpr fun x hx hy => hn (h.sep i (ha hi) j (ha hj) x hx hy)

omit [DecidableEq C] in
theorem Pack.total (h : Pack G L S K P lo d) : ∑ i ∈ K, (P i).card = S.card := by
  have he : K.biUnion P = S :=
    Subset.antisymm (biUnion_subset.mpr h.sub) (fun x hx => mem_biUnion.mpr (h.covers x hx))
  exact (h.mass (Subset.rfl : K ⊆ K)).symm.trans (congrArg card he)

omit [DecidableEq V] [DecidableEq C] in
theorem Pack.changeBounds (h : Pack G L S K P lo d) {l b : ℕ}
    (h' : ∀ i ∈ K, l ≤ (P i).card ∧ (P i).card ≤ b) : Pack G L S K P l b :=
  ⟨h.sub, h.covers, h.sep, h.stable, h.listed, h'⟩

omit [DecidableEq V] in
theorem Pack.toFunction [Fintype V] (h : Pack G L univ K P lo d) :
    ∃ f : V → C, (∀ v, L v (f v)) ∧ (∀ u v, G.Adj u v → f u ≠ f v) ∧
      (∀ i ∈ K, (univ.filter fun v => f v = i) = P i) ∧
      ∀ i, (univ.filter fun v => f v = i).card ≤ d := by
  choose f hf using fun v => h.covers v (mem_univ v)
  have he : ∀ i ∈ K, (univ.filter fun v => f v = i) = P i := by
    intro i hi
    ext v
    rw [mem_filter, and_iff_right (mem_univ v)]
    exact ⟨fun hv => hv ▸ (hf v).2,
      fun hv => h.sep _ (hf v).1 _ hi v (hf v).2 hv⟩
  refine ⟨f, fun v => h.listed _ (hf v).1 v (hf v).2, ?_, he, ?_⟩
  · intro u v huv huv'
    exact h.stable _ (hf v).1 u (huv' ▸ (hf u).2) v (hf v).2 huv
  intro i
  by_cases hi : i ∈ K
  · rw [he i hi]
    exact (h.size i hi).2
  have hz : (univ.filter fun v => f v = i) = ∅ :=
    filter_eq_empty_iff.mpr fun v _ e => hi (e ▸ (hf v).1)
  rw [hz, card_empty]
  exact Nat.zero_le _

structure Hole (G : SimpleGraph V) (L : V → C → Prop) (S : Finset V)
    (K : Finset C) (P : C → Finset V) (lo d : ℕ) (x : V) : Prop where
  mem : x ∈ S
  pack : Pack G L (S.erase x) K P lo d

omit [DecidableEq C] in
theorem Hole.out (h : Hole G L S K P lo d x) (hi : i ∈ K) : x ∉ P i :=
  fun hx => (mem_erase.mp (h.pack.sub i hi hx)).1 rfl

set_option maxHeartbeats 1800000 in
theorem Hole.fill (h : Hole G L S K P lo d x) (hi : i ∈ K) (hs : (P i).card < d)
    (hf : Fits G L P x i) :
    Pack G L S K (Function.update P i (insert x (P i))) lo d := by
  have a := h.pack
  have hx := h.mem
  have ho := h.out hi
  have hb : ∀ j ∈ K, ∀ v ∈ P j, v ≠ x ∧ v ∈ S :=
    fun _ hj _ hv => mem_erase.mp (a.sub _ hj hv)
  have hc := a.covers
  have he := a.sep
  constructor
  · intro j hj v hv
    by_cases hji : j = i
    · subst j
      rw [Function.update_self] at hv
      exact (mem_insert.mp hv).elim (fun e => e.symm ▸ hx) (fun k => (hb _ hi _ k).2)
    rw [Function.update_of_ne hji] at hv
    exact (hb _ hj _ hv).2
  · intro v hv
    by_cases hvx : v = x
    · exact ⟨i, hi, by rw [Function.update_self, hvx]; exact mem_insert_self ..⟩
    obtain ⟨j, hj, hvj⟩ := hc v (mem_erase.mpr ⟨hvx, hv⟩)
    refine ⟨j, hj, ?_⟩
    by_cases hji : j = i
    · subst j
      rw [Function.update_self]
      exact mem_insert_of_mem hvj
    rw [Function.update_of_ne hji]
    exact hvj
  · intro j hj k hk v hv hv'
    have old : ∀ a ∈ K, v ∈ Function.update P i (insert x (P i)) a →
        (v = x ∧ a = i) ∨ v ∈ P a := by
      intro a _ ha
      by_cases e : a = i
      · subst a
        rw [Function.update_self, mem_insert] at ha
        exact ha.imp_left fun q => ⟨q, rfl⟩
      rw [Function.update_of_ne e] at ha
      exact Or.inr ha
    rcases old j hj hv with ⟨ev, ej⟩ | hvj <;>
      rcases old k hk hv' with ⟨ev', ek⟩ | hvk
    · exact ej.trans ek.symm
    · exact ((hb k hk v hvk).1 ev).elim
    · exact ((hb j hj v hvj).1 ev').elim
    exact he j hj k hk v hvj hvk
  · intro j hj
    by_cases e : j = i
    · subst j
      rw [Function.update_self]
      exact (a.stable i hi).insert hf.2
    rw [Function.update_of_ne e]
    exact a.stable j hj
  · intro j hj v hv
    by_cases e : j = i
    · subst j
      rw [Function.update_self] at hv
      rcases mem_insert.mp hv with rfl | hv
      · exact hf.1
      exact a.listed i hi v hv
    rw [Function.update_of_ne e] at hv
    exact a.listed j hj v hv
  intro j hj
  by_cases e : j = i
  · subst j
    rw [Function.update_self, card_insert_of_notMem ho]
    have := a.size i hi
    omega
  rw [Function.update_of_ne e]
  exact a.size j hj

def replaceAt (P : C → Finset V) (i : C) (x z : V) : C → Finset V :=
  Function.update P i (insert x ((P i).erase z))

theorem replaced : replaceAt P i x z i = insert x ((P i).erase z) :=
  Function.update_self ..

theorem unchanged (h : j ≠ i) : replaceAt P i x z j = P j :=
  Function.update_of_ne h _ _

set_option maxHeartbeats 1800000 in
theorem Hole.swap (h : Hole G L S K P lo d x) (hi : i ∈ K) (hz : z ∈ P i)
    (hl : L x i) (hs : ∀ v ∈ P i, G.Adj x v → v = z) :
    Hole G L S K (replaceAt P i x z) lo d z ∧
      (replaceAt P i x z i).card = (P i).card := by
  have a := h.pack
  have hb : ∀ j ∈ K, ∀ v ∈ P j, v ≠ x ∧ v ∈ S :=
    fun _ hj _ hv => mem_erase.mp (a.sub _ hj hv)
  have hx := h.mem
  have he := a.sep
  have hz' := hb i hi z hz
  have hcard : (replaceAt P i x z i).card = (P i).card := by
    rw [replaced, card_insert_of_notMem (fun k => h.out hi (mem_erase.mp k).2)]
    exact card_erase_add_one hz
  have eq : ∀ j ∈ K, ∀ v, v ∈ replaceAt P i x z j ↔
      (v = x ∧ j = i) ∨ (v ≠ z ∧ v ∈ P j) := by
    intro j hj v
    by_cases e : j = i
    · subst j
      rw [replaced, mem_insert, mem_erase]
      simp
    rw [unchanged e]
    constructor
    · intro hv
      right
      refine ⟨?_, hv⟩
      intro hvz
      subst v
      exact e (he j hj i hi z hv hz)
    exact fun k => (k.resolve_left (fun h' => e h'.2)).2
  refine ⟨⟨hz'.2, ?_⟩, hcard⟩
  constructor
  · intro j hj v hv
    rw [eq j hj] at hv
    rcases hv with ⟨e, _⟩ | ⟨hn, hv⟩
    · subst v
      exact mem_erase.mpr ⟨hz'.1.symm, hx⟩
    exact mem_erase.mpr ⟨hn, (hb j hj v hv).2⟩
  · intro v hv
    obtain ⟨hn, hv⟩ := mem_erase.mp hv
    by_cases e : v = x
    · exact ⟨i, hi, (eq i hi v).mpr (.inl ⟨e, rfl⟩)⟩
    obtain ⟨j, hj, hvj⟩ := a.covers v (mem_erase.mpr ⟨e, hv⟩)
    exact ⟨j, hj, (eq j hj v).mpr (.inr ⟨hn, hvj⟩)⟩
  · intro j hj k hk v hv hv'
    rw [eq j hj] at hv
    rw [eq k hk] at hv'
    rcases hv with ⟨ev, ej⟩ | ⟨_, hvj⟩ <;>
      rcases hv' with ⟨ev', ek⟩ | ⟨_, hvk⟩
    · exact ej.trans ek.symm
    · exact ((hb k hk v hvk).1 ev).elim
    · exact ((hb j hj v hvj).1 ev').elim
    exact he j hj k hk v hvj hvk
  · intro j hj
    by_cases e : j = i
    · subst j
      rw [replaced]
      have hstable : Stable G ((P i).erase z) :=
        fun _ hv _ hw => a.stable i hi _ (mem_erase.mp hv).2 _ (mem_erase.mp hw).2
      exact hstable.insert fun v hv h' => (mem_erase.mp hv).1 (hs v (mem_erase.mp hv).2 h')
    rw [unchanged e]
    exact a.stable j hj
  · intro j hj v hv
    rcases (eq j hj v).mp hv with ⟨rfl, rfl⟩ | ⟨_, hv⟩
    · exact hl
    exact a.listed j hj v hv
  intro j hj
  by_cases e : j = i
  · subst j
    rw [hcard]
    exact a.size i hi
  rw [unchanged e]
  exact a.size j hj

end KPW2003
