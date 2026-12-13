module

public import KPW2003.Packing

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003

variable {V C : Type}
  {G : SimpleGraph V} {L : V → C → Prop} {S U J : Finset V} {K A T : Finset C}
  {P : C → Finset V} {lo d : ℕ} {x y : V} {i : C}

theorem sum_upper {α : Type} {s : Finset α} {f : α → ℕ} {k : ℕ}
    (h : ∀ x ∈ s, f x ≤ k) : ∑ x ∈ s, f x ≤ s.card * k :=
  s.sum_le_card_nsmul f k h

theorem sum_lower {α : Type} {s : Finset α} {f : α → ℕ} {k : ℕ}
    (h : ∀ x ∈ s, k ≤ f x) : s.card * k ≤ ∑ x ∈ s, f x :=
  s.card_nsmul_le_sum f k h

noncomputable def neighbors (G : SimpleGraph V) (S : Finset V) (v : V) :=
  S.filter (G.Adj v)

noncomputable def deg (G : SimpleGraph V) (S : Finset V) (v : V) :=
  (neighbors G S v).card

theorem mem_neighbors : y ∈ neighbors G S x ↔ y ∈ S ∧ G.Adj x y :=
  mem_filter

theorem deg_pos : 0 < deg G S x ↔ ∃ y ∈ S, G.Adj x y :=
  card_pos.trans filter_nonempty_iff

theorem deg_one : deg G S x = 1 ↔ ∃ z ∈ S, G.Adj x z ∧ ∀ v ∈ S, G.Adj x v → v = z := by
  rw [deg, card_eq_one_iff_existsUnique]
  constructor
  · rintro ⟨v, hv, h⟩
    exact ⟨v, (mem_neighbors.mp hv).1, (mem_neighbors.mp hv).2,
      fun _ hw he => h _ (mem_neighbors.mpr ⟨hw, he⟩)⟩
  rintro ⟨v, hv, he, hu⟩
  exact ⟨v, mem_neighbors.mpr ⟨hv, he⟩,
    fun _ h => hu _ (mem_neighbors.mp h).1 (mem_neighbors.mp h).2⟩

theorem deg_mono (G : SimpleGraph V) (h : U ⊆ S) (v : V) : deg G U v ≤ deg G S v :=
  card_le_card (filter_subset_filter _ h)

theorem deg_univ [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    deg G univ v = G.degree v := by
  have he : neighbors G univ v = G.neighborFinset v := by
    ext w
    rw [mem_neighbors, G.mem_neighborFinset, and_iff_right (mem_univ _)]
  rw [deg, he, G.card_neighborFinset_eq_degree]

theorem deg_as_sum (G : SimpleGraph V) (S : Finset V) (v : V) :
    deg G S v = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
  rw [deg, neighbors, ← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one]

theorem deg_symm (G : SimpleGraph V) (U : Finset V) (v : V) :
    deg G U v = ∑ y ∈ U, if G.Adj y v then 1 else 0 := by
  rw [deg_as_sum]
  exact sum_congr rfl fun y _ => by simp only [G.adj_comm v y]

variable [DecidableEq V]

def outside (S : Finset V) (P : C → Finset V) (A : Finset C) := S \ A.biUnion P

theorem outside_sub (S : Finset V) (P : C → Finset V) (A : Finset C) :
    outside S P A ⊆ S := sdiff_subset

theorem Pack.degree_bound (h : Pack G L U K P lo d) (hu : U ⊆ S)
    (hA : A ⊆ K) (hT : T ⊆ A) (v : V) :
    deg G (outside S P A) v + (∑ i ∈ T, deg G (P i) v) ≤ deg G S v := by
  have hdis : (↑T : Set C).PairwiseDisjoint (fun i => neighbors G (P i) v) := by
    intro i hi j hj hn
    apply disjoint_left.mpr
    intro z hz hz'
    exact hn (h.sep _ (hA (hT hi)) _ (hA (hT hj)) z
      (mem_neighbors.mp hz).1 (mem_neighbors.mp hz').1)
  let D := T.biUnion fun i => neighbors G (P i) v
  have hsub : D ⊆ A.biUnion P := by
    intro w hw
    obtain ⟨i, hi, hw⟩ := mem_biUnion.mp hw
    exact mem_biUnion.mpr ⟨i, hT hi, (mem_neighbors.mp hw).1⟩
  have hds : Disjoint (neighbors G (outside S P A) v) D :=
    disjoint_left.mpr fun _ hw hz => (mem_sdiff.mp (mem_neighbors.mp hw).1).2 (hsub hz)
  have hb : neighbors G (outside S P A) v ∪ D ⊆ neighbors G S v := by
    intro w hw
    rcases mem_union.mp hw with hw | hw
    · exact mem_neighbors.mpr ⟨outside_sub _ _ _ (mem_neighbors.mp hw).1,
        (mem_neighbors.mp hw).2⟩
    obtain ⟨i, hi, hw⟩ := mem_biUnion.mp hw
    exact mem_neighbors.mpr ⟨hu (h.sub i (hA (hT hi)) (mem_neighbors.mp hw).1),
      (mem_neighbors.mp hw).2⟩
  have hc := card_le_card hb
  rw [card_union_of_disjoint hds, show D.card = _ from card_biUnion hdis] at hc
  exact hc

theorem independent_cover (G : SimpleGraph V) (U : Finset V) :
    ∃ J ⊆ U, Stable G J ∧ U.card ≤ ∑ y ∈ J, (1 + deg G U y) := by
  let F := U.powerset.filter (Stable G)
  have h0 : (∅ : Finset V) ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _), by simp [Stable]⟩
  obtain ⟨J, hj, hmax⟩ := exists_max_image F card ⟨_, h0⟩
  obtain ⟨hju, hs⟩ := mem_filter.mp hj
  have hsub := mem_powerset.mp hju
  refine ⟨J, hsub, hs, ?_⟩
  have cover : U ⊆ J.biUnion (fun v => insert v (neighbors G U v)) := by
    intro v hv
    by_cases hjv : v ∈ J
    · exact mem_biUnion.mpr ⟨v, hjv, mem_insert_self ..⟩
    by_contra hn
    have hnew : insert v J ∈ F := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv hsub), hs.insert ?_⟩
      intro w hw e
      exact hn (mem_biUnion.mpr ⟨w, hw, mem_insert_of_mem (mem_neighbors.mpr ⟨hv, e.symm⟩)⟩)
    have hc := hmax _ hnew
    rw [card_insert_of_notMem hjv] at hc
    omega
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  exact sum_le_sum fun y _ => (card_insert_le y (neighbors G U y)).trans_eq (Nat.add_comm ..)

-- Count the terminal classes in which each member of J has exactly one neighbor.
noncomputable def solos (G : SimpleGraph V) (P : C → Finset V) (T : Finset C) (v : V) :=
  T.filter fun i => deg G (P i) v = 1

theorem solo_lower [DecidableEq C] (h : Pack G L (S.erase x) K P lo d)
    (hA : A ⊆ K) (hT : T ⊆ A) (y : V)
    (meet : ∀ i ∈ A, 0 < deg G (P i) y) (bound : deg G S y < K.card) :
    T.card + 1 + deg G (outside S P A) y ≤
      (K \ A).card + (solos G P T y).card := by
  let Z := T \ solos G P T y
  have hZ : Z ⊆ A := sdiff_subset.trans hT
  have hs : ∀ i ∈ A, 1 + (if i ∈ Z then 1 else 0) ≤ deg G (P i) y := by
    intro i hi
    have hm := meet i hi
    split
    next he =>
      have hh := mem_sdiff.mp he
      have hn : deg G (P i) y ≠ 1 := fun e => hh.2 (mem_filter.mpr ⟨hh.1, e⟩)
      omega
    next => omega
  have hc := sum_le_sum hs
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_of_subset hZ,
    sum_const, sum_const, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, mul_one, mul_one] at hc
  have hd := h.degree_bound (erase_subset x S) hA (Subset.rfl : A ⊆ A) y
  have he : Z.card + (solos G P T y).card = T.card :=
    card_sdiff_add_card_eq_card (filter_subset ..)
  have := card_sdiff_add_card_eq_card hA
  omega

theorem solo_upper (h : Pack G L U K P lo d) (hi : i ∈ K)
    (uniq : ∀ y ∈ J, ∀ z ∈ J, ∀ v ∈ P i, G.Adj y v → deg G (P i) y = 1 →
      G.Adj z v → deg G (P i) z = 1 → y = z) :
    (J.filter fun y => deg G (P i) y = 1).card ≤ d := by
  let D := J.filter fun y => deg G (P i) y = 1
  have cover : D ⊆ (P i).biUnion (fun v => D.filter fun y => G.Adj y v) := by
    intro y hy
    obtain ⟨v, hv, he, _⟩ := deg_one.mp (mem_filter.mp hy).2
    exact mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨hy, he⟩⟩
  apply (card_le_card cover).trans
  apply card_biUnion_le.trans
  refine (sum_upper (k := 1) ?_).trans (by rw [mul_one]; exact (h.size i hi).2)
  intro v hv
  apply card_le_one.mpr
  intro y hy z hz
  obtain ⟨hy, ey⟩ := mem_filter.mp hy
  obtain ⟨hz, ez⟩ := mem_filter.mp hz
  exact uniq y (mem_filter.mp hy).1 z (mem_filter.mp hz).1 v hv ey (mem_filter.mp hy).2
    ez (mem_filter.mp hz).2

end KPW2003
