module

public import KPW2003.MatchingBound

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003

-- Fixed data throughout the two counts. d is the capacity denoted by s
-- in the paper. U is the inaccessible vertex set including the hole.
structure Frame (V C : Type) [DecidableEq V] [DecidableEq C] where
  G : SimpleGraph V
  L : V → C → Prop
  S : Finset V
  K : Finset C
  A : Finset C
  H : Finset C
  P : C → Finset V
  x : V
  k : ℕ
  d : ℕ
  e : Critical G L S K k d A P x
  heavy : Heavy G L S K A P d x H
  f : Route G L P d A
  M : Finset C
  matchM : Forest.Matching f.parent f.genuine M
  twice : k - (K \ A).card + 1 ≤ 2 * H.card
  quota : k - (K \ A).card + 1 ≤ H.card + M.card

theorem of_frame (close : ∀ (V C : Type) [DecidableEq V] [DecidableEq C],
    Frame V C → False) : SpecGate.kpw_equitable_list_coloring := by
  apply main_of_critical
  intro V C _ _ G L S K k d A P x e
  obtain ⟨H, h⟩ := e.heavy_exists
  obtain ⟨f⟩ := e.peak.ready.routes x
  obtain ⟨tw, M, hm, hq⟩ := f.matching_bound e h
  exact close V C ⟨G, L, S, K, A, H, P, x, k, d, e, h, f, M, hm, tw, hq⟩

namespace Frame

variable {V C : Type} [DecidableEq V] [DecidableEq C] (F : Frame V C)
  {i j : C} {v y : V}

def U := outside F.S F.P F.A
def Y := side F.P F.x F.H
def b := (F.K \ F.A).card
def a := F.k - F.b
def m := F.H.card
noncomputable def D := big F.P F.d F.A
noncomputable def R := F.A \ F.D
noncomputable def c := F.D.card
noncomputable def z := F.a - F.c
noncomputable def miss := ∑ y ∈ F.U, (omissions F.L (F.K \ F.A) y).card
def size (i : C) := (F.P i).card

theorem S_bound : (∑ i ∈ F.A, F.size i) + 1 ≤ F.a * F.d := F.e.accessible_size
theorem d3 : 3 ≤ F.d := F.e.data.capacity
theorem a_b : F.a + F.b = F.k := Nat.sub_add_cancel (F.e.fewer Subset.rfl).le
theorem m_b : F.m ≤ F.b := card_le_card F.heavy.sub
theorem sizeU : F.U.card = F.b * F.d + 1 := F.e.peak.outside_card
theorem sizeY : F.Y.card = F.m * F.d + 1 := F.e.side_card F.heavy.sub
theorem Y_sub : F.Y ⊆ F.U := F.e.side_sub F.heavy.sub
theorem U_sub : F.U ⊆ F.S := outside_sub ..
theorem D_sub : F.D ⊆ F.A := filter_subset ..
theorem R_sub : F.R ⊆ F.A := sdiff_subset
theorem M_sub : F.M ⊆ F.D := by
  intro w hw
  obtain ⟨ha, hf, _⟩ := mem_filter.mp (F.matchM.1 hw)
  exact mem_filter.mpr ⟨ha, hf⟩
theorem dichotomy : F.b = F.m ∨ F.b ≤ F.miss :=
  F.heavy.alt.imp (fun he => (congrArg card he).symm) id
theorem degree_Y (hy : y ∈ F.Y) : deg F.G F.Y y < F.m :=
  (Nat.le_add_right ..).trans_lt
    (F.e.side_degree F.heavy.sub y hy (F.heavy.closed y hy))
theorem excess_in_heavy :
    ∃ i ∈ F.H, Fits F.G F.L F.P F.x i ∧ (insert F.x (F.P i)).card = F.d + 1 := by
  obtain ⟨i, hi, hf, hc⟩ := F.e.excess
  refine ⟨i, ?_, hf, hc⟩
  by_contra hn
  obtain ⟨v, hv, he⟩ := deg_pos.mp (F.heavy.closed F.x (mem_insert_self ..) i
    (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1, hn⟩) hf.1)
  exact hf.2 v hv he

theorem m_pos : 0 < F.m := by
  obtain ⟨i, hi, _⟩ := F.excess_in_heavy
  exact card_pos.mpr ⟨i, hi⟩

theorem sub (hi : i ∈ F.A) : F.P i ⊆ F.S :=
  (F.e.peak.hole.pack.sub i (F.e.peak.sub hi)).trans (erase_subset ..)
theorem size_le (hi : i ∈ F.A) : F.size i ≤ F.d :=
  (F.e.peak.hole.pack.size i (F.e.peak.sub hi)).2
theorem full (hi : i ∈ F.D) : F.size i = F.d :=
  le_antisymm (F.size_le (F.D_sub hi)) (le_of_not_gt (mem_filter.mp hi).2)
theorem small (hi : i ∈ F.R) : F.size i < F.d := by
  obtain ⟨ha, hn⟩ := mem_sdiff.mp hi
  exact of_not_not fun h => hn (mem_filter.mpr ⟨ha, h⟩)

theorem split_sum {α : Type} [AddCommMonoid α] (g : C → α) :
    (∑ i ∈ F.R, g i) + ∑ i ∈ F.D, g i = ∑ i ∈ F.A, g i :=
  sum_sdiff F.D_sub

theorem R_size : (∑ i ∈ F.R, F.size i) + F.c * F.d + 1 ≤ F.a * F.d := by
  have h := F.S_bound
  rw [← F.split_sum F.size, sum_const_nat (s := F.D) (f := F.size) (m := F.d) (fun _ hi => F.full hi)] at h
  exact h

theorem c_lt : F.c < F.a := by
  by_contra! hn
  have := Nat.mul_le_mul_right F.d hn
  have := F.R_size
  omega

theorem a_eq : F.a = F.c + F.z := (Nat.add_sub_of_le F.c_lt.le).symm
theorem z_pos : 0 < F.z := Nat.sub_pos_of_lt F.c_lt

theorem root_size : (∑ i ∈ F.R, F.size i) + 1 ≤ F.z * F.d := by
  have h := F.R_size
  rw [F.a_eq, Nat.add_mul] at h
  omega

theorem degree_total (hv : v ∈ F.S) :
    deg F.G F.U v + (∑ j ∈ F.A, deg F.G (F.P j) v) + 1 ≤ F.a + F.b := by
  rw [F.a_b]
  exact Nat.succ_le_of_lt ((F.e.peak.hole.pack.degree_bound (erase_subset ..)
    F.e.peak.sub Subset.rfl v).trans_lt (F.e.data.degree v hv))

theorem listed (hv : v ∈ F.S) : F.a ≤ (F.A.filter (F.L v)).card := by
  rw [F.e.listed_A v hv]
  exact Nat.le_add_right ..

theorem meets (hy : y ∈ F.U) (hi : i ∈ F.A) (hl : F.L y i) :
    0 < deg F.G (F.P i) y := F.e.peak.meets hy hi hl

noncomputable def payers (i : C) :=
  F.Y.filter fun y => F.L y i ∧ deg F.G (F.P i) y = 1

noncomputable def atVertex (i : C) (v : V) :=
  (F.payers i).filter fun y => F.G.Adj y v

def Good (i : C) (v : V) : Prop :=
  ∃ y ∈ F.atVertex i v, ¬ F.f.Marked y i

noncomputable def bad (i : C) := (F.P i).filter fun v => ¬ F.Good i v

theorem payer_solo (hv : v ∈ F.P i) (hy : y ∈ F.atVertex i v) :
    Solo F.G F.L F.P y i v := by
  obtain ⟨hp, he⟩ := mem_filter.mp hy
  obtain ⟨_, hl, hn⟩ := mem_filter.mp hp
  exact solo_of_one hl hv he hn

theorem at_sub (hy : y ∈ F.atVertex i v) : y ∈ F.Y :=
  (mem_filter.mp (mem_filter.mp hy).1).1

theorem good_bounds (hi : i ∈ F.A) (hv : v ∈ F.P i) (hg : F.Good i v) :
    (F.atVertex i v).card ≤ F.m ∧
      ∀ j ∈ F.A.erase i, ¬ Fits F.G F.L F.P v j := by
  obtain ⟨y, hy, hn⟩ := hg
  have hY := F.at_sub hy
  have hd := F.heavy.deletable F.e hY
  have hs := F.payer_solo hv hy
  obtain ⟨Q, hQ⟩ := hd.replace F.e.peak.sub hi hs
  have hr := F.f.unmarked_survives F.e hi hd hs hQ hn
  refine ⟨?_, fun _ hj => F.e.peak.no_move_after hQ hr hj⟩
  have hsub : F.atVertex i v ⊆ insert y (neighbors F.G F.Y y) := by
    intro z hz
    by_cases h : z = y
    · exact mem_insert.mpr (Or.inl h)
    have hzY := F.at_sub hz
    have he := F.e.peak.other_payer hQ hr hi (F.Y_sub hzY) (F.payer_solo hv hz) h
    exact mem_insert_of_mem (mem_neighbors.mpr ⟨hzY, he.symm⟩)
  exact (card_le_card hsub).trans ((card_insert_le ..).trans (F.degree_Y hY))

theorem witness_bad (hi : i ∈ F.D) : F.f.witness i ∈ F.bad i := by
  obtain ⟨ha, hn⟩ := mem_filter.mp hi
  have hv := (F.f.edge i ha hn).2.2.1
  refine mem_filter.mpr ⟨hv, ?_⟩
  rintro ⟨y, hy, _⟩
  exact F.f.witness_no_solo F.e ha hn (F.heavy.deletable F.e (F.at_sub hy))
    (F.payer_solo hv hy)

end Frame
end KPW2003
