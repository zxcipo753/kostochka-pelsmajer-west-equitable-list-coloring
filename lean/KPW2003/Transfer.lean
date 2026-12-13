module

public import KPW2003.Frame

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003.Frame

variable {V C : Type} [DecidableEq V] [DecidableEq C] (F : Frame V C)
  {i w : C} {v : V}

noncomputable def raw (i : C) :=
  (F.U.filter fun y => F.L y i).card + (F.Y.filter fun y => F.L y i).card

-- Count all possible marking children. Multiple certificates for a hit
-- only increase the outgoing upper bound. Distinct incoming payers in one
-- child are counted once, including certificates not needed at the parent.
noncomputable def incoming (w : C) :=
  if w ∈ F.f.genuine then deg F.G F.Y (F.f.witness w) else 0

noncomputable def outgoing (i : C) :=
  ∑ w ∈ F.f.genuine, if F.f.parent w = i then F.incoming w else 0

theorem raw_cap (i : C) : F.raw i ≤ (F.b + F.m) * F.d + 2 := by
  have hb := card_le_card (filter_subset (fun y => F.L y i) F.U)
  have hm := card_le_card (filter_subset (fun y => F.L y i) F.Y)
  unfold raw
  rw [F.sizeU] at hb
  rw [F.sizeY] at hm
  rw [Nat.add_mul]
  omega

theorem raw_sum :
    F.a * ((F.b + F.m) * F.d + 2) + F.miss ≤ ∑ i ∈ F.A, F.raw i := by
  have hu : (∑ y ∈ F.U, (F.A.filter (F.L y)).card) = F.U.card * F.a + F.miss := by
    unfold a b miss
    rw [sum_congr rfl (fun y hy => F.e.listed_A y (F.U_sub hy)),
      sum_add_distrib, sum_const, Nat.nsmul_eq_mul]
  have hy : F.Y.card * F.a ≤ ∑ y ∈ F.Y, (F.A.filter (F.L y)).card :=
    sum_lower fun _ h => F.listed (F.U_sub (F.Y_sub h))
  unfold raw
  rw [sum_add_distrib, ← card_exchange F.U F.A F.L, ← card_exchange F.Y F.A F.L, hu, F.sizeU]
  rw [F.sizeY] at hy
  nlinarith only [hy]

theorem raw_neighbors (hi : i ∈ F.A) :
    F.raw i ≤ (∑ v ∈ F.P i, deg F.G F.U v) + (F.payers i).card := by
  let Y := F.Y.filter fun y => F.L y i
  have hyu : Y ⊆ F.U := (filter_subset ..).trans F.Y_sub
  have hp : F.payers i ⊆ F.U := (filter_subset ..).trans F.Y_sub
  have h : ∀ y ∈ F.U, (if F.L y i then 1 else 0) + (if y ∈ Y then 1 else 0) ≤
      deg F.G (F.P i) y + (if y ∈ F.payers i then 1 else 0) := by
    intro y hy
    by_cases hl : F.L y i
    · have hm := F.meets hy hi hl
      rw [ite_eq_left hl]
      by_cases hY : y ∈ Y
      · rw [ite_eq_left hY]
        by_cases he : deg F.G (F.P i) y = 1
        · have hpy : y ∈ F.payers i := mem_filter.mpr ⟨(mem_filter.mp hY).1, hl, he⟩
          rw [ite_eq_left hpy, he]
        split <;> omega
      rw [ite_eq_right hY]
      split <;> omega
    have hn : y ∉ Y := fun h => hl (mem_filter.mp h).2
    rw [ite_eq_right hl, ite_eq_right hn]
    exact Nat.zero_le _
  have hc := sum_le_sum h
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter,
    filter_mem_eq_of_subset hyu, filter_mem_eq_of_subset hp] at hc
  simp only [sum_const, Nat.nsmul_eq_mul, mul_one] at hc
  rw [deg_exchange]
  exact hc

theorem incoming_disjoint (i : C) : (F.payers i).card + F.incoming i ≤ F.Y.card := by
  have hs : F.payers i ⊆ F.Y := filter_subset ..
  unfold incoming
  split
  next hi =>
    have hd : Disjoint (F.payers i) (neighbors F.G F.Y (F.f.witness i)) := by
      apply disjoint_left.mpr
      intro y hy hn
      obtain ⟨hyY, he⟩ := mem_neighbors.mp hn
      have hnot := (mem_filter.mp (F.f.marker_extra F.e F.heavy hyY hi he.symm)).2.2
      exact hnot (mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hy).2⟩)
    rw [deg, ← card_union_of_disjoint hd]
    exact card_le_card (union_subset hs (filter_subset ..))
  next =>
    rw [add_zero]
    exact card_le_card hs

theorem incoming_bound (_hi : i ∈ F.D) :
    F.incoming i ≤ deg F.G F.U (F.f.witness i) := by
  unfold incoming
  split
  · exact deg_mono _ F.Y_sub _
  exact Nat.zero_le _

theorem payers_bound (hi : i ∈ F.A) :
    (F.payers i).card + F.m * (F.bad i).card ≤ F.m * F.size i + F.outgoing i := by
  let B := (F.P i) \ F.bad i
  let W := F.f.genuine.filter fun w => F.f.parent w = i
  have hc : F.payers i ⊆ B.biUnion (F.atVertex i) ∪
      W.biUnion (fun w => neighbors F.G F.Y (F.f.witness w)) := by
    intro y hy
    obtain ⟨hY, _, h1⟩ := mem_filter.mp hy
    obtain ⟨v, hv, he, _⟩ := deg_one.mp h1
    have hat : y ∈ F.atVertex i v := mem_filter.mpr ⟨hy, he⟩
    by_cases h : F.Good i v
    · have hvb : v ∈ B := mem_sdiff.mpr ⟨hv, fun k => (mem_filter.mp k).2 h⟩
      exact mem_union_left _ (mem_biUnion.mpr ⟨v, hvb, hat⟩)
    have hm : F.f.Marked y i := of_not_not fun k => h ⟨y, hat, k⟩
    obtain ⟨w, hw, hp, ha⟩ := hm
    exact mem_union_right _ (mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨hw, hp⟩,
      mem_neighbors.mpr ⟨hY, ha.symm⟩⟩)
  have hgood : (B.biUnion (F.atVertex i)).card ≤ B.card * F.m := by
    apply card_biUnion_le_card_mul
    intro v hv
    obtain ⟨hv, hn⟩ := mem_sdiff.mp hv
    exact (F.good_bounds hi hv (of_not_not fun hh => hn (mem_filter.mpr ⟨hv, hh⟩))).1
  have hmarks : (W.biUnion (fun w => neighbors F.G F.Y (F.f.witness w))).card ≤
      F.outgoing i := by
    rw [outgoing, ← sum_filter]
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro w hw
    rewrite [incoming, ite_eq_left (mem_filter.mp hw).1]
    exact le_rfl
  have hh := (card_le_card hc).trans ((card_union_le ..).trans (Nat.add_le_add hgood hmarks))
  have hb : B.card + (F.bad i).card = F.size i := card_sdiff_add_card_eq_card (filter_subset ..)
  rw [← hb, Nat.mul_add, Nat.mul_comm F.m B.card]
  omega

theorem transfer_sum (g : C → ℚ) :
    (∑ i ∈ F.A, g i * F.outgoing i) =
      ∑ w ∈ F.f.genuine, g (F.f.parent w) * F.incoming w := by
  unfold outgoing
  push_cast
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro w hw
  have hp := (F.f.edge w (mem_filter.mp hw).1 (mem_filter.mp hw).2.1).1
  rw [sum_eq_single_of_mem (F.f.parent w) hp]
  · simp
  intro j _ hn
  simp [Ne.symm hn]

end KPW2003.Frame
