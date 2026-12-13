module

public import KPW2003.WeightedCover

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003.Example

-- Number the root 0. A parent at i has d-i descendants, and its only
-- child has d-i-1. The root's child is included even without a split.
def cut (d : ℕ) := ((range d).filter fun i =>
  i = 0 ∨ 18 ≤ (d - i) + (d - i - 1)).card

def rho (d i : ℕ) := if i ≤ cut d then 0 else 1

def cost (d i : ℕ) := ∑ q ∈ range (d + 1),
  if i ≤ q ∧ q ≠ i + 1 then 1 + rho d (i + 1) - rho d q else 0

-- Prices have denominator 18. The numerator is the actual target cost.
-- Equality at the first edge and compatibility give both zero errors.
def legal (d : ℕ) : Prop :=
  d + 1 ≤ 18 ∧ 2 * (d - (d + 1) / 2) + 1 ≤ 18 ∧ cost d 0 = cut d ∧
  (∑ i ∈ range d, rho d (i + 1)) = d - cut d ∧
  ∀ i ∈ range d, cost d i ≤ 18 ∧ (0 < i → cost d (i - 1) + cost d i ≤ 18)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem prices : legal 13 ∧ legal 3 := by
  unfold legal
  decide

def X := cut 13 + cut 13 + cut 3
def j := (13 - cut 13) + (13 - cut 13) + (3 - cut 3)
noncomputable def F := (X : ℚ) / 18
noncomputable def gamma := (4000 : ℚ) + 18

-- T is the weighted degree term, N the weighted short-root bad count
-- and D the sum of the full-class target costs times their bad counts.
-- Combine the forward charge and reverse degree estimates at p = 0.
set_option maxHeartbeats 1800000 in
theorem reverse_count :
    4031 + 1 = (4032 : ℕ) ∧ 4032 - 4000 = (32 : ℕ) ∧ 32 - 29 = (3 : ℕ) ∧
    32 - 18 - 1 = (13 : ℕ) ∧ 32 - 18 + 1 = (15 : ℕ) ∧ 13 + 13 + 3 = (29 : ℕ) ∧
    legal 13 ∧ legal 3 ∧ cut 13 = 4 ∧ cut 3 = 1 ∧ X = 9 ∧ j = 20 ∧ 13 ≤ j ∧
    F = 1 / 2 ∧ 2 * ((3 : ℚ) - 1) + 29 = 33 ∧ (gamma + j + 2) * (F - 1) = -2020 ∧
    (∀ total M σ T N D : ℚ, 0 ≤ M + σ → 0 ≤ N → 2 * (32 : ℚ) + gamma + M ≤ total →
      (legal 13 → legal 3 → total ≤ (29 : ℚ) - σ + (gamma + 2) * F + T - 18 * N - D) →
      T ≤ j * (F - 1) + ((32 : ℚ) - 1 - j) * N + D → (33 : ℚ) ≤ -2020) ∧ ¬ (33 : ℚ) ≤ -2020 := by
  have hx : X = 9 := by decide
  have hj : j = 20 := by decide
  have hreq : 13 ≤ j := by rw [hj]; decide
  have hf : F = 1 / 2 := by norm_num [F, hx]
  have hr : (gamma + j + 2) * (F - 1) = -2020 := by norm_num [gamma, hj, hf]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, prices.1, prices.2, by decide, by decide,
    hx, hj, hreq, hf, by norm_num, hr, ?_, by norm_num⟩
  intro total M σ T N D hn hN hlow hcharge hrev
  have hu := hcharge prices.1 prices.2
  have he : (13 : ℚ) ≤ j := by exact_mod_cast hreq
  have hcoeff : (32 : ℚ) - 1 - j ≤ 18 := by linarith only [he]
  have hb : (33 : ℚ) ≤ (gamma + j + 2) * (F - 1) := by
    linarith only [hn, hlow, hu, hrev, mul_le_mul_of_nonneg_right hcoeff hN]
  exact hb.trans_eq hr

-- Slots 0..12, 13..25 and 26..28 give the descendant counts of the
-- successive parents. Their sum is 91 + 91 + 6.
def span (i : ℕ) := if i < 13 then 13 - i else if i < 26 then 26 - i else 29 - i

variable {V C : Type}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
theorem path_upper (E : Finset C) (f : C → ℕ)
    (hp : ∃ slot : C → ℕ, Set.InjOn slot (↑E : Set C) ∧
      ∀ e ∈ E, slot e < 29 ∧ ∃ (dA : ℕ) (moves : Finset ℕ),
        f e + dA ≤ 4031 ∧ 32 ≤ 1 + dA + moves.card ∧ moves ⊆ range (span (slot e))) :
    (∑ e ∈ E, f e) ≤ 116188 := by
  obtain ⟨slot, hinj, hb⟩ := hp
  have hs : E.image slot ⊆ range 29 := by
    intro i hi
    obtain ⟨e, he, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (hb e he).1
  -- Reindex the allowed targets at the parent by 0,...,e(parent)-1.
  have hdeg : ∀ e ∈ E, f e ≤ 4000 + span (slot e) := by
    intro e he
    obtain ⟨dA, moves, hd, ha, hm⟩ := (hb e he).2
    have hc := card_le_card hm
    rw [card_range] at hc
    omega
  calc
    _ ≤ ∑ e ∈ E, (4000 + span (slot e)) := sum_le_sum hdeg
    _ = ∑ i ∈ E.image slot, (4000 + span i) :=
      (sum_image (f := fun i => 4000 + span i) (fun x hx y hy hxy => hinj hx hy hxy)).symm
    _ ≤ ∑ i ∈ range 29, (4000 + span i) := sum_le_sum_of_subset hs
    _ = 116188 := by decide

noncomputable def incidences (G : SimpleGraph V) (E : Finset C) (wit : C → V) (y : V) :=
  (E.filter fun e => G.Adj y (wit e)).card

theorem count (G : SimpleGraph V) (H : Finset V) (E : Finset C) (wit : C → V) :
    (∑ e ∈ E, deg G H (wit e)) = ∑ y ∈ H, incidences G E wit y := by
  unfold incidences
  rw [card_exchange H E (fun y e => G.Adj y (wit e))]
  refine sum_congr rfl fun e _ => ?_
  rw [deg_symm, ← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one]

-- Only the degree histogram of the prescribed disjoint cliques is needed.
theorem histogram [DecidableEq V] (G : SimpleGraph V) (H N T : Finset V)
    (he : H = N ∪ T) (hd : Disjoint N T) (hn : N.card = 5999 * 9) (ht : T.card = 10)
    (h8 : ∀ y ∈ N, deg G H y = 8) (h9 : ∀ y ∈ T, deg G H y = 9) :
    H.card = 18 * 3000 + 1 ∧ (∑ y ∈ H, Cover.reciprocal G H y) = 6000 ∧
    ∀ y ∈ H, 9 * Cover.reciprocal G H y ≤ 1 := by
  have hN : ∀ y ∈ N, Cover.reciprocal G H y = 1 / 9 := by
    intro y hy
    norm_num [Cover.reciprocal, h8 y hy]
  have hT : ∀ y ∈ T, Cover.reciprocal G H y = 1 / 10 := by
    intro y hy
    norm_num [Cover.reciprocal, h9 y hy]
  refine ⟨by rw [he, card_union_of_disjoint hd, hn, ht], ?_, ?_⟩
  · have hsum := congrArg (fun U => ∑ y ∈ U, Cover.reciprocal G H y) he
    rw [hsum, sum_union hd, sum_congr rfl hN, sum_congr rfl hT,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hn, ht]
    norm_num
  intro y hy
  rw [he, mem_union] at hy
  rcases hy with hy | hy
  · norm_num [hN y hy]
  norm_num [hT y hy]

-- Specialize (7) at the empty set and turn weighted incidences into
-- actual witness degrees. No parent rank, path lengths or root prices enter.
set_option maxHeartbeats 2400000 in
theorem lower [DecidableEq C] (G : SimpleGraph V) (H : Finset V) (E : Finset C)
    (wit : C → V) (hH : H.card = 18 * 3000 + 1)
    (hw : (∑ y ∈ H, Cover.reciprocal G H y) = 6000)
    (h9 : ∀ y ∈ H, 9 * Cover.reciprocal G H y ≤ 1)
    (A : Finset C) (par : C → C) (R : C → Finset V) (hit : V → Finset C)
    (hR : (∑ i ∈ A, (R i).card) + 29 + 1 = 32 * 3000)
    (hend : ∀ i ∈ E ∪ E.image par, i ∈ A ∧ (R i).card + 1 = 3000)
    (hpay : ∀ y ∈ H, hit y ⊆ A ∧ 32 + (1 + deg G H y) ≤ 18 + (hit y).card ∧
      1 + deg G H y + incidences G E wit y ≤ 18 ∧
      (∀ e ∈ E, G.Adj y (wit e) → e ∉ hit y))
    (hrec : ∀ y ∈ H, ∀ i ∈ (hit y).filter (fun i =>
      ¬ ∃ e ∈ E, par e = i ∧ G.Adj y (wit e)), ∃ v ∈ R i, G.Adj y v)
    (hex : ∀ i ∈ A, ∀ v ∈ R i, ∀ y ∈ H, ∀ u ∈ H,
      i ∈ (hit y).filter (fun i => ¬ ∃ e ∈ E, par e = i ∧ G.Adj y (wit e)) →
      i ∈ (hit u).filter (fun i => ¬ ∃ e ∈ E, par e = i ∧ G.Adj u (wit e)) →
      G.Adj y v → G.Adj u v → y ≠ u → G.Adj y u) :
    42031 ≤ (∑ y ∈ H, Cover.reciprocal G H y * incidences G E wit y) ∧
    378279 ≤ ∑ e ∈ E, deg G H (wit e) := by
  let D : Cover.Diagram V C := ⟨G, H, A, E, par, wit, R, hit, 32, 18, 3000, 29, 0⟩
  have hz : ∀ y, (D.residual ∅ y).card = incidences G E wit y := by
    intro y
    unfold incidences
    apply congrArg Finset.card
    ext e
    simp [Cover.Diagram.residual, D]
  have h : D.Valid := by
    refine ⟨hH, hR, hend, ?_, hrec, hex⟩
    intro y hy
    obtain ⟨ha, hb, hc, hd⟩ := hpay y hy
    refine ⟨ha, hb, ?_, hd⟩
    rw [hz y]
    exact hc
  have h7 := Cover.Diagram.partial_bound h (Cover.reciprocal_feasible G H) (empty_subset _)
  have hl : 42031 ≤ ∑ y ∈ H, Cover.reciprocal G H y * incidences G E wit y := by
    simp_rw [hz] at h7
    apply le_trans _ h7
    change (42031 : ℚ) ≤ ((32 : ℚ) - (18 : ℕ) - (∅ : Finset C).card) *
      ((∑ y ∈ H, Cover.reciprocal G H y) - (3000 : ℕ)) +
      (29 : ℕ) - (∅ : Finset C).card + 2 + (0 : ℕ)
    norm_num [hw]
  have hmul : 9 * (∑ y ∈ H, Cover.reciprocal G H y * incidences G E wit y) ≤
      ((∑ e ∈ E, deg G H (wit e) : ℕ) : ℚ) := by
    rw [count, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun y hy => ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (h9 y hy)
  refine ⟨hl, ?_⟩
  exact_mod_cast (show (378279 : ℚ) ≤ ((∑ e ∈ E, deg G H (wit e) : ℕ) : ℚ) by
    linarith only [hl, hmul])

set_option maxHeartbeats 2400000 in
theorem build : SpecGate.section7_obstructions := by
  refine ⟨reverse_count, by decide, by decide, ?_⟩
  intro V C _ _ G H E wit
  have hdeg : E.card ≤ 29 ∧ (∀ e ∈ E, deg G H (wit e) ≤ 4031) →
      (∑ e ∈ E, deg G H (wit e)) ≤ 116899 := by
    rintro ⟨hc, hd⟩
    exact (sum_upper hd).trans (Nat.mul_le_mul_right 4031 hc)
  have hpath := path_upper E (fun e => deg G H (wit e))
  refine ⟨count G H E wit, hdeg, hpath, ?_⟩
  intro N T he hd hn ht h8 h9
  obtain ⟨hH, hw, hw9⟩ := histogram G H N T he hd hn ht h8 h9
  refine ⟨hH, hw, ?_⟩
  intro A par R hit
  dsimp only
  intro hR hend hpay hrec hex
  obtain ⟨hl, hu⟩ := lower G H E wit hH hw hw9 A par R hit hR hend hpay hrec hex
  refine ⟨hl, hu, ?_⟩
  rintro (h | h)
  · have := hdeg h
    omega
  have := hpath h
  omega

end KPW2003.Example
