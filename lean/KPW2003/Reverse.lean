module

public import KPW2003.Discharging

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003.Frame

variable {V C : Type} [DecidableEq V] [DecidableEq C] (F : Frame V C)
  {i : C} {v : V}

noncomputable def moves (i : C) (v : V) :=
  (F.A.erase i).filter fun j => Fits F.G F.L F.P v j

noncomputable def weighted (g : C → ℚ) (v : V) :=
  ∑ j ∈ F.A, g j * deg F.G (F.P j) v

def UnitWeights (g : C → ℚ) := ∀ i ∈ F.A, 0 ≤ g i ∧ g i ≤ 1

theorem sym_count (l r : C → ℚ) :
    (∑ i ∈ F.A, ∑ v ∈ F.P i, l i * F.weighted r v) =
    ∑ j ∈ F.A, ∑ w ∈ F.P j, r j * F.weighted l w := by
  have he : ∀ (g : C → ℚ) (i : C),
      (∑ v ∈ F.P i, F.weighted g v) =
      ∑ j ∈ F.A, g j * ∑ v ∈ F.P i, (deg F.G (F.P j) v : ℚ) := by
    intro g i
    unfold weighted
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => (mul_sum ..).symm
  have expand : ∀ (f g : C → ℚ) (i : C),
      (∑ v ∈ F.P i, f i * F.weighted g v) =
      ∑ j ∈ F.A, f i * (g j * ∑ v ∈ F.P i, (deg F.G (F.P j) v : ℚ)) := by
    intro f g i
    rw [← mul_sum, he, mul_sum]
  simp_rw [expand l r, expand r l]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  have hh : (∑ v ∈ F.P i, (deg F.G (F.P j) v : ℚ)) =
      ∑ w ∈ F.P j, (deg F.G (F.P i) w : ℚ) := by
    exact_mod_cast deg_exchange F.G (F.P i) (F.P j)
  rw [hh]
  ring

set_option maxHeartbeats 1800000 in
theorem lower_weight (g : C → ℚ) (hg : F.UnitWeights g) (hi : i ∈ F.A) (hv : v ∈ F.P i) :
    (F.a : ℚ) ≤ (∑ j ∈ F.A, (1 - g j)) + g i + F.weighted g v +
      ∑ j ∈ F.moves i v, g j := by
  have he : ∀ j ∈ F.A,
      (if F.L v j then (1 : ℚ) else 0) ≤
        (1 - g j) + (if j = i then g j else 0) +
        g j * deg F.G (F.P j) v + (if j ∈ F.moves i v then g j else 0) := by
    intro j hj
    obtain ⟨h0, h1⟩ := hg j hj
    have hn := mul_nonneg h0 (Nat.cast_nonneg (α := ℚ) (deg F.G (F.P j) v))
    by_cases hl : F.L v j
    · rw [ite_eq_left hl]
      by_cases he : j = i
      · rw [ite_eq_left he]
        split <;> linarith
      rw [ite_eq_right he]
      by_cases hm : j ∈ F.moves i v
      · rw [ite_eq_left hm]
        linarith
      have hpos : 0 < deg F.G (F.P j) v := by
        by_contra h
        exact hm (mem_filter.mpr ⟨mem_erase.mpr ⟨he, hj⟩, hl,
          fun w hw e => h (deg_pos.mpr ⟨w, hw, e⟩)⟩)
      have hd : (1 : ℚ) ≤ deg F.G (F.P j) v := by
        exact_mod_cast (show 1 ≤ deg F.G (F.P j) v from hpos)
      rw [ite_eq_right hm]
      linarith only [mul_le_mul_of_nonneg_left hd h0]
    rw [ite_eq_right hl]
    split_ifs <;> linarith
  have hsum := sum_le_sum he
  have hm : F.moves i v ⊆ F.A := (filter_subset ..).trans (erase_subset ..)
  have hs : (∑ j ∈ F.A, if j = i then g j else 0) = g i := by simp [hi]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, sum_add_distrib,
    sum_add_distrib, sum_add_distrib, hs, ← sum_filter,
    filter_mem_eq_of_subset hm] at hsum
  exact (Nat.cast_le.mpr (F.listed (F.sub hi hv))).trans hsum

set_option maxHeartbeats 1800000 in
theorem forward (r : C → ℚ) (hr : F.UnitWeights r) (hi : i ∈ F.A) (hv : v ∈ F.P i) :
    F.τ v ≤ (∑ j ∈ F.A, r j) - r i - F.weighted r v +
      ∑ j ∈ F.moves i v, (1 - r j) := by
  have hc : F.UnitWeights (fun j => 1 - r j) := by
    intro j hj
    obtain ⟨h0, h1⟩ := hr j hj
    exact ⟨sub_nonneg.mpr h1, by linarith⟩
  have h := F.lower_weight _ hc hi hv
  have he : (∑ j ∈ F.A, (1 - (1 - r j))) = ∑ j ∈ F.A, r j :=
    sum_congr rfl fun _ _ => by ring
  have hg : F.weighted (fun j => 1 - r j) v =
      (∑ j ∈ F.A, (deg F.G (F.P j) v : ℚ)) - F.weighted r v := by
    unfold weighted
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he, hg] at h
  unfold τ
  linarith only [h]

theorem tau_moves (hi : i ∈ F.A) (hv : v ∈ F.P i) :
    F.τ v ≤ ((F.moves i v).card : ℚ) := by
  have h := F.forward (fun _ => 0) (fun _ _ => ⟨le_rfl, zero_le_one⟩) hi hv
  simpa [weighted] using h

theorem moves_empty (hi : i ∈ F.A) (hv : v ∈ F.P i) (hg : F.Good i v) :
    F.moves i v = ∅ :=
  filter_eq_empty_iff.mpr fun _ hj => (F.good_bounds hi hv hg).2 _ hj

theorem T_bound (hi : i ∈ F.A) {n : ℕ} (h : ∀ v ∈ F.P i, (F.moves i v).card ≤ n) :
    F.T i ≤ (n : ℚ) * F.N i := by
  have hloc : ∀ v ∈ F.P i, F.τ v ≤ if v ∈ F.bad i then (n : ℚ) else 0 := by
    intro v hv
    by_cases hg : F.Good i v
    · rw [ite_eq_right (show v ∉ F.bad i from fun k => (mem_filter.mp k).2 hg)]
      simpa only [F.moves_empty hi hv hg, card_empty, Nat.cast_zero] using F.tau_moves hi hv
    rw [ite_eq_left (show v ∈ F.bad i from mem_filter.mpr ⟨hv, hg⟩)]
    exact (F.tau_moves hi hv).trans (Nat.cast_le.mpr (h v hv))
  have hs := sum_le_sum hloc
  rw [← sum_filter, filter_mem_eq_of_subset (show F.bad i ⊆ F.P i from filter_subset ..),
    sum_const, nsmul_eq_mul, mul_comm] at hs
  exact hs

noncomputable def chargeError (l r : C → ℚ) (i j : C) :=
  l i * (1 - r j) + r i * l j

theorem reverse_vertex (l r : C → ℚ) (hl : F.UnitWeights l) (hr : F.UnitWeights r)
    (hi : i ∈ F.A) (hv : v ∈ F.P i) :
    l i * F.τ v + l i * F.weighted r v - r i * F.weighted l v ≤
      l i * (∑ j ∈ F.A, r j) - r i * (F.a - ∑ j ∈ F.A, (1 - l j)) +
      ∑ j ∈ F.moves i v, chargeError l r i j := by
  have h1 := mul_le_mul_of_nonneg_left (F.forward r hr hi hv) (hl i hi).1
  have h2 := mul_le_mul_of_nonneg_left (F.lower_weight l hl hi hv) (hr i hi).1
  unfold chargeError
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith only [h1, h2]

theorem short_vertex (l r : C → ℚ) (hl : F.UnitWeights l) (hr : F.UnitWeights r)
    (hmin : (F.a : ℚ) ≤ 1 + F.m + ∑ j ∈ F.A, r j) (hri : r i = 0)
    (hi : i ∈ F.A) (v : V) :
    l i * F.τ v + l i * F.weighted r v - r i * F.weighted l v ≤
      l i * (∑ j ∈ F.A, r j) - r i * (F.a - ∑ j ∈ F.A, (1 - l j)) + F.m * l i := by
  have hd : F.weighted r v ≤ ∑ j ∈ F.A, (deg F.G (F.P j) v : ℚ) := by
    apply sum_le_sum
    intro j hj
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) (hr j hj).2
  unfold τ
  rw [hri]
  linarith only [mul_le_mul_of_nonneg_left hd (hl i hi).1,
    mul_le_mul_of_nonneg_left hmin (hl i hi).1]

end KPW2003.Frame
