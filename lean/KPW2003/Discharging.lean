module

public import KPW2003.Transfer

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003.Frame

variable {V C : Type} [DecidableEq V] [DecidableEq C] (F : Frame V C) {i : C}

noncomputable def γ : ℚ := (F.b : ℚ) + F.m
-- Each payer contributes once from U and, if heavy, once again from Y.
noncomputable def share (i : C) (y v : V) : ℚ :=
  if F.L y i ∧ F.G.Adj y v then 1 / (deg F.G (F.P i) y : ℚ) else 0

noncomputable def ch (i : C) (v : V) : ℚ :=
  (∑ y ∈ F.U, F.share i y v) + ∑ y ∈ F.Y, F.share i y v

theorem share_sum (hi : i ∈ F.A) {y : V} (hy : y ∈ F.U) :
    (∑ v ∈ F.P i, F.share i y v) = if F.L y i then (1 : ℚ) else 0 := by
  by_cases hl : F.L y i
  · have hpos : (0 : ℚ) < deg F.G (F.P i) y := by exact_mod_cast F.meets hy hi hl
    simp only [share, hl, true_and, ite_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change (deg F.G (F.P i) y : ℚ) * (1 / (deg F.G (F.P i) y : ℚ)) = 1
    exact mul_div_cancel₀ _ hpos.ne'
  simp [share, hl]

theorem charge_sum (hi : i ∈ F.A) :
    (∑ v ∈ F.P i, F.ch i v) = (F.raw i : ℚ) := by
  have count : ∀ D ⊆ F.U, (∑ v ∈ F.P i, ∑ y ∈ D, F.share i y v) =
      ((D.filter fun y => F.L y i).card : ℚ) := by
    intro D hd
    rw [sum_comm, sum_congr rfl (fun y hy => F.share_sum hi (hd hy)), ← sum_filter,
      sum_const, nsmul_eq_mul, mul_one]
  unfold ch raw
  rw [sum_add_distrib, count _ Subset.rfl, count _ F.Y_sub, Nat.cast_add]

noncomputable def E (i : C) : ℚ := (∑ v ∈ F.P i, F.ch i v) - F.γ * F.size i

theorem excess_formula (hi : i ∈ F.A) : F.E i = (F.raw i : ℚ) - F.γ * F.size i := by
  rw [E, F.charge_sum hi]

noncomputable def τ (v : V) : ℚ :=
  (F.a : ℚ) - 1 - ∑ j ∈ F.A, (deg F.G (F.P j) v : ℚ)
noncomputable def T (i : C) := ∑ v ∈ F.P i, F.τ v
noncomputable def N (i : C) : ℚ := (F.bad i).card

theorem N_bounds (hi : i ∈ F.D) : 1 ≤ F.N i ∧ F.N i ≤ F.d := by
  unfold N
  constructor
  · exact_mod_cast (one_le_card.mpr (show (F.bad i).Nonempty from ⟨_, F.witness_bad hi⟩))
  have hh : (F.bad i).card ≤ F.d := (card_le_card (filter_subset ..)).trans (F.full hi).le
  exact_mod_cast hh

theorem total_charge : 2 * (F.a : ℚ) + F.γ + F.miss ≤ ∑ i ∈ F.A, F.E i := by
  have hs : (∑ i ∈ F.A, (F.size i : ℚ)) + 1 ≤ (F.a : ℚ) * F.d := by
    exact_mod_cast F.S_bound
  have he : (F.a : ℚ) * (F.γ * F.d + 2) + F.miss ≤ ∑ i ∈ F.A, (F.raw i : ℚ) := by
    unfold γ
    exact_mod_cast F.raw_sum
  have hp : 0 ≤ F.γ := by unfold γ; positivity
  rw [sum_congr rfl (fun _ hi => F.excess_formula hi), sum_sub_distrib, ← mul_sum]
  linarith only [he, mul_le_mul_of_nonneg_left hs hp]

theorem cap (hi : i ∈ F.A) : F.E i ≤ 2 + F.γ * ((F.d : ℚ) - F.size i) := by
  have hc : (F.raw i : ℚ) ≤ F.γ * F.d + 2 := by unfold γ; exact_mod_cast F.raw_cap i
  rw [F.excess_formula hi]
  linarith only [hc]

theorem full_cap (hi : i ∈ F.D) : F.E i ≤ 2 := by
  have hc := F.cap (F.D_sub hi)
  rw [F.full hi, sub_self, mul_zero, add_zero] at hc
  exact hc

theorem degree_recipient {v : V} (hv : v ∈ F.S) :
    (deg F.G F.U v : ℚ) ≤ F.b + F.τ v := by
  have ht : (deg F.G F.U v : ℚ) + (∑ j ∈ F.A, (deg F.G (F.P j) v : ℚ)) + 1 ≤
      (F.a : ℚ) + F.b := by exact_mod_cast F.degree_total hv
  unfold τ
  linarith only [ht]

theorem raw_estimate (hi : i ∈ F.A) :
    F.E i ≤ F.T i + (F.payers i).card - (F.m : ℚ) * F.size i := by
  have hr : (F.raw i : ℚ) ≤ (∑ v ∈ F.P i, (deg F.G F.U v : ℚ)) + (F.payers i).card := by
    exact_mod_cast F.raw_neighbors hi
  have hs := sum_le_sum (s := F.P i) (fun _ hv => F.degree_recipient (F.sub hi hv))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at hs
  rw [F.excess_formula hi]
  unfold T γ size
  linarith only [hr, hs]

theorem outgoing_bound (hi : i ∈ F.A) :
    F.E i ≤ F.T i - F.m * F.N i + F.outgoing i := by
  have hc : ((F.payers i).card : ℚ) + F.m * F.N i ≤
      (F.m : ℚ) * F.size i + F.outgoing i := by
    unfold N
    exact_mod_cast F.payers_bound hi
  linarith only [hc, F.raw_estimate hi]

theorem incoming_estimate (hi : i ∈ F.D) :
    F.E i ≤ 1 + F.T i - F.incoming i := by
  have hc : ((F.payers i).card : ℚ) + F.incoming i ≤ (F.m : ℚ) * F.size i + 1 := by
    rw [F.full hi, ← show (F.Y.card : ℚ) = (F.m : ℚ) * F.d + 1 by exact_mod_cast F.sizeY]
    exact_mod_cast F.incoming_disjoint i
  linarith only [hc, F.raw_estimate (F.D_sub hi)]

theorem mix (hi : i ∈ F.D) {α : ℚ} (h0 : 0 ≤ α) (h1 : α ≤ 1) :
    F.E i ≤ 1 - α + F.T i - F.m * α * F.N i + α * F.outgoing i -
      (1 - α) * F.incoming i := by
  linarith only [mul_le_mul_of_nonneg_left (F.outgoing_bound (F.D_sub hi)) h0,
    mul_le_mul_of_nonneg_left (F.incoming_estimate hi) (sub_nonneg.mpr h1)]

set_option maxHeartbeats 1800000 in
theorem saving {D : Finset C} (hd : D.Nonempty) (hD : D ⊆ F.D)
    (hm : D.card < F.m) (hleaf : ∀ i ∈ D, F.outgoing i = 0)
    (ht : ∀ i ∈ D, F.T i ≤ D.card * F.N i) :
    (F.m : ℚ) + 1 ≤ ∑ i ∈ D, (2 - F.E i) := by
  have h1 : (1 : ℚ) ≤ D.card := by exact_mod_cast one_le_card.mpr hd
  have h2 : (D.card : ℚ) < F.m := by exact_mod_cast hm
  have hh : ∀ i ∈ D, (F.m : ℚ) + 2 - D.card ≤ 2 - F.E i := by
    intro i hi
    have ho := F.outgoing_bound (F.D_sub (hD hi))
    rw [hleaf i hi, Nat.cast_zero] at ho
    linarith only [ho, ht i hi, mul_le_mul_of_nonneg_left (F.N_bounds (hD hi)).1
      (sub_nonneg.mpr h2.le)]
  have hs := sum_le_sum hh
  rw [sum_const, nsmul_eq_mul] at hs
  linarith only [hs, mul_nonneg (sub_nonneg.mpr h1)
    (sub_nonneg.mpr (show (D.card : ℚ) ≤ (F.m : ℚ) + 1 by linarith))]

end KPW2003.Frame
