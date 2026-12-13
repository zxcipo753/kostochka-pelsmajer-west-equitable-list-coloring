module

public import KPW2003.Selection

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003.Census

variable {V C : Type} [DecidableEq V] [DecidableEq C] {F : Frame V C}
  (B : Census F)

theorem inequality (η q κ : ℕ) (j : ℚ)
    (hj : j = (F.c : ℚ) - F.tall.card - B.X + η - κ)
    (hmin : (F.a : ℚ) ≤ 1 + F.m + j)
    (hη : η ≤ B.eligible.card) (hq : q ≤ η)
    (hq1 : q ≤ B.singles.card) (hm : q ≠ 0 → 3 ≤ F.m) (hk : κ ≤ F.giantSize) :
    let p := (F.b : ℚ) + F.m + j + 2
    F.m * (2 * ((F.z : ℚ) - 1) + F.miss + F.controlled +
      F.exc.card * ((F.m : ℚ) + 1)) +
        one F p * B.singles.card + two F p * B.doubles.card ≤
      p * ((B.X : ℚ) + η - q + (F.exc.card - (1 : ℚ)) * F.m) +
        (F.m : ℚ) * F.d * q := by
  obtain ⟨G, Q, hg, hG, hQ, hgc, hqc⟩ := B.choices hη hq hq1 hm
  let p := (F.b : ℚ) + F.m + j + 2
  have hz : F.exc.card = 0 → κ = 0 := by
    intro h
    rw [Frame.giantSize, card_eq_zero.mp h, sum_empty] at hk
    exact Nat.eq_zero_of_le_zero hk
  have hs : (∑ t ∈ F.roots, B.amount G κ t) = j := by
    rw [B.amount_sum hG κ hz, hgc, hj]
  have hh := F.combine p (B.amount G κ) (B.credit p G Q)
    (fun _ ht => B.offer p hG hg hQ hk ht) (by unfold p Frame.γ; rw [hs]) (by rw [hs]; exact hmin)
  rw [B.credit_sum p hG hg, hgc, hqc] at hh
  dsimp only
  unfold p at hh
  linarith only [hh]

set_option maxHeartbeats 1800000 in
theorem no_excess_algebra {m b z M C X j : ℚ}
    (hm : 0 < m) (hz : 1 ≤ z) (hx : 0 ≤ X) (hxm : X ≤ m)
    (hxc : X ≤ C) (hxz : 2 * X ≤ m + z - 4)
    (hj : j ≤ m - 2 ∨ 2 * j ≤ 3 * m - 4 - 2 * X)
    (hM : 0 ≤ M) (hb : m ≤ b) (halt : b = m ∨ b ≤ M)
    (h : m * (2 * (z - 1) + M + C + (m + 1)) ≤ (b + m + j + 2) * X) :
    False := by
  have hcost : (b - m) * X ≤ m * M := by
    rcases halt with he | he
    · rw [he, sub_self, zero_mul]
      exact mul_nonneg hm.le hM
    exact (mul_le_mul_of_nonneg_left hxm (sub_nonneg.mpr hb)).trans
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) hm.le)
  have hh : m * (2 * (z - 1) + C + (m + 1)) ≤ (2 * m + j + 2) * X := by
    linarith only [hcost, h]
  by_cases hsmall : 2 * X ≤ m
  · have hj' : 2 * j ≤ 3 * m - 4 - 2 * X := by rcases hj with hj | hj <;> linarith
    have ht := mul_nonneg (sub_nonneg.mpr hsmall) (sub_nonneg.mpr (show X ≤ 2 * m by linarith))
    have he : m * (X + m + 1) ≤ m * (2 * (z - 1) + C + (m + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hm.le
    linarith only [hh, he, ht, mul_le_mul_of_nonneg_right hj' hx, hm]
  have hj' : j ≤ m - 2 := by rcases hj with hj | hj <;> linarith
  have ht : 3 * X < 2 * (z - 1) + C + (m + 1) := by linarith
  linarith only [hh, mul_lt_mul_of_pos_left ht hm, mul_le_mul_of_nonneg_right hj' hx]

set_option maxHeartbeats 1800000 in
theorem case_one (hsmall : B.X + F.tall.card + F.z ≤ F.m + 1) : False := by
  let κ := min F.giantSize (F.m + 1 - (B.X + F.tall.card + F.z))
  let j := F.c - F.tall.card - B.X - κ
  have hk : κ ≤ F.giantSize := min_le_left ..
  have hsize := F.sizes
  have hxc := B.X_le
  have hxb := B.X_budget
  have hl := B.tight_live
  have hroot := F.root_bound
  have hz := F.nontrivial.2.1
  have ha := F.a_eq
  have hm := F.m_large
  have hd := F.twice'
  have he : j + F.tall.card + B.X + κ = F.c := by unfold j; omega
  have hj : (j : ℚ) = (F.c : ℚ) - F.tall.card - B.X + (0 : ℕ) - κ := by
    have h : (j : ℚ) + F.tall.card + B.X + κ = F.c := by exact_mod_cast he
    rw [Nat.cast_zero]
    linarith only [h]
  have hmin : (F.a : ℚ) ≤ 1 + F.m + (j : ℚ) := by
    exact_mod_cast (show F.a ≤ 1 + F.m + j by unfold κ at he; omega)
  have hx : B.X < F.m := by omega
  have h := B.inequality 0 0 κ j hj hmin (Nat.zero_le _) le_rfl (Nat.zero_le _)
    (fun h => (h rfl).elim) hk
  let p := (F.b : ℚ) + F.m + j + 2
  have hm' : (0 : ℚ) < F.m := by exact_mod_cast F.m_pos
  have h1 : 0 ≤ one F p * B.singles.card := mul_nonneg (le_max_left ..) (Nat.cast_nonneg _)
  have h2 : 0 ≤ two F p * B.doubles.card := mul_nonneg (le_max_left ..) (Nat.cast_nonneg _)
  have hh : (F.m : ℚ) * (2 * ((F.z : ℚ) - 1) + F.miss + F.controlled +
      F.exc.card * ((F.m : ℚ) + 1)) ≤ p * (B.X + (F.exc.card - (1 : ℚ)) * F.m) := by
    dsimp only at h
    rw [Nat.cast_zero] at h
    unfold p at *
    linarith only [h, h1, h2]
  have hz' : (1 : ℚ) ≤ F.z := by exact_mod_cast (show 1 ≤ F.z by omega)
  rcases F.giant_info with h0 | hg
  · rw [h0.1, Nat.cast_zero, zero_mul, add_zero] at hh
    have hp : 0 < p := by unfold p; positivity
    have hxm : (B.X : ℚ) < F.m := by exact_mod_cast hx
    have hneg := mul_neg_of_pos_of_neg hp
      (show (B.X : ℚ) + (0 - 1) * F.m < 0 by linarith)
    have hnn : 0 ≤ 2 * ((F.z : ℚ) - 1) + F.miss + F.controlled := by
      linarith [Nat.cast_nonneg (α := ℚ) F.miss, Nat.cast_nonneg (α := ℚ) F.controlled]
    exact hneg.not_ge ((mul_nonneg hm'.le hnn).trans hh)
  obtain ⟨hι, hgap, hgs⟩ := hg
  rw [hι, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero] at hh
  have hxx : 2 * B.X + 4 ≤ F.m + F.z := by omega
  have hj' : (j : ℚ) ≤ (F.m : ℚ) - 2 ∨
      2 * (j : ℚ) ≤ 3 * (F.m : ℚ) - 4 - 2 * (B.X : ℚ) := by
    have hb : j + 2 ≤ F.m ∨ 2 * j + 4 + 2 * B.X ≤ 3 * F.m := by unfold κ at he; omega
    rcases hb with h | h
    · left
      have hh : (j : ℚ) + 2 ≤ F.m := by exact_mod_cast h
      linarith only [hh]
    right
    have hh : 2 * (j : ℚ) + 4 + 2 * (B.X : ℚ) ≤ 3 * (F.m : ℚ) := by exact_mod_cast h
    linarith only [hh]
  have hxx' : 2 * (B.X : ℚ) + 4 ≤ (F.m : ℚ) + F.z := by exact_mod_cast hxx
  have halt : (F.b : ℚ) = F.m ∨ (F.b : ℚ) ≤ F.miss := by exact_mod_cast F.dichotomy
  unfold p at hh
  exact no_excess_algebra hm' hz' (Nat.cast_nonneg B.X)
    (by exact_mod_cast hx.le) (by exact_mod_cast hxc) (by linarith only [hxx']) hj'
    (Nat.cast_nonneg F.miss) (by exact_mod_cast F.m_b) halt hh

end KPW2003.Census
