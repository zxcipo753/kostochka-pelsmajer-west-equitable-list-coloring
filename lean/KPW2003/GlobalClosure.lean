module

public import KPW2003.FinalAlgebra

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003.Census

variable {V C : Type} [DecidableEq V] [DecidableEq C] {F : Frame V C}
  (B : Census F)

noncomputable def theta (η : ℕ) : ℚ :=
  (B.X : ℚ) + η + ((F.exc.card : ℚ) - 1) * F.m

set_option maxHeartbeats 4000000 in
theorem positive_inequality {η h q : ℕ} (hη : η + F.m + 1 = B.X + F.tall.card + F.z)
    (he : η ≤ B.eligible.card) (hh : h + F.m = F.a + 1)
    (hq : q ≤ η) (hq1 : q ≤ B.singles.card) (hm : 3 ≤ F.m) :
    F.m * (2 * ((F.z : ℚ) - 1) + F.miss + F.controlled) +
      ((F.m : ℚ) + h - 1) * B.singles.card +
      max 0 ((F.b : ℚ) + F.m + h - 2 * ((F.b : ℚ) + 2)) * B.doubles.card ≤
      ((F.b : ℚ) + F.m + h) * (B.theta η - q) + (F.m : ℚ) * F.d * q := by
  let j := (h : ℚ) - 2
  have heq : (h : ℚ) + F.m = (F.a : ℚ) + 1 := by exact_mod_cast hh
  have hη' : (η : ℚ) + F.m + 1 = (B.X : ℚ) + F.tall.card + F.z := by exact_mod_cast hη
  have ha : (F.a : ℚ) = F.c + (F.z : ℚ) := by exact_mod_cast F.a_eq
  have hj : j = (F.c : ℚ) - F.tall.card - B.X + η - (0 : ℕ) := by
    unfold j
    rw [Nat.cast_zero]
    linarith only [heq, hη', ha]
  have hmin : (F.a : ℚ) ≤ 1 + F.m + j := by unfold j; linarith only [heq]
  have hi := B.inequality η q 0 j hj hmin he hq hq1 (fun _ => hm) (Nat.zero_le _)
  dsimp only at hi
  have hp : (F.b : ℚ) + F.m + j + 2 = (F.b : ℚ) + F.m + h := by unfold j; ring
  rw [hp] at hi
  have h1 : (F.m : ℚ) + h - 1 ≤ one F ((F.b : ℚ) + F.m + h) := by
    unfold one
    apply le_trans _ (le_max_right ..)
    exact le_of_eq (by ring)
  have hs := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℚ) B.singles.card)
  have hpos : 0 ≤ (F.m : ℚ) * (F.exc.card * ((F.m : ℚ) + 1)) := by positivity
  unfold theta
  unfold two at hi
  linarith only [hi, hs, hpos]

set_option maxHeartbeats 4000000 in
theorem case_two (hpos : F.m + 1 < B.X + F.tall.card + F.z) : False := by
  let η := B.X + F.tall.card + F.z - (F.m + 1)
  let h := F.hhat.toNat
  have hη : η + F.m + 1 = B.X + F.tall.card + F.z := by unfold η; omega
  have hη0 : 0 < η := by unfold η; omega
  have hx := B.X_budget
  have hl := B.tight_live
  have hr := F.root_bound
  have hm := F.m_large
  have ha := F.a_eq
  have hs := F.sizes
  have hc := B.X_le
  have hη2 : η + F.giant + 2 ≤ B.tight.card := by omega
  have hl3 : 3 ≤ B.tight.card := by omega
  have hz : 3 ≤ F.z := by omega
  have h3 : 3 ≤ F.m := by omega
  have he : η ≤ B.eligible.card := by have := B.many_eligible; omega
  have hh : h + F.m = F.a + 1 := by unfold h Frame.hhat Frame.ε; omega
  have hh1 : η + 2 ≤ h := by omega
  have hh2 : h ≤ F.m := by
    have := F.matching_parameters.2
    unfold h
    omega
  have ht : B.theta η ≤ 2 * (B.tight.card : ℚ) - F.z - 2 := by
    unfold theta
    rcases F.giant_info with hg | hg
    · rw [hg.1, Nat.cast_zero, zero_sub, neg_one_mul]
      have hl' : (B.X : ℚ) + η + F.z + 2 ≤ F.m + 2 * (B.tight.card : ℚ) := by
        exact_mod_cast (show B.X + η + F.z + 2 ≤ F.m + 2 * B.tight.card by omega)
      linarith only [hl']
    rw [hg.1, Nat.cast_one, sub_self, zero_mul]
    have hg' := hg.2.1
    have hl' : (B.X : ℚ) + η + F.z + 2 ≤ 2 * (B.tight.card : ℚ) := by
      exact_mod_cast (show B.X + η + F.z + 2 ≤ 2 * B.tight.card by omega)
    linarith only [hl']
  have hn := B.little
  have hn3 := B.node_budget
  have hsb := B.star_budget
  have hm' : (0 : ℚ) < F.m := by exact_mod_cast F.m_pos
  have hz' : (3 : ℚ) ≤ F.z := by exact_mod_cast hz
  have hh' : (3 : ℚ) ≤ h := by exact_mod_cast (show 3 ≤ h by omega)
  have hh2' : (h : ℚ) ≤ F.m := by exact_mod_cast hh2
  by_cases hcase : F.b = F.m ∨ B.theta η ≤ F.m
  · have hi := B.positive_inequality hη he hh (Nat.zero_le η) (Nat.zero_le _) h3
    rw [Nat.cast_zero, sub_zero, mul_zero, add_zero] at hi
    have hcase' : (F.b : ℚ) = F.m ∨ B.theta η ≤ F.m :=
      hcase.imp (fun he => congrArg (fun n : ℕ => (n : ℚ)) he) id
    have hcl : 2 * (B.tight.card : ℚ) + 1 ≤ 3 * (F.z : ℚ) := by
      exact_mod_cast (show 2 * B.tight.card + 1 ≤ 3 * F.z by omega)
    have hcn : (B.singles.card : ℚ) + B.doubles.card ≤ B.tight.card := by exact_mod_cast hn
    have hcs : 3 * (B.tight.card : ℚ) ≤ F.controlled + 2 * (B.singles.card : ℚ) +
        B.doubles.card := by exact_mod_cast hn3
    have hcb : (F.z : ℚ) + 1 + B.doubles.card ≤ F.m := by
      exact_mod_cast (show F.z + 1 + B.doubles.card ≤ F.m by omega)
    have halt : (F.b : ℚ) = F.m ∨ (F.b : ℚ) ≤ F.miss := by exact_mod_cast F.dichotomy
    exact case_two_a hm' hz' hcl hcn hcs hcb
      hh' hh2' ht (Nat.cast_nonneg _) (by exact_mod_cast F.m_b) (Nat.cast_nonneg _) halt hcase' hi
  have hb := F.dichotomy.resolve_left (fun h => hcase (.inl h))
  have hθ : (F.m : ℚ) < B.theta η := lt_of_not_ge (fun h => hcase (.inr h))
  have hθ' : F.m + F.z + 2 < 2 * B.tight.card := by
    exact_mod_cast (show (F.m : ℚ) + F.z + 2 < 2 * (B.tight.card : ℚ) by linarith only [hθ, ht])
  have hexc : F.exc.card = 0 := by
    rcases F.giant_info with hg | hg
    · exact hg.1
    have := F.budget
    obtain ⟨_, hgg, _⟩ := hg
    omega
  have hθeq : B.theta η = (B.X : ℚ) + η - F.m := by
    rw [theta, hexc, Nat.cast_zero]
    ring
  let q := B.X + η - 2 * F.m
  have hlt : 2 * F.m < B.X + η := by
    exact_mod_cast (show 2 * (F.m : ℚ) < (B.X : ℚ) + η by linarith only [hθeq, hθ])
  have hq : q + 2 * F.m = B.X + η := by unfold q; omega
  have hq0 : 0 < q := by omega
  have hqn : q < B.singles.card := by
    have htemp : B.X + η + F.z + 2 ≤ F.m + 2 * B.tight.card := by omega
    omega
  have hqη : q + F.z + F.tall.card + 1 ≤ η := by omega
  have hi := B.positive_inequality hη he hh (show q ≤ η by omega) hqn.le h3
  have hmq : B.theta η - q = F.m := by
    have hh : (q : ℚ) + 2 * (F.m : ℚ) = (B.X : ℚ) + η := by exact_mod_cast hq
    linarith only [hθeq, hh]
  rw [hmq] at hi
  have hh0 : 0 ≤ max 0 ((F.b : ℚ) + F.m + h - 2 * ((F.b : ℚ) + 2)) * B.doubles.card :=
    mul_nonneg (le_max_left ..) (Nat.cast_nonneg _)
  have hroot : B.tight.card * (F.d - 1) + 1 ≤ F.z * F.d :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show B.tight.card ≤ F.live.card by omega)) 1).trans
      F.root_budget
  have hroot' : (B.tight.card : ℚ) * (F.d - (1 : ℚ)) + 1 ≤ (F.z : ℚ) * F.d := by
    have hd1 : 1 ≤ F.d := (show 1 ≤ 3 by decide).trans F.d3
    have hcast : (B.tight.card : ℚ) * ((F.d - 1 : ℕ) : ℚ) + 1 ≤ (F.z : ℚ) * F.d := by
      exact_mod_cast hroot
    rwa [Nat.cast_sub hd1, Nat.cast_one] at hcast
  have he' : (F.m : ℚ) + q = 2 * (η : ℚ) - F.z - F.tall.card + 1 := by
    have hh : (F.m : ℚ) + q + F.z + F.tall.card = 2 * (η : ℚ) + 1 := by
      exact_mod_cast (show F.m + q + F.z + F.tall.card = 2 * η + 1 by omega)
    linarith only [hh]
  have hn' : 2 * (B.tight.card : ℚ) ≤ (F.controlled : ℚ) + B.singles.card := by
    exact_mod_cast (show 2 * B.tight.card ≤ F.controlled + B.singles.card by omega)
  have hn1 : (0 : ℚ) < B.singles.card := by exact_mod_cast (show 0 < B.singles.card by omega)
  have hq' : (q : ℚ) + F.z + F.tall.card + 1 ≤ η := by exact_mod_cast hqη
  have hη' : (η : ℚ) + 2 ≤ B.tight.card := by
    exact_mod_cast (show η + 2 ≤ B.tight.card by omega)
  exact case_two_b hm' (by exact_mod_cast F.d3) hz'
    (Nat.cast_nonneg F.tall.card) hn1 hn' hh' hh2' hη' hq' he' hroot'
    (by exact_mod_cast hb) ((le_add_of_nonneg_right hh0).trans hi)

theorem close (F : Frame V C) : False := by
  obtain ⟨B⟩ := F.exists_census
  rcases le_or_gt (B.X + F.tall.card + F.z) (F.m + 1) with h | h
  · exact B.case_one h
  exact B.case_two h

end KPW2003.Census
