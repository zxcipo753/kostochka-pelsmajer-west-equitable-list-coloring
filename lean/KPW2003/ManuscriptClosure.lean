module

public import KPW2003.CoverExchange
public import KPW2003.StarSavings
public import KPW2003.UnifiedShortfall
public import KPW2003.CaseOne

@[expose] public section

namespace KPW2003.Census

variable {V C : Type} [DecidableEq V] [DecidableEq C] {F : Frame V C} (B : Census F)

-- Transfer the integral budgets to the signed count without truncating θ.
set_option maxHeartbeats 4000000 in
theorem positive_shortfall (hpos : F.m + 1 < B.X + F.tall.card + F.z) : False := by
  let η := B.X + F.tall.card + F.z - (F.m + 1)
  let h := F.hhat.toNat
  have hη : η + F.m + 1 = B.X + F.tall.card + F.z := by unfold η; omega
  have hη0 : 1 ≤ η := by unfold η; omega
  have hx := B.X_budget
  have hl := B.tight_live
  have hr := F.root_bound
  have ha := F.a_eq
  have hs := F.sizes
  have hc := B.X_le
  have hη2 : η + F.giant + 2 ≤ B.tight.card := by omega
  have hz : 3 ≤ F.z := by omega
  have he : η ≤ B.eligible.card := by have := B.many_eligible; omega
  have hh : h + F.m = F.a + 1 := by unfold h Frame.hhat Frame.ε; omega
  have hh1 : η + 2 ≤ h := by omega
  have hh2 : h ≤ F.m := by
    have := F.matching_parameters.2
    unfold h
    omega
  have hg : F.giant + F.z + 1 ≤ F.m := by have := F.budget; omega
  have hi : (F.exc.card : ℚ) = 0 ∨ (F.exc.card : ℚ) = 1 ∧
      (F.m : ℚ) ≤ 2 * (F.giant : ℚ) + 1 := by
    rcases F.giant_info with h0 | h1
    · exact Or.inl (by exact_mod_cast h0.1)
    exact Or.inr ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2.1⟩
  have hroot : B.tight.card * (F.d - 1) + 1 ≤ F.z * F.d :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (show B.tight.card ≤ F.live.card by omega)) 1).trans
      F.root_budget
  have hroot' : (B.tight.card : ℚ) * (F.d - (1 : ℚ)) + 1 ≤ (F.z : ℚ) * F.d := by
    have hd1 : 1 ≤ F.d := (show 1 ≤ 3 by decide).trans F.d3
    have hcast : (B.tight.card : ℚ) * ((F.d - 1 : ℕ) : ℚ) + 1 ≤ (F.z : ℚ) * F.d := by
      exact_mod_cast hroot
    rwa [Nat.cast_sub hd1, Nat.cast_one] at hcast
  have hcount := Shortfall.bound F.m F.b F.d F.z B.tight.card F.controlled h
    B.singles.card B.doubles.card F.miss B.X η F.tall.card F.giant F.exc.card
    (by exact_mod_cast F.m_pos) (by exact_mod_cast F.d3) (by exact_mod_cast hz)
    (by exact_mod_cast hh2) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast F.m_b) (Nat.cast_nonneg _) (by exact_mod_cast F.dichotomy)
    (by exact_mod_cast hη0) (by exact_mod_cast hη) (by exact_mod_cast hh1)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hx) (by exact_mod_cast hg) hi
    (by exact_mod_cast (show 2 * B.tight.card + 1 ≤ 3 * F.z by omega)) hroot'
    (by exact_mod_cast B.little) (by exact_mod_cast B.node_budget) (by exact_mod_cast B.star_budget)
  obtain ⟨_, _, _, h55, hfinal⟩ := hcount
  exact hfinal.not_ge ((B.fixed_inequality hη he hh).trans h55)

-- A second proof of the list-colouring conclusion. It uses the new matching
-- derivation before constructing Frame, and only Case I of the old closure.
theorem manuscript_coloring : SpecGate.kpw_equitable_list_coloring := by
  apply main_of_critical
  intro W D _ _ G L S K k d A P x e
  obtain ⟨H, h⟩ := e.heavy_exists
  obtain ⟨f⟩ := e.peak.ready.routes x
  obtain ⟨tw, M, hm, hq⟩ := f.weighted_matching e h
  let F : Frame W D := ⟨G, L, S, K, A, H, P, x, k, d, e, h, f, M, hm, tw, hq⟩
  obtain ⟨B⟩ := F.exists_census
  rcases le_or_gt (B.X + F.tall.card + F.z) (F.m + 1) with hn | hp
  · exact B.case_one hn
  exact B.positive_shortfall hp

end KPW2003.Census
