module

public import KPW2003.Offers

@[expose] public section

open scoped Classical BigOperators
open Finset

namespace KPW2003.Frame

variable {V C : Type} [DecidableEq V] [DecidableEq C] (F : Frame V C)
  {t i : C} {x g q : ℕ}

theorem kids_parent (hi : i ∈ F.kids t) (hn : F.par i ≠ t) :
    F.par i ∈ F.kids t :=
  mem_erase.mpr ⟨hn, F.block_up (mem_erase.mp hi).2 (F.par_needed _)⟩

set_option maxHeartbeats 1800000 in
theorem controlled_offer (ht : t ∈ F.ctrl) (hx : F.Cut t x)
    (rg : F.Rates t x g) (hg : g ≤ 1) (hq : q ≤ g)
    (hcheap : q ≠ 0 → F.n t = 1) (p : ℚ) :
    F.Offer t p ((F.n t : ℚ) - x + g)
      (F.m * ((F.n t : ℚ) - F.d * (q : ℚ)) -
        p * ((x : ℚ) + g - q) + max 0 (p - F.outgoing t) * ((x : ℚ) + g - q)) := by
  obtain ⟨r, a, hrt, hb, hm, htop, hpair, hcost⟩ := rg
  have hroot := F.ctrl_root ht
  obtain ⟨_, hs, hn⟩ := mem_filter.mp (F.ctrl_in ht)
  have hsz := F.root_sized hroot hs (card_pos.mp hn)
  have hreg : F.n t + 1 ≤ F.m := (mem_filter.mp ht).2.1
  have hmp : (0 : ℚ) < F.m := by exact_mod_cast F.m_pos
  let b := (x : ℚ) + g - q
  let z := b / F.m
  have hb0 : 0 ≤ b := by
    unfold b
    have h : (q : ℚ) ≤ g := by exact_mod_cast hq
    linarith [Nat.cast_nonneg (α := ℚ) x]
  have hz0 : 0 ≤ z := div_nonneg hb0 hmp.le
  have hz1 : z ≤ 1 := by
    apply (div_le_iff₀ hmp).mpr
    rw [one_mul]
    have hh : (x : ℚ) + g ≤ F.m := by
      exact_mod_cast (show x + g ≤ F.m by have := hx.1; omega)
    exact (sub_le_self _ (Nat.cast_nonneg q)).trans hh
  have hmz : (F.m : ℚ) * z = b := mul_div_cancel₀ _ hmp.ne'
  let f := if p ≤ F.outgoing t then z else 0
  have hf0 : 0 ≤ f := by unfold f; split <;> linarith
  have hf1 : f ≤ 1 := by unfold f; split <;> linarith
  let u := fun i => if F.par i = t then z else a i
  have hu : ∀ i ∈ F.kids t, 0 ≤ u i ∧ u i ≤ a i ∧
      F.m * a i ≤ F.m * u i + q := by
    intro i hi
    unfold u
    split
    next he =>
      rw [htop i hi he]
      have he' : ((x : ℚ) + g) / F.m = z + (q : ℚ) / F.m := by
        unfold z b
        rw [← add_div, sub_add_cancel]
      rw [he', mul_add, mul_div_cancel₀ (q : ℚ) hmp.ne']
      exact ⟨hz0, le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hmp.le), le_rfl⟩
    next =>
      exact ⟨(hb i hi).2.2.1, le_rfl, le_add_of_nonneg_right (Nat.cast_nonneg _)⟩
  let w : C → Weight := fun i => if i = t then ⟨1 - f, 0, 1 - f, 0, z - f⟩
    else ⟨1, r i, u i, q, 0⟩
  have wt : w t = ⟨1 - f, 0, 1 - f, 0, z - f⟩ := ite_eq_left rfl
  have wk : ∀ i ∈ F.kids t, w i = ⟨1, r i, u i, q, 0⟩ :=
    fun _ hi => ite_eq_right (mem_erase.mp hi).1
  have wr : ∀ i ∈ F.block t, (w i).r = r i := by
    intro i hi
    by_cases he : i = t
    · subst i
      rw [wt, hrt]
    rw [wk i (mem_erase.mpr ⟨he, hi⟩)]
  have wl : ∀ i ∈ F.block t, (w i).l ≤ 1 := by
    intro i hi
    by_cases he : i = t
    · subst i
      rw [wt]
      exact sub_le_self _ hf0
    rewrite [wk i (mem_erase.mpr ⟨he, hi⟩)]
    exact le_rfl
  have legal : F.Local t w := by
    refine ⟨?_, fun h => (hs h).elim⟩
    intro i hi
    by_cases he : i = t
    · subst i
      have hl : 0 ≤ 1 - f := sub_nonneg.mpr hf1
      refine ⟨by rw [wt]; exact hl, wl _ hi, by rewrite [wt]; exact le_rfl,
        by rw [wt]; exact zero_le_one, by rw [wt]; exact hl, by rewrite [wt]; exact le_rfl,
        by rewrite [wt]; exact le_rfl, fun h => (hs h).elim, ?_, fun h => (hs h).elim, ?_⟩
      · intro _
        rw [wt]
        exact ⟨rfl, rfl, Or.inr hsz⟩
      intro h
      exact (hs (F.child_data (F.marked_in h)).1).elim
    have hk : i ∈ F.kids t := mem_erase.mpr ⟨he, hi⟩
    have hd := (F.in_kids hk).1
    have wi := wk i hk
    obtain ⟨hr0, hr1, _, ha1⟩ := hb i hk
    obtain ⟨hu0, hua, hmu⟩ := hu i hk
    refine ⟨by rw [wi]; exact zero_le_one, wl _ hi, by rw [wi]; exact hr0,
      by rw [wi]; exact hr1, by rw [wi]; exact hu0, by rw [wi]; exact hua.trans ha1,
      by rw [wi]; exact Nat.cast_nonneg _, fun _ _ => by rw [wi],
      fun h => (h hd).elim, ?_, ?_⟩
    · intro _ v hv
      apply le_trans _ ((hcost i hk v hv).trans (show F.m * a i ≤
        F.m * (w i).u + (w i).err by rw [wi]; exact hmu))
      apply sum_le_sum
      intro j hj
      have hjb := F.move_block hk hv hj
      unfold chargeError
      dsimp only
      rw [wi, wr j hjb]
      change 1 * (1 - r j) + r i * (w j).l ≤ _
      linarith only [mul_le_mul_of_nonneg_left (wl j hjb) hr0]
    intro hg'
    rw [← F.genuine_parent hg', wi]
    by_cases hp : F.par i = t
    · have hu' : u i = z := ite_eq_left hp
      rw [hp, wt]
      change 1 - f + u i ≤ 1 + (z - f)
      linarith only [hu']
    have hpk := F.kids_parent hk hp
    rw [wk _ hpk]
    change u (F.par i) + u i ≤ 1 + 0
    linarith only [(hu _ hpk).2.1, hua, hpair i hk hp]
  refine ⟨w, legal, ?_, ?_⟩
  · rw [sum_congr rfl wr, ← F.block_split hroot, hrt]
    linarith only [hm]
  have hrootval : F.score p w t = -p * b + max 0 (p - F.outgoing t) * b := by
    simp only [score, net, gain, price, ite_eq_right hs, wt, zero_mul]
    by_cases hp : p ≤ F.outgoing t
    · rw [max_eq_left (sub_nonpos.mpr hp)]
      unfold f
      rw [ite_eq_left hp]
      linarith only [congrArg (fun x => p * x) hmz]
    rw [max_eq_right (sub_nonneg.mpr (le_of_not_ge hp))]
    unfold f
    rw [ite_eq_right hp]
    linarith only [congrArg (fun x : ℚ => (F.outgoing t : ℚ) * x) hmz]
  have hkval : ∀ i ∈ F.kids t, (F.m : ℚ) * (1 - (q : ℚ) * F.d) ≤ F.score p w i := by
    intro i hi
    have hd := (F.in_kids hi).1
    simp only [score, net, gain, price, ite_eq_left hd, wk i hi, one_ne_zero, ite_false,
      zero_mul, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (F.N_bounds hd).2 (Nat.cast_nonneg _)) 1) hmp.le
  have hq' : (F.n t : ℚ) * q = q := by
    by_cases he : q = 0
    · simp [he]
    rw [hcheap he, Nat.cast_one, one_mul]
  have hh := sum_le_sum hkval
  rw [sum_const, nsmul_eq_mul] at hh
  change (F.n t : ℚ) * _ ≤ _ at hh
  rw [← F.block_split hroot, hrootval]
  unfold b
  linarith only [hh, congrArg (fun x : ℚ => (F.m : ℚ) * F.d * x) hq']

end KPW2003.Frame
