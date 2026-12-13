module

public import KPW2003.TreePrices

@[expose] public section

open scoped BigOperators Classical
open Finset

namespace KPW2003.Tree

variable {V : Type} [Fintype V] [DecidableEq V] {p : V → V} {r w : V} {m : ℕ}

theorem weight_zero (r : V) (p : V → V) (m : ℕ) :
    (fun w => if w ∈ full r \ front r p m then (1 : ℚ) else 0) = weight r p m 0 := by
  funext x
  by_cases hx : x = r
  · simp [hx, weight, mem_full]
  by_cases hf : x ∈ front r p m <;> simp [weight, hx, hf, mem_full]

set_option maxHeartbeats 1800000 in
theorem boost_cost (t : Rooted p r) (hw : w ≠ r)
    (top : ∀ a ∈ front r p m, p a = r)
    (half : (full r).card + 1 ≤ 2 * (front r p m).card)
    {u : ℚ} (hu : 0 ≤ u) (hxu : (front r p m).card * u = 1) :
    cost r p (weight r p m u) w ≤ raised r p m w := by
  by_cases h : w ∈ front r p m
  · have hp := top w h
    have hd : ((full r).card : ℚ) + 1 ≤ 2 * (front r p m).card := by exact_mod_cast half
    rw [raised, ite_eq_left h, cost_root t hw hp, cost_formula t hw, hp, desc_root t,
      weight_sum _ (Subset.rfl : full r ⊆ full r), inter_eq_right.mpr (front_sub ..),
      weight_front h, show weight r p m u r = 0 by rw [weight, ite_eq_left rfl]]
    linarith only [mul_le_mul_of_nonneg_right hd hu, hxu]
  have hmono : weight r p m 0 (p w) ≤ weight r p m u (p w) := by
    unfold weight
    split_ifs <;> linarith
  rw [raised, base, ite_eq_right h, cost_tail t hw h, cost_tail t hw h]
  linarith only [hmono]

theorem boost_compatible (t : Rooted p r) (hm : (full r).card + 2 ≤ m)
    (top : ∀ a ∈ front r p m, p a = r) (hw : w ≠ r) (hp : p w ≠ r) :
    raised r p m (p w) + raised r p m w ≤ (m : ℚ) := by
  have hn : w ∉ front r p m := fun h => hp (top w h)
  unfold raised
  rw [ite_eq_right hn, add_zero]
  by_cases h : p w ∈ front r p m
  · rw [ite_eq_left h]
    have hc : ((full r).card : ℚ) + 2 ≤ m := by exact_mod_cast hm
    linarith only [hc, boundary t hw h hn]
  rw [ite_eq_right h, add_zero]
  exact inside_tail t hw hp h hn

theorem div_pair {a b : ℚ} (hm : (0 : ℚ) < m) (h : a + b ≤ m) :
    a / m + b / m ≤ 1 := by
  rw [← add_div, div_le_iff₀ hm, one_mul]
  exact h

set_option maxHeartbeats 1800000 in
theorem decompose (t : Rooted p r) {M : Finset V}
    (hM : M ⊆ full r) (hi : Set.InjOn p (↑M : Set V)) (hd : Disjoint M (M.image p))
    (hm : (full r).card + 1 ≤ m) (hr : 2 * ((full r).card - M.card) + 1 ≤ m) :
    ∃ X Y : Finset V, X ∪ Y = full r ∧ Disjoint X Y ∧
      (∀ x ∈ X, ∀ n : ℕ, p^[n] x ≠ r → p^[n] x ∈ X) ∧
      X.card ≤ (full r).card - M.card + 1 ∧
      (let ρ := fun w => if w ∈ Y then (1 : ℚ) else 0
       let α := fun w => cost r p ρ w / m
       (∀ w ∈ full r, 0 ≤ α w ∧ α w ≤ 1) ∧
       (∀ v ∈ full r, p v ≠ r → α (p v) + α v ≤ 1) ∧
       (∀ w ∈ full r, p w = r → α w = (X.card : ℚ) / m)) ∧
      (X.card = (full r).card - M.card + 1 → (full r).card + 2 ≤ m →
        ∃ ρ α : V → ℚ, ρ r = 0 ∧ (∀ w, 0 ≤ ρ w ∧ ρ w ≤ 1) ∧
          (∑ w ∈ full r, ρ w) = (Y.card : ℚ) + 1 ∧
          (∀ w ∈ full r, 0 ≤ α w ∧ α w ≤ 1 ∧ cost r p ρ w ≤ m * α w) ∧
          (∀ v ∈ full r, p v ≠ r → α (p v) + α v ≤ 1) ∧
          (∀ w ∈ full r, p w = r → α w = ((X.card : ℚ) + 1) / m)) := by
  have hsub := front_sub r p m
  have hx := front_bound hM hi hd t hm
  have hm' : (0 : ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  refine ⟨front r p m, full r \ front r p m, union_sdiff_of_subset hsub,
    sdiff_disjoint.symm, fun _ h n hn => closed t h ⟨n, rfl⟩ hn, hx, ?_, ?_⟩
  · dsimp only
    rw [weight_zero]
    refine ⟨?_, ?_, ?_⟩
    · intro w hw
      refine ⟨div_nonneg (base_nonneg t (mem_full.mp hw) m) hm'.le, ?_⟩
      rw [div_le_iff₀ hm', one_mul]
      exact (base_bound t (mem_full.mp hw) m).trans
        (by exact_mod_cast (show (full r).card ≤ m by omega))
    · intro v hv hp
      exact div_pair hm' (compatible t hm (by omega) (mem_full.mp hv) hp)
    · intro w hw hp
      exact congrArg (fun a : ℚ => a / m) (cost_root t (mem_full.mp hw) hp m)
  intro he hbig
  have top : ∀ a ∈ front r p m, p a = r := by
    intro a ha
    rcases (mem_front.mp ha).2 with h | h
    · exact h
    have := split_bound hM hi hd t (show ∃ a, Splits r p m a from ⟨p a, h⟩)
    omega
  have half : (full r).card + 1 ≤ 2 * (front r p m).card := by
    have := matching_half r hi hd
    omega
  let u := 1 / ((front r p m).card : ℚ)
  have hx1 : (1 : ℚ) ≤ (front r p m).card := by
    exact_mod_cast (show 1 ≤ (front r p m).card by omega)
  have hxp : (0 : ℚ) < (front r p m).card := lt_of_lt_of_le zero_lt_one hx1
  have hu : 0 ≤ u := div_nonneg zero_le_one hxp.le
  have hu' : u ≤ 1 := (div_le_iff₀ hxp).mpr (by rw [one_mul]; exact hx1)
  have hxu : (front r p m).card * u = 1 := by
    unfold u
    field_simp
  refine ⟨weight r p m u, fun w => raised r p m w / m, ?_, weight_bounds hu hu', ?_,
    ?_, ?_, ?_⟩
  · rw [weight, ite_eq_left rfl]
  · have hc : (((full r \ front r p m).card : ℚ) + (front r p m).card) =
        (full r).card := by exact_mod_cast card_sdiff_add_card_eq_card hsub
    rw [weight_sum _ (Subset.rfl : full r ⊆ full r), inter_eq_right.mpr hsub]
    linarith only [hc, hxu]
  · intro w hw
    have hn := mem_full.mp hw
    have h0 := base_nonneg t hn m
    have hb := base_bound t hn m
    have hh : ((full r).card : ℚ) + 2 ≤ m := by exact_mod_cast hbig
    refine ⟨div_nonneg ?_ hm'.le, ?_, ?_⟩
    · unfold raised
      split <;> linarith
    · rw [div_le_iff₀ hm', one_mul]
      unfold raised
      split <;> linarith
    rw [mul_div_cancel₀ _ hm'.ne']
    exact boost_cost t hn top half hu hxu
  · intro v hv hp
    exact div_pair hm' (boost_compatible t hbig top (mem_full.mp hv) hp)
  · intro w hw hp
    have hf : w ∈ front r p m := mem_front.mpr ⟨mem_full.mp hw, Or.inl hp⟩
    dsimp only
    unfold raised
    rw [ite_eq_left hf, cost_root t (mem_full.mp hw) hp]

theorem build : SpecGate.prefix_tail_decomposition_theorem := by
  intro W _ _ a f fixf path
  dsimp only
  intro M matchM _maximum m hm hr
  exact decompose (r := a) (p := f) (m := m) (M := M)
    ⟨fixf, path⟩ matchM.1 matchM.2.1 matchM.2.2 hm hr

end KPW2003.Tree
