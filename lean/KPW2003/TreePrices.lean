module

public import KPW2003.TreeCounts

@[expose] public section

open scoped BigOperators Classical
open Finset

namespace KPW2003.Tree

variable {V : Type} [Fintype V] [DecidableEq V] {p : V → V} {r v w : V} {m : ℕ}

noncomputable def weight (r : V) (p : V → V) (m : ℕ) (u : ℚ) (x : V) : ℚ :=
  if x = r then 0 else if x ∈ front r p m then u else 1

noncomputable def cost (r : V) (p : V → V) (ρ : V → ℚ) (w : V) : ℚ :=
  ∑ q ∈ (insert (p w) (desc r p (p w))).erase w, (1 + ρ w - ρ q)

noncomputable def base (r : V) (p : V → V) (m : ℕ) : V → ℚ :=
  cost r p (weight r p m 0)

noncomputable def raised (r : V) (p : V → V) (m : ℕ) (w : V) : ℚ :=
  base r p m w + if w ∈ front r p m then 1 else 0

theorem weight_bounds {u : ℚ} (hu : 0 ≤ u) (hu' : u ≤ 1) (x : V) :
    0 ≤ weight r p m u x ∧ weight r p m u x ≤ 1 := by
  unfold weight
  split_ifs <;> constructor <;> linarith

theorem weight_front (h : w ∈ front r p m) (u : ℚ) : weight r p m u w = u := by
  rw [weight, ite_eq_right (mem_front.mp h).1, ite_eq_left h]

theorem weight_tail (hw : w ≠ r) (h : w ∉ front r p m) (u : ℚ) :
    weight r p m u w = 1 := by rw [weight, ite_eq_right hw, ite_eq_right h]

theorem weight_sum (S : Finset V) (hS : S ⊆ full r) (p : V → V) (m : ℕ) (u : ℚ) :
    (∑ x ∈ S, weight r p m u x) =
      (S.card : ℚ) + ((S ∩ front r p m).card : ℚ) * (u - 1) := by
  calc
    _ = ∑ x ∈ S, ((1 : ℚ) + if x ∈ front r p m then u - 1 else 0) := by
        apply sum_congr rfl
        intro x hx
        rw [weight, ite_eq_right (mem_full.mp (hS hx))]
        split <;> ring
    _ = _ := by
        rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, sum_const, sum_const,
          nsmul_eq_mul, nsmul_eq_mul, mul_one]

theorem cost_formula (t : Rooted p r) (hw : w ≠ r) (ρ : V → ℚ) :
    cost r p ρ w = (desc r p (p w)).card * (1 + ρ w) +
      ρ w - ρ (p w) - ∑ q ∈ desc r p (p w), ρ q := by
  have he := sum_erase_add (insert (p w) (desc r p (p w)))
    (fun q => 1 + ρ w - ρ q) (mem_insert_of_mem (child t hw))
  rw [sum_insert (not_desc r p (p w))] at he
  have hs : (∑ q ∈ desc r p (p w), (1 + ρ w - ρ q)) =
      (desc r p (p w)).card * (1 + ρ w) - ∑ q ∈ desc r p (p w), ρ q := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [hs] at he
  unfold cost
  linarith only [he]

theorem cost_front (t : Rooted p r) (h : w ∈ front r p m) :
    base r p m w = ((desc r p (p w) ∩ front r p m).card : ℚ) := by
  have hp : weight r p m 0 (p w) = 0 := by
    by_cases he : p w = r
    · rw [weight, ite_eq_left he]
    exact weight_front (closed t h (Above.step p w) he) 0
  rw [base, cost_formula t (mem_front.mp h).1,
    weight_sum _ (desc_sub ..), hp, weight_front h]
  ring

theorem cost_root (t : Rooted p r) (hw : w ≠ r) (hp : p w = r) (m : ℕ) :
    base r p m w = ((front r p m).card : ℚ) := by
  rw [cost_front t (mem_front.mpr ⟨hw, Or.inl hp⟩), hp, desc_root t,
    inter_eq_right.mpr (front_sub ..)]

theorem unmarked_parent (hw : w ≠ r) (h : w ∉ front r p m) : ¬ Mark r p m (p w) :=
  fun k => h (mem_front.mpr ⟨hw, k⟩)

theorem cost_tail (t : Rooted p r) (hw : w ≠ r) (h : w ∉ front r p m) (u : ℚ) :
    cost r p (weight r p m u) w =
      ((desc r p (p w)).card : ℚ) + 1 - weight r p m u (p w) := by
  have hd := clear_below t (unmarked_parent hw h)
  rw [cost_formula t hw, weight_sum _ (desc_sub ..), disjoint_iff_inter_eq_empty.mp hd,
    card_empty, Nat.cast_zero, weight_tail hw h]
  ring

theorem base_nonneg (t : Rooted p r) (hw : w ≠ r) (m : ℕ) : 0 ≤ base r p m w := by
  by_cases h : w ∈ front r p m
  · rw [cost_front t h]
    positivity
  rw [base, cost_tail t hw h]
  have hb := (weight_bounds (r := r) (p := p) (m := m) le_rfl zero_le_one (p w)).2
  linarith [Nat.cast_nonneg (α := ℚ) (desc r p (p w)).card]

theorem base_bound (t : Rooted p r) (hw : w ≠ r) (m : ℕ) :
    base r p m w ≤ ((full r).card : ℚ) := by
  by_cases h : w ∈ front r p m
  · rw [cost_front t h]
    exact_mod_cast card_le_card ((inter_subset_left : desc r p (p w) ∩ front r p m ⊆ _).trans
      (desc_sub r p (p w)))
  have hn : p w ≠ r := fun he => unmarked_parent hw h (.inl he)
  have hc := desc_lt t (show p w ∈ desc r p r by rw [desc_root t]; exact mem_full.mpr hn)
  rw [desc_root t] at hc
  have hh : ((desc r p (p w)).card : ℚ) + 1 ≤ (full r).card := by
    exact_mod_cast (show (desc r p (p w)).card + 1 ≤ (full r).card from hc)
  rw [base, cost_tail t hw h]
  exact (sub_le_self _ (weight_bounds le_rfl zero_le_one _).1).trans hh

theorem boundary (t : Rooted p r) (hv : v ≠ r) (hw : p v ∈ front r p m)
    (h : v ∉ front r p m) :
    base r p m (p v) + base r p m v ≤ ((full r).card : ℚ) + 1 := by
  have dis := clear_below t (unmarked_parent hv h)
  have hd : Disjoint (desc r p (p v)) (desc r p (p (p v)) ∩ front r p m) :=
    dis.mono_right inter_subset_right
  have hu := card_le_card (union_subset (desc_sub r p (p v))
    (inter_subset_left.trans (desc_sub r p (p (p v)))) :
      desc r p (p v) ∪ (desc r p (p (p v)) ∩ front r p m) ⊆ full r)
  rw [card_union_of_disjoint hd] at hu
  have hh : ((desc r p (p v)).card : ℚ) +
      (desc r p (p (p v)) ∩ front r p m).card ≤ (full r).card := by exact_mod_cast hu
  rw [cost_front t hw, base, cost_tail t hv h, weight_front hw]
  linarith only [hh]

theorem inside_tail (t : Rooted p r) (hv : v ≠ r) (hp : p v ≠ r)
    (h : p v ∉ front r p m) (h' : v ∉ front r p m) :
    base r p m (p v) + base r p m v ≤ (m : ℚ) := by
  have hs : (desc r p (p (p v))).card + (desc r p (p v)).card < m := by
    by_contra! he
    exact unmarked_parent hp h (.inr ⟨p v, hp, rfl, he⟩)
  have hh : ((desc r p (p (p v))).card : ℚ) + (desc r p (p v)).card + 1 ≤ m := by
    exact_mod_cast (show (desc r p (p (p v))).card + (desc r p (p v)).card + 1 ≤ m from hs)
  have hb := (weight_bounds (r := r) (p := p) (m := m) le_rfl zero_le_one (p (p v))).1
  unfold base
  rw [cost_tail t hp h, cost_tail t hv h', weight_tail hp h]
  linarith only [hb, hh]

theorem compatible (t : Rooted p r) (hm : (full r).card + 1 ≤ m)
    (hx : 2 * (front r p m).card ≤ m + 1) (hv : v ≠ r) (hp : p v ≠ r) :
    base r p m (p v) + base r p m v ≤ (m : ℚ) := by
  by_cases h : v ∈ front r p m
  · have hw := closed t h (Above.step p v) hp
    have h1 := card_le_card
      (inter_subset_right : desc r p (p (p v)) ∩ front r p m ⊆ front r p m)
    have h2 : (desc r p (p v) ∩ front r p m).card < (front r p m).card :=
      card_lt_card ⟨inter_subset_right, fun he => not_desc r p (p v) (mem_inter.mp (he hw)).1⟩
    rw [cost_front t hw, cost_front t h]
    exact_mod_cast (show (desc r p (p (p v)) ∩ front r p m).card +
      (desc r p (p v) ∩ front r p m).card ≤ m by omega)
  by_cases hw : p v ∈ front r p m
  · exact (boundary t hv hw h).trans (by exact_mod_cast hm)
  exact inside_tail t hv hp hw h

end KPW2003.Tree
