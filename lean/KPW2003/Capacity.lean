module

public import KPW2003.SpecGates

@[expose] public section

open Finset

namespace KPW2003

theorem capacity_le_iff (n k s : ℕ) (hk : 0 < k) :
    (n + k - 1) / k ≤ s ↔ n ≤ s * k := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hk, Nat.succ_mul]
  omega

set_option maxHeartbeats 1800000 in
theorem capacity_eq_ceil (n k : ℕ) (hk : 0 < k) :
    (n + k - 1) / k = ⌈(n : ℚ) / k⌉₊ := by
  apply le_antisymm
  · rw [capacity_le_iff n k _ hk]
    have h := (div_le_iff₀ (by exact_mod_cast hk : (0 : ℚ) < k)).mp
      (Nat.le_ceil ((n : ℚ) / k))
    exact_mod_cast h
  · rw [Nat.ceil_le, div_le_iff₀ (by exact_mod_cast hk : (0 : ℚ) < k)]
    exact_mod_cast (capacity_le_iff n k _ hk).mp (le_refl ((n + k - 1) / k))

theorem capacity_iff_mul (n k c : ℕ) (hk : 0 < k) :
    c ≤ (n + k - 1) / k ↔ k * c ≤ n + k - 1 := by
  rw [Nat.le_div_iff_mul_le hk, Nat.mul_comm c k]

theorem ceil_iff_mul (n k c : ℕ) (hk : 0 < k) :
    c ≤ ⌈(n : ℚ) / k⌉₊ ↔ k * c ≤ n + k - 1 := by
  rw [← capacity_eq_ceil n k hk, capacity_iff_mul n k c hk]

theorem hall {X Y : Type} [DecidableEq Y] (N : X → Finset Y) :
    (∀ S : Finset X, S.card ≤ (S.biUnion N).card) ↔
      ∃ f : X → Y, Function.Injective f ∧ ∀ x, f x ∈ N x :=
  Finset.all_card_le_biUnion_card_iff_exists_injective N

theorem distinct_of_card {V C : Type} [Fintype V] [DecidableEq C]
    (L : V → Finset C) (h : ∀ v, Fintype.card V ≤ (L v).card) :
    ∃ f : V → C, Function.Injective f ∧ ∀ x, f x ∈ L x := by
  apply (hall L).mp
  intro S
  rcases S.eq_empty_or_nonempty with he | ⟨x, hx⟩
  · simp [he]
  exact (card_le_univ S).trans ((h x).trans (card_le_card (subset_biUnion_of_mem L hx)))

theorem trim_lists {V C : Type} {k : ℕ} (L : V → Finset C) (h : ∀ v, k ≤ (L v).card) :
    ∃ K : V → Finset C, (∀ v, K v ⊆ L v) ∧ ∀ v, (K v).card = k := by
  choose K hK using fun v => exists_subset_card_eq (h v)
  exact ⟨K, fun v => (hK v).1, fun v => (hK v).2⟩

end KPW2003
